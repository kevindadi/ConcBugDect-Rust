<#
.SYNOPSIS
Run ConcBugDect-Rust over the categorized real-bugs catalog on Windows.

.EXAMPLE
.\real-bugs\run_real_bugs.ps1
.\real-bugs\run_real_bugs.ps1 double-lock
.\real-bugs\run_real_bugs.ps1 -Filter rand-911 --out-dir tmp\real-bugs-results
#>

[CmdletBinding()]
param(
    [Parameter(Position = 0)]
    [string]$Filter = "",

    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]]$ExtraArgs
)

$ErrorActionPreference = "Continue"

$OutDir = "tmp/real-bugs-results"
$TimeoutSec = 120
for ($i = 0; $i -lt $ExtraArgs.Count; $i++) {
    if ($ExtraArgs[$i] -eq "--out-dir" -and ($i + 1) -lt $ExtraArgs.Count) {
        $i++
        $OutDir = $ExtraArgs[$i]
    } elseif ($ExtraArgs[$i] -like "--out-dir=*") {
        $OutDir = $ExtraArgs[$i].Substring("--out-dir=".Length)
    } elseif ($ExtraArgs[$i] -eq "--timeout" -and ($i + 1) -lt $ExtraArgs.Count) {
        $i++
        $TimeoutSec = [int]$ExtraArgs[$i]
    }
}

$RepoRoot = Split-Path -Parent $PSScriptRoot
$CatalogPath = Join-Path $PSScriptRoot "catalog.toml"

function Resolve-AbsForward {
    param([string]$P)
    $full = if ([System.IO.Path]::IsPathRooted($P)) { $P } else { Join-Path $RepoRoot $P }
    return ([System.IO.Path]::GetFullPath($full)).Replace('\', '/')
}

$OutDirAbs = Resolve-AbsForward $OutDir
New-Item -ItemType Directory -Force -Path $OutDirAbs | Out-Null

$Sysroot = (rustc --print sysroot).Trim()
if ($LASTEXITCODE -ne 0 -or [string]::IsNullOrWhiteSpace($Sysroot)) {
    throw "Failed to determine rustc sysroot."
}
$env:PATH = "$(Join-Path $Sysroot 'bin');$env:PATH"

if ([string]::IsNullOrWhiteSpace($env:PN_BIN)) {
    Push-Location $RepoRoot
    try {
        cargo build --release --bin pn
        if ($LASTEXITCODE -ne 0) { throw "cargo build --release --bin pn failed" }
    } finally {
        Pop-Location
    }
    $PnBin = Join-Path $RepoRoot "target\release\pn.exe"
} else {
    $PnBin = $env:PN_BIN
}
if (-not (Test-Path $PnBin)) {
    throw "pn binary not found at: $PnBin"
}

$TargetCache = if (-not [string]::IsNullOrWhiteSpace($env:PN_TARGET_DIR)) {
    $env:PN_TARGET_DIR
} else {
    Join-Path $RepoRoot "target\real-bugs-cache"
}

$CatalogJson = python -c "import tomllib, json, sys; print(json.dumps(tomllib.load(open(sys.argv[1], 'rb'))))" $CatalogPath
if ($LASTEXITCODE -ne 0) { throw "Failed to parse $CatalogPath via python tomllib" }
$Catalog = $CatalogJson | ConvertFrom-Json

function Format-ShellArg {
    param([string]$Value)
    if ($Value -match '[\s"''\\$`!*?()\[\]{}|&;<>]') {
        return "'" + $Value.Replace("'", "'\''") + "'"
    }
    return $Value
}

function Invoke-TargetRun {
    param(
        $CaseObj,
        [string]$Role,
        [string]$TargetCrate,
        [bool]$UseFull,
        [string]$AnalysisBase
    )

    $ManifestPath = Join-Path (Join-Path $RepoRoot ($CaseObj.path.Replace('/', '\'))) "Cargo.toml"
    New-Item -ItemType Directory -Force -Path $AnalysisBase | Out-Null

    $env:CARGO_TARGET_DIR = $TargetCache
    Remove-Item Env:\RUSTC_WRAPPER -ErrorAction SilentlyContinue
    Remove-Item Env:\PN_FLAGS -ErrorAction SilentlyContinue

    cargo clean -p $TargetCrate --manifest-path $ManifestPath 2>$null | Out-Null

    $pnFlagList = [System.Collections.Generic.List[string]]::new()
    $pnFlagList.Add("-m")
    $pnFlagList.Add($CaseObj.mode)
    $pnFlagList.Add("--pn-analysis-dir")
    $pnFlagList.Add($AnalysisBase)
    $pnFlagList.Add("-p")
    $pnFlagList.Add($TargetCrate)
    if ($UseFull) {
        $pnFlagList.Add("--full")
    }

    $env:RUSTC_WRAPPER = $PnBin
    $env:PN_FLAGS = ($pnFlagList | ForEach-Object { Format-ShellArg $_ }) -join " "
    if ([string]::IsNullOrWhiteSpace($env:PN_LOG)) { $env:PN_LOG = "info" }

    $stdoutLog = Join-Path $AnalysisBase "${Role}_stdout.log"
    $stderrLog = Join-Path $AnalysisBase "${Role}_stderr.log"

    $cargoArgs = if ($Role -eq "driver") {
        @("build", "--manifest-path", $ManifestPath)
    } else {
        @("build", "-p", $TargetCrate, "--manifest-path", $ManifestPath)
    }

    Write-Host ("==> [{0}] ({1}) crate={2} mode={3}{4}" -f $CaseObj.id, $Role, $TargetCrate, $CaseObj.mode, $(if ($UseFull) { " --full" } else { "" }))

    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $proc = Start-Process -FilePath "cargo" -ArgumentList $cargoArgs -NoNewWindow -PassThru `
        -RedirectStandardOutput $stdoutLog -RedirectStandardError $stderrLog
    $finished = $proc.WaitForExit($TimeoutSec * 1000)
    $timedOut = -not $finished
    if ($timedOut) {
        try { $proc.Kill() } catch {}
    }
    $sw.Stop()
    $exitCode = if ($timedOut) { 124 } else { $proc.ExitCode }

    Remove-Item Env:\RUSTC_WRAPPER -ErrorAction SilentlyContinue
    Remove-Item Env:\PN_FLAGS -ErrorAction SilentlyContinue

    $reportFile = Get-ChildItem -Path $AnalysisBase -Filter "report.txt" -Recurse -File -ErrorAction SilentlyContinue | Select-Object -First 1
    $summaryFile = Get-ChildItem -Path $AnalysisBase -Filter "summary.json" -Recurse -File -ErrorAction SilentlyContinue | Select-Object -First 1

    $bugCount = $null
    $rulesFound = @()
    if ($reportFile) {
        $txt = Get-Content $reportFile.FullName -Raw
        if ($txt -match 'Bug count:\s*(\d+)') {
            $bugCount = [int]$Matches[1]
        }
        $ruleMatches = [regex]::Matches($txt, '\[(PN\d{3})\]')
        $rulesFound = @($ruleMatches | ForEach-Object { $_.Groups[1].Value } | Select-Object -Unique)
    }

    $metrics = $null
    if ($summaryFile) {
        try {
            $metrics = (Get-Content $summaryFile.FullName -Raw | ConvertFrom-Json).metrics
        } catch {}
    }

    $status = if ($timedOut) {
        "TIMEOUT"
    } elseif ($exitCode -ne 0 -and -not $reportFile) {
        "BUILD_OR_PN_ERR"
    } elseif (-not $reportFile) {
        "NO_REPORT"
    } elseif ($bugCount -eq 0) {
        "MISSED"
    } else {
        $expectedSet = @($CaseObj.expected_rules)
        $hitExpected = $false
        foreach ($r in $rulesFound) {
            if ($expectedSet -contains $r) { $hitExpected = $true; break }
        }
        if ($hitExpected) { "DETECTED_EXPECTED" } else { "DETECTED_OTHER" }
    }

    return [PSCustomObject]@{
        id              = $CaseObj.id
        category        = $CaseObj.category
        kind            = $CaseObj.kind
        source          = $CaseObj.source
        role            = $Role
        target_crate    = $TargetCrate
        mode            = $CaseObj.mode
        expected_rules  = @($CaseObj.expected_rules)
        status          = $status
        bug_count       = $bugCount
        rules_found     = $rulesFound
        places          = if ($metrics) { $metrics.places } else { $null }
        transitions     = if ($metrics) { $metrics.transitions } else { $null }
        state_classes   = if ($metrics) { $metrics.state_classes } else { $null }
        truncated       = if ($metrics) { $metrics.truncated } else { $null }
        confidence      = if ($metrics) { $metrics.confidence } else { $null }
        exit_code       = $exitCode
        elapsed_ms      = [int]$sw.ElapsedMilliseconds
        report_path     = if ($reportFile) { $reportFile.FullName } else { $null }
    }
}

$Results = [System.Collections.Generic.List[object]]::new()
foreach ($c in $Catalog.cases) {
    if (-not [string]::IsNullOrWhiteSpace($Filter)) {
        if ($c.id -notlike "*$Filter*" -and $c.category -notlike "*$Filter*") {
            continue
        }
    }

    if ($c.kind -eq "crate-dep" -and -not [string]::IsNullOrWhiteSpace($c.upstream_crate)) {
        $Results.Add((Invoke-TargetRun -CaseObj $c -Role "driver" -TargetCrate $c.driver_crate -UseFull $false -AnalysisBase "$OutDirAbs/$($c.id)/driver"))
        $Results.Add((Invoke-TargetRun -CaseObj $c -Role "upstream" -TargetCrate $c.upstream_crate -UseFull $true -AnalysisBase "$OutDirAbs/$($c.id)/upstream"))
    } else {
        $Results.Add((Invoke-TargetRun -CaseObj $c -Role "driver" -TargetCrate $c.driver_crate -UseFull $false -AnalysisBase "$OutDirAbs/$($c.id)"))
    }
}

$ResultsJsonPath = Join-Path $OutDirAbs "results.json"
$Results | ConvertTo-Json -Depth 6 | Set-Content -Path $ResultsJsonPath -Encoding UTF8

Write-Host ""
Write-Host "=== Real-Bugs Experiment Summary ($($Results.Count) runs) ==="
$Results | Select-Object id, category, role, mode, status, bug_count, @{N='rules';E={$_.rules_found -join ','}}, state_classes, truncated | Format-Table -AutoSize
Write-Host "Saved JSON results to: $ResultsJsonPath"
