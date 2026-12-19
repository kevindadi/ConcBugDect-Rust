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
$TierFilter = "all"
for ($i = 0; $i -lt $ExtraArgs.Count; $i++) {
    if ($ExtraArgs[$i] -eq "--out-dir" -and ($i + 1) -lt $ExtraArgs.Count) {
        $i++
        $OutDir = $ExtraArgs[$i]
    } elseif ($ExtraArgs[$i] -like "--out-dir=*") {
        $OutDir = $ExtraArgs[$i].Substring("--out-dir=".Length)
    } elseif ($ExtraArgs[$i] -eq "--timeout" -and ($i + 1) -lt $ExtraArgs.Count) {
        $i++
        $TimeoutSec = [int]$ExtraArgs[$i]
    } elseif ($ExtraArgs[$i] -eq "--tier" -and ($i + 1) -lt $ExtraArgs.Count) {
        $i++
        $TierFilter = $ExtraArgs[$i].ToLowerInvariant()
    } elseif ($ExtraArgs[$i] -like "--tier=*") {
        $TierFilter = $ExtraArgs[$i].Substring("--tier=".Length).ToLowerInvariant()
    }
}
if ($TierFilter -notin @("all", "core", "stretch")) {
    throw "Invalid --tier value '$TierFilter' (expected: all, core, stretch)"
}

$RepoRoot = Split-Path -Parent $PSScriptRoot
$CatalogPath = Join-Path $PSScriptRoot "catalog.toml"
$EvalScript = Join-Path $PSScriptRoot "eval_sarif.py"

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
    $null = $proc.Handle
    $finished = $proc.WaitForExit($TimeoutSec * 1000)
    $timedOut = -not $finished
    if ($timedOut) {
        try { $proc.Kill() } catch {}
    } else {
        $proc.WaitForExit()
    }
    $sw.Stop()
    $exitCode = if ($timedOut) { 124 } elseif ($null -eq $proc.ExitCode) { 0 } else { [int]$proc.ExitCode }

    Remove-Item Env:\RUSTC_WRAPPER -ErrorAction SilentlyContinue
    Remove-Item Env:\PN_FLAGS -ErrorAction SilentlyContinue

    $evalArgs = @(
        $EvalScript, "eval",
        "--catalog", $CatalogPath,
        "--case-id", $CaseObj.id,
        "--role", $Role,
        "--target-crate", $TargetCrate,
        "--analysis-dir", $AnalysisBase,
        "--repo-root", $RepoRoot,
        "--exit-code", "$exitCode",
        "--elapsed-ms", "$([int]$sw.ElapsedMilliseconds)"
    )
    if ($timedOut) {
        $evalArgs += "--timed-out"
    }
    $evalJson = python @evalArgs
    if ($LASTEXITCODE -ne 0 -or [string]::IsNullOrWhiteSpace($evalJson)) {
        throw "eval_sarif.py failed for $($CaseObj.id) ($Role)"
    }
    return ($evalJson | ConvertFrom-Json)
}

$Results = [System.Collections.Generic.List[object]]::new()
foreach ($c in $Catalog.cases) {
    $caseTier = if ($c.PSObject.Properties["tier"] -and -not [string]::IsNullOrWhiteSpace($c.tier)) { $c.tier.ToLowerInvariant() } else { "core" }
    if ($TierFilter -ne "all" -and $caseTier -ne $TierFilter) {
        continue
    }
    if (-not [string]::IsNullOrWhiteSpace($Filter)) {
        $caseFnTag = if ($c.PSObject.Properties["fn_tag"]) { [string]$c.fn_tag } else { "" }
        if ($c.id -notlike "*$Filter*" -and $c.category -notlike "*$Filter*" -and $caseFnTag -notlike "*$Filter*") {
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
ConvertTo-Json -InputObject @($Results) -Depth 6 | Set-Content -Path $ResultsJsonPath -Encoding UTF8

Write-Host ""
Write-Host "=== Real-Bugs Experiment Summary ($($Results.Count) runs, tier=$TierFilter) ==="
$Results | Select-Object id, tier, fn_tag, role, mode, status, bug_count, @{N='rules';E={$_.rules_found -join ','}}, @{N='matched_syms';E={$_.matched_symbols -join ','}}, state_classes, truncated | Format-Table -AutoSize
python $EvalScript summarize --results $ResultsJsonPath
Write-Host "Saved JSON results to: $ResultsJsonPath"
