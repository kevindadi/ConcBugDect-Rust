<#
.SYNOPSIS
Run ConcBugDect-Rust pointer-analysis (PTA) benchmarks across k-CFA depths on Windows.

.EXAMPLE
.\bench\pta\run_pta_bench.ps1
.\bench\pta\run_pta_bench.ps1 context-sensitivity --k 0,1,2
.\bench\pta\run_pta_bench.ps1 scalability --k 0,1,2 --out-dir tmp\pta-scalability
#>

[CmdletBinding()]
param(
    [string]$Filter = "",

    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]]$ExtraArgs
)

$ErrorActionPreference = "Continue"

$OutDir = "tmp/pta-results"
$TimeoutSec = 120
$KList = @(0, 1, 2)
$StrictSoundness = $false

# Support positional filter OR flags-first invocations (e.g. `run_pta_bench.ps1 --k 0,1,2`).
$AllArgs = [System.Collections.Generic.List[string]]::new()
if ($ExtraArgs) {
    foreach ($a in $ExtraArgs) { $AllArgs.Add($a) }
}
if (-not [string]::IsNullOrWhiteSpace($Filter) -and $Filter.StartsWith("-")) {
    $AllArgs.Insert(0, $Filter)
    $Filter = ""
}

for ($i = 0; $i -lt $AllArgs.Count; $i++) {
    $arg = $AllArgs[$i]
    if ($arg -eq "--out-dir" -and ($i + 1) -lt $AllArgs.Count) {
        $i++
        $OutDir = $AllArgs[$i]
    } elseif ($arg -like "--out-dir=*") {
        $OutDir = $arg.Substring("--out-dir=".Length)
    } elseif ($arg -eq "--timeout" -and ($i + 1) -lt $AllArgs.Count) {
        $i++
        $TimeoutSec = [int]$AllArgs[$i]
    } elseif ($arg -eq "--k" -and ($i + 1) -lt $AllArgs.Count) {
        $i++
        $KList = @($AllArgs[$i] -split '[,;\s]+' | Where-Object { -not [string]::IsNullOrWhiteSpace($_) } | ForEach-Object { [int]$_.Trim() })
    } elseif ($arg -like "--k=*") {
        $KList = @($arg.Substring("--k=".Length) -split '[,;\s]+' | Where-Object { -not [string]::IsNullOrWhiteSpace($_) } | ForEach-Object { [int]$_.Trim() })
    } elseif ($arg -eq "--strict-soundness") {
        $StrictSoundness = $true
    } elseif (-not $arg.StartsWith("-") -and [string]::IsNullOrWhiteSpace($Filter)) {
        $Filter = $arg
    }
}

$RepoRoot = Split-Path -Parent (Split-Path -Parent $PSScriptRoot)
$CatalogPath = Join-Path $PSScriptRoot "catalog.toml"
$EvalScript = Join-Path $PSScriptRoot "eval_pta.py"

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
    Join-Path $RepoRoot "target\pta-bench-cache"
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

function Invoke-PtaCase {
    param($CaseObj, [int]$PtaK, [string]$AnalysisBase)

    $ManifestPath = Join-Path (Join-Path $RepoRoot ($CaseObj.path.Replace('/', '\'))) "Cargo.toml"
    New-Item -ItemType Directory -Force -Path $AnalysisBase | Out-Null

    $env:CARGO_TARGET_DIR = $TargetCache
    Remove-Item Env:\RUSTC_WRAPPER -ErrorAction SilentlyContinue
    Remove-Item Env:\PN_FLAGS -ErrorAction SilentlyContinue

    cargo clean -p $CaseObj.crate_name --manifest-path $ManifestPath 2>$null | Out-Null

    $pnFlags = @(
        "-m", "all",
        "--stop-after", "petrinet",
        "--dump-cir-json",
        "--dump-net-json",
        "--viz-pointsto",
        "--pta-k", "$PtaK",
        "--pn-analysis-dir", $AnalysisBase,
        "-p", $CaseObj.crate_name
    )

    $env:RUSTC_WRAPPER = $PnBin
    $env:PN_FLAGS = ($pnFlags | ForEach-Object { Format-ShellArg $_ }) -join " "
    if ([string]::IsNullOrWhiteSpace($env:PN_LOG)) { $env:PN_LOG = "warn" }

    $stdoutLog = Join-Path $AnalysisBase "stdout.log"
    $stderrLog = Join-Path $AnalysisBase "stderr.log"

    Write-Host ("==> [{0}] k={1} ({2})" -f $CaseObj.id, $PtaK, $CaseObj.category)

    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $proc = Start-Process -FilePath "cargo" -ArgumentList @("build", "--manifest-path", $ManifestPath) `
        -NoNewWindow -PassThru -RedirectStandardOutput $stdoutLog -RedirectStandardError $stderrLog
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
        "--pta-k", "$PtaK",
        "--analysis-dir", $AnalysisBase,
        "--exit-code", "$exitCode",
        "--elapsed-ms", "$([int]$sw.ElapsedMilliseconds)"
    )
    if ($timedOut) { $evalArgs += "--timed-out" }
    $evalJson = python @evalArgs
    if ($LASTEXITCODE -ne 0 -or [string]::IsNullOrWhiteSpace($evalJson)) {
        throw "eval_pta.py failed for $($CaseObj.id) (k=$PtaK)"
    }
    return ($evalJson | ConvertFrom-Json)
}

$Results = [System.Collections.Generic.List[object]]::new()
foreach ($k in $KList) {
    foreach ($c in $Catalog.cases) {
        if (-not [string]::IsNullOrWhiteSpace($Filter)) {
            if ($c.id -notlike "*$Filter*" -and $c.category -notlike "*$Filter*") {
                continue
            }
        }
        $Results.Add((Invoke-PtaCase -CaseObj $c -PtaK $k -AnalysisBase "$OutDirAbs/k$k/$($c.id)"))
    }
}

$ResultsJsonPath = Join-Path $OutDirAbs "results.json"
ConvertTo-Json -InputObject @($Results) -Depth 8 | Set-Content -Path $ResultsJsonPath -Encoding UTF8

Write-Host ""
$Results | Select-Object id, pta_k, status, @{N='must';E={"$($_.must_alias_pass)/$($_.must_alias_total)"}}, @{N='must_not';E={"$($_.must_not_alias_pass)/$($_.must_not_alias_total)"}}, @{N='sum';E={"$($_.summary_pass)/$($_.summary_total)"}}, @{N='ind';E={"$($_.indirect_recall_pass)/$($_.indirect_recall_total)"}}, pta_total_locs, pta_total_constraints, pta_avg_pts_size, pta_build_us, pta_solve_us, pta_export_us | Format-Table -AutoSize

$sumArgs = @($EvalScript, "summarize", "--results", $ResultsJsonPath)
if ($StrictSoundness) { $sumArgs += "--strict-soundness" }
python @sumArgs
$sumRc = $LASTEXITCODE
Write-Host "Saved JSON results to: $ResultsJsonPath"
exit $sumRc
