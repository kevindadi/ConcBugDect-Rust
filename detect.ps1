<#
.SYNOPSIS
Build pn and analyze every Cargo crate under a directory on Windows.

.EXAMPLE
.\detect.ps1 bench\deadlock\intra
.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio
.\detect.ps1 bench\deadlock\intra -m check --spec "INV: !deadlocked"
#>

[CmdletBinding()]
param(
    [Parameter(Position = 0)]
    [string]$DetectDir,

    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]]$PnArgs
)

$ErrorActionPreference = "Continue"

function Show-Usage {
    @"
Usage: .\detect.ps1 <detect-dir> [pn-options...]

Build pn and analyze every Cargo crate under <detect-dir>.
Options after <detect-dir> are forwarded to pn via PN_FLAGS (-p is set per crate).

Examples:
  .\detect.ps1 bench\deadlock\intra
  .\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio
  .\detect.ps1 bench\deadlock\intra -m check --spec "INV: !deadlocked"
  .\detect.ps1 bench\deadlock -m deadlock --por --viz-petrinet --pn-analysis-dir tmp\out

Default pn flags (when none given):
  -m deadlock --pn-analysis-dir <repo>/tmp

Environment:
  PN_BIN          Path to prebuilt pn.exe (skips cargo build when set)
  PN_TARGET_DIR   Shared CARGO_TARGET_DIR across analyzed crates (default: <repo>\target\detect-cache)
  PN_LOG          Log level for pn (default: info)
"@
}

if ([string]::IsNullOrWhiteSpace($DetectDir) -or $DetectDir -eq "-h" -or $DetectDir -eq "--help") {
    Show-Usage
    if ([string]::IsNullOrWhiteSpace($DetectDir)) { exit 1 } else { exit 0 }
}

$RepoRoot = $PSScriptRoot

if (-not $PnArgs -or $PnArgs.Count -eq 0) {
    $defaultTmp = ($RepoRoot.Replace('\', '/') + "/tmp")
    $PnArgs = @("-m", "deadlock", "--pn-analysis-dir", $defaultTmp)
}

function Resolve-AbsoluteAnalysisDir {
    param([string]$RawPath)
    $resolved = if ([System.IO.Path]::IsPathRooted($RawPath)) {
        $RawPath
    } else {
        Join-Path (Get-Location).Path $RawPath
    }
    return ([System.IO.Path]::GetFullPath($resolved)).Replace('\', '/')
}

# Normalize --pn-analysis-dir paths to absolute forward-slash paths so shellwords::split
# does not treat '\' as escapes and Cargo crate CWD changes do not scatter outputs.
$NormalizedArgs = [System.Collections.Generic.List[string]]::new()
$AnalysisDir = ($RepoRoot.Replace('\', '/') + "/tmp")
$hasAnalysisDirFlag = $false
$ModeLabel = "deadlock"

for ($i = 0; $i -lt $PnArgs.Count; $i++) {
    $arg = $PnArgs[$i]
    if ($arg -like "--pn-analysis-dir=*") {
        $val = Resolve-AbsoluteAnalysisDir ($arg.Substring("--pn-analysis-dir=".Length))
        $AnalysisDir = $val
        $hasAnalysisDirFlag = $true
        $NormalizedArgs.Add("--pn-analysis-dir=$val")
    } elseif ($arg -eq "--pn-analysis-dir" -and ($i + 1) -lt $PnArgs.Count) {
        $i++
        $val = Resolve-AbsoluteAnalysisDir ($PnArgs[$i])
        $AnalysisDir = $val
        $hasAnalysisDirFlag = $true
        $NormalizedArgs.Add("--pn-analysis-dir")
        $NormalizedArgs.Add($val)
    } elseif ($arg -like "-m=*" -or $arg -like "--mode=*") {
        $ModeLabel = $arg.Split('=', 2)[1]
        $NormalizedArgs.Add($arg)
    } elseif (($arg -eq "-m" -or $arg -eq "--mode") -and ($i + 1) -lt $PnArgs.Count) {
        $i++
        $ModeLabel = $PnArgs[$i]
        $NormalizedArgs.Add($arg)
        $NormalizedArgs.Add($ModeLabel)
    } else {
        $NormalizedArgs.Add($arg)
    }
}
if (-not $hasAnalysisDirFlag) {
    $NormalizedArgs.Add("--pn-analysis-dir")
    $NormalizedArgs.Add($AnalysisDir)
}

function Format-ShellArg {
    param([string]$Value)
    if ($Value -match '[\s"''\\$`!*?()\[\]{}|&;<>]') {
        return "'" + $Value.Replace("'", "'\''") + "'"
    }
    return $Value
}

$Sysroot = (rustc --print sysroot).Trim()
if ($LASTEXITCODE -ne 0 -or [string]::IsNullOrWhiteSpace($Sysroot)) {
    throw "Failed to determine rustc sysroot."
}
$SysrootBin = Join-Path $Sysroot "bin"
$env:PATH = "$SysrootBin;$env:PATH"

if ([string]::IsNullOrWhiteSpace($env:PN_BIN)) {
    Push-Location $RepoRoot
    try {
        cargo build --release --bin pn
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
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
    Join-Path $RepoRoot "target\detect-cache"
}

$Manifests = Get-ChildItem -Path $DetectDir -Filter "Cargo.toml" -Recurse -File | Sort-Object FullName
if (-not $Manifests -or $Manifests.Count -eq 0) {
    throw "No Cargo.toml found under: $DetectDir"
}

function Get-PackageName {
    param([string]$ManifestPath)
    $inPkg = $false
    foreach ($line in Get-Content $ManifestPath) {
        $t = $line.Trim()
        if ($t -match '^\[(.+)\]$') {
            $inPkg = ($Matches[1].Trim() -eq "package")
            continue
        }
        if ($inPkg -and $t -match '^name\s*=\s*"([^"]+)"') {
            return $Matches[1]
        }
    }
    return (Split-Path -Leaf (Split-Path -Parent $ManifestPath))
}

$env:RUSTC_WRAPPER = $PnBin
$env:CARGO_TARGET_DIR = $TargetCache
if ([string]::IsNullOrWhiteSpace($env:RUST_BACKTRACE)) { $env:RUST_BACKTRACE = "1" }
if ([string]::IsNullOrWhiteSpace($env:PN_LOG)) { $env:PN_LOG = "info" }

$Summary = @()
try {
    foreach ($manifest in $Manifests) {
        $pkgName = Get-PackageName -ManifestPath $manifest.FullName
        cargo clean -p $pkgName --manifest-path $manifest.FullName 2>$null | Out-Null

        $allArgs = @($NormalizedArgs.ToArray()) + @("-p", $pkgName)
        $env:PN_FLAGS = ($allArgs | ForEach-Object { Format-ShellArg $_ }) -join " "

        Write-Host "==> Analyzing $pkgName ($($manifest.FullName))"
        cargo build --manifest-path $manifest.FullName
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

        $reportPath = Join-Path (Join-Path $AnalysisDir $pkgName) "report.txt"
        $result = "N/A"
        $bugCount = "N/A"
        if (Test-Path $reportPath) {
            foreach ($line in Get-Content $reportPath) {
                if ($line -match '^\s*Result:\s*(.+)$') { $result = $Matches[1].Trim() }
                if ($line -match '^\s*Bug count:\s*(\d+)') { $bugCount = $Matches[1].Trim() }
            }
        }
        $Summary += [PSCustomObject]@{
            Crate  = $pkgName
            Mode   = $ModeLabel
            Result = $result
            Bugs   = $bugCount
            Report = $reportPath
        }
    }
} finally {
    Remove-Item Env:\RUSTC_WRAPPER -ErrorAction SilentlyContinue
    Remove-Item Env:\PN_FLAGS -ErrorAction SilentlyContinue
}

Write-Host ""
$Summary | Format-Table -AutoSize
