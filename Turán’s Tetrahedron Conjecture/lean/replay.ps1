# Run from PowerShell. Uses only Lean 4.24.0 and its Init library.
[CmdletBinding()]
param([string] $LeanExe = "")
$ErrorActionPreference = 'Stop'
$originalPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    if (-not $LeanExe) {
        $localCompiler = Join-Path $PSScriptRoot 'lean-4.24.0-windows/bin/lean.exe'
        if (Test-Path -LiteralPath $localCompiler) {
            $LeanExe = $localCompiler
        } else {
            $LeanExe = 'lean'
        }
    }
    $env:LEAN_PATH = $PSScriptRoot
    $version = & $LeanExe --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.24\.0[, )]') {
        throw 'Lean 4.24.0 is required for this replay.'
    }
    Write-Output $version
    foreach ($name in 'Reduction','Sampling','Hessian','Cuts') {
        Write-Output "Checking $name.lean"
        & $LeanExe -DwarningAsError=true -o "$name.olean" "$name.lean"
        if ($LASTEXITCODE -ne 0) { throw "Failed while checking $name.lean" }
    }
} finally {
    $env:LEAN_PATH = $originalPath
    Pop-Location
}
