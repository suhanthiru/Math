# Run from a regular PowerShell 7 console. Does not install dependencies.
param([string]$Python="python", [string]$Lean="lean", [switch]$Build)
$ErrorActionPreference = "Stop"
Set-Location -LiteralPath $PSScriptRoot
function Invoke-VerifiedStep([string]$Program,[string[]]$Parameters) {
    Write-Host ("`n> {0} {1}" -f $Program, ($Parameters -join ' '))
    & $Program @Parameters
    if ($LASTEXITCODE -ne 0) { throw "Check failed in $Program ($LASTEXITCODE)" }
}
Invoke-VerifiedStep node @("controls.js")
Invoke-VerifiedStep node @("template.js")
Invoke-VerifiedStep node @("controls.js","structure/sharp.txt")
Invoke-VerifiedStep $Python @("-B","audit.py")
Invoke-VerifiedStep $Lean @("Reduction.lean")
Push-Location -LiteralPath lower
try {
    Invoke-VerifiedStep node @("verify.cjs")
    Invoke-VerifiedStep node @("negative.cjs")
} finally { Pop-Location }
Push-Location -LiteralPath structure
try {
    Invoke-VerifiedStep node @("check.js","proof.json","5")
    Invoke-VerifiedStep node @("challenge.js")
    if ($Build) { Invoke-VerifiedStep "..\build.cmd" @() }
    Invoke-VerifiedStep ".\four.exe" @("..\star.cert")
    Invoke-VerifiedStep node @("challenge-four.js")
} finally { Pop-Location }
foreach ($file in 'scan.js','verify.js','join.js','check-join.js') {
    Invoke-VerifiedStep node @("upper/$file")
}
Write-Host "Finished the restricted checks."
