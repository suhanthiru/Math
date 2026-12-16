$ErrorActionPreference = 'Stop'
$env:TEMP = (Resolve-Path level2/scratch).Path
$env:TMP = $env:TEMP
rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C panic=abort --crate-type cdylib level2/rows.rs -o level2/scratch/rows.dll
if ($LASTEXITCODE -ne 0) {throw 'Rust compilation failed'}
