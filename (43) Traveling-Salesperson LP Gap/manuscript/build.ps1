param([string[]]$Papers=@('binary','sparse','half','strips'))
$ErrorActionPreference='Stop'
$Top=Split-Path -Parent $PSScriptRoot
$Output=Join-Path $Top 'output/pdf'
New-Item -ItemType Directory -Force -Path $Output | Out-Null
foreach ($Paper in $Papers) {
    $Work=Join-Path $Top "tmp/pdfs/$Paper"
    New-Item -ItemType Directory -Force -Path $Work | Out-Null
    Copy-Item -Path (Join-Path $PSScriptRoot '*.tex'),(Join-Path $PSScriptRoot '*.bib') -Destination $Work -Force
    Push-Location -LiteralPath $Work
    try {
        foreach($Pass in 1,2,3){
            & pdflatex --disable-installer -interaction=nonstopmode -halt-on-error -file-line-error "$Paper.tex" *> "pass$Pass.txt"
            if($LASTEXITCODE) { Get-Content "pass$Pass.txt" -Tail 25; throw 'TeX failed' }
            if ($Pass -eq 1) {
                & bibtex $Paper *> 'biblog.txt'
                if($LASTEXITCODE) { Get-Content 'biblog.txt' -Tail 20; throw 'BibTeX failed' }
            }
        }
        Get-Content "pass3.txt" | Select-String -Pattern 'full \\[hv]box|Warning|Output written|[Ee]rror'
        Copy-Item -LiteralPath "$Paper.pdf" -Destination $Output -Force
    } finally {
        Pop-Location
    }
}
