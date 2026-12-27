"""Build the publication draft with local typesetting tools, no system fonts."""
from io import BytesIO
from pathlib import Path
import os
import sys
from datetime import datetime, timezone
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT/'printdeps'))
os.environ.update(TEMP=str(ROOT),TMP=str(ROOT),TMPDIR=str(ROOT))
import typst
from reportlab.pdfgen.canvas import Canvas
from pypdf import PdfReader,PdfWriter

try:
    raw=typst.compile('note.typ',root=str(ROOT),ignore_system_fonts=True)
except typst.TypstError as exc:
    print(exc.diagnostic)
    raise
doc=PdfReader(BytesIO(raw))
out=PdfWriter()
assert len(doc.pages)==4, len(doc.pages)
for i,page in enumerate(doc.pages,1):
    width,height=float(page.mediabox.width),float(page.mediabox.height)
    overlay=BytesIO()
    sheet=Canvas(overlay,pagesize=(width,height),invariant=1)
    sheet.setFont('Helvetica-Bold',8)
    sheet.setFillColorRGB(.06,.33,.36)
    sheet.drawString(54,height-37,'QUANTUM INFORMATION     /     WERNER STATES')
    sheet.drawRightString(width-54,height-37,'RESEARCH DRAFT     27 DEC 2026')
    sheet.setLineWidth(.5)
    sheet.setStrokeColorRGB(.58,.72,.74)
    sheet.line(54,height-45,width-54,height-45)
    sheet.line(54,47,width-54,47)
    sheet.setFillColorRGB(.23,.32,.36)
    sheet.setFont('Helvetica',8.5)
    sheet.drawString(54,32,'Four-copy undistillability and products of pairs')
    sheet.drawRightString(width-54,32,f'{i}   /   4')
    sheet.save()
    dest=out.add_page(page)
    dest.merge_page(PdfReader(BytesIO(overlay.getvalue())).pages[0])
out.add_metadata({'/Title':'Four-copy undistillability of qutrit Werner states and a class of endpoint witnesses',
                  '/Subject':'Research draft, 27 December 2026'})
out.write('note.pdf')
pages=PdfReader('note.pdf').pages
assert len(pages)==4
for i,page in enumerate(pages,1):
    print(i,len(page.extract_text()),len(page.get('/Annots',[])))
