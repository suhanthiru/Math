"""Build the three-page printable summary from the checked figures."""
from pathlib import Path
import os
ROOT = Path(__file__).resolve().parent
os.environ['MPLCONFIGDIR'] = str(ROOT/'.mpl')
import matplotlib
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import ImageReader
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from pypdf import PdfReader

folder = ROOT/'output'/'pdf'
folder.mkdir(parents=True,exist_ok=True)
out = folder/'neural-collapse.pdf'
fonts = Path(matplotlib.get_data_path())/'fonts'/'ttf'
for name,face in [('Body','DejaVuSans'),('Bold','DejaVuSans-Bold'),('Serif','DejaVuSerif')]:
    pdfmetrics.registerFont(TTFont(name,str(fonts/(face+'.ttf'))))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Bold')
ink = '#172C40'
muted = '#516477'
accent = '#076D60'
line = '#CCD9E2'
c = canvas.Canvas(str(out), pagesize=(612,792),invariant=True)
c.setTitle('Which features collapse after the last training error?')
c.setAuthor('Neural Collapse research project')
left = 40
width = 532

def text(x,y,s,size=10,face='Body',color=ink,right=False):
    length = pdfmetrics.stringWidth(s,face,size)
    assert (x-length>14 if right else x+length<598), (s,length)
    c.setFont(face,size)
    c.setFillColor(HexColor(color))
    (c.drawRightString if right else c.drawString)(x,792-y,s)

def rule(y):
    c.setStrokeColor(HexColor(line))
    c.setLineWidth(.65)
    c.line(left,792-y,572,792-y)

def paragraph(y,s,limit,size=10.1,lead=15,face='Body',color=ink):
    style = ParagraphStyle('p',fontName=face,fontSize=size,leading=lead,textColor=HexColor(color))
    p = Paragraph(s,style)
    _,h = p.wrap(width,792)
    p.drawOn(c,left,792-y-h)
    if y+h>limit:
        raise ValueError((y,y+h,limit,s[:40]))

def heading(y,s):
    text(left,y,s,13,'Bold')

def header(page,section):
    text(left,31,'NEURAL COLLAPSE    /    '+section,8.5,'Bold',accent)
    text(572,31,'27 DEC 2026     •     RESEARCH DRAFT',8.5,'Body',muted,True)
    rule(43)
    rule(752)
    text(left,771,'Research note     /     Methods, proof and reproduction code accompany this draft',8,'Body',muted)
    text(572,771,str(page)+'    /    3',8.5,'Bold',accent,True)

def figure(name,top,ratio):
    w = 566
    h = w*ratio
    # Name embedded assets by their pixels, independently of the local project path.
    c.drawImage(ImageReader(str(ROOT/'figures'/(name+'.png'))),23,792-top-h,width=w,height=h,mask='auto')

header(1,'EMPIRICAL RESULT')
text(left,80,'Which features collapse after the',24,'Serif')
text(left,110,'last training error?',24,'Serif')
paragraph(127,'<b>AdamW showed more relative scatter overall but less by conventional NC1.</b> At update 4,000 this happened in all 20 initial pairs and 75 of 80 fresh pairs against coupled momentum SGD. At the first crossing of loss 0.01, the counts fell to 1 of 20 and 9 of 80.',183,10.6,15.5)
figure('validation',186,5.65/11.6)
heading(485,'Balanced Gaussian baseline')
paragraph(496,'Four classes, 16 examples each, have orthogonal unit means in 96 dimensions and isotropic noise of SD 0.35. A bias-free 64-unit ReLU layer feeds a linear softmax classifier. Each seed fixes data, weights and batch order across optimizers. The table gives medians over the initial 20 seeds.',550)
rows = [('Optimizer','First zero','Loss','R','NC1','D'),
        ('Momentum SGD + L2','62.5','0.003775','0.814','0.0357','0.0945'),
        ('Momentum SGDW','62.5','0.000940','1.178','0.0467','0.1042'),
        ('Adam + L2','11','0.002970','0.0276','0.0129','0.0625'),
        ('AdamW','11','0.00000364','1.013','0.0270','0.1046')]
for i,row in enumerate(rows):
    y = 568+i*21
    if i%2==0:
        c.setFillColor(HexColor('#EAF1F6'))
        c.rect(left,792-y-6,width,21,fill=1,stroke=0)
    for j,(x,value) in enumerate(zip([48,265,359,419,493,564],row)):
        text(x,y,value,9.4,'Bold' if i==0 else 'Body',ink,j>0)
paragraph(668,'First zero is the update when every training example is strictly correct. All four groups stayed correct. Other columns are measured at update 4,000. Loss is mean cross-entropy without penalties. R divides within-class by between-class covariance trace. NC1 weights within-class variation by the between-class pseudoinverse. D measures normalized centered Gram distance to a simplex.',741,9.3,13.6,color=muted)
c.showPage()

header(2,'TRAINING CONTROLS')
text(left,79,'Why the rankings change',23,'Serif')
paragraph(96,'The centered means span just three of 64 feature directions. NC1 ignores the other 61. At 4,000 updates the median share of scatter outside the span was 96.4% for AdamW and 94.5% for coupled SGD. The absolute within-class trace under AdamW rose from 6.46 at first zero to 20.26, even as R fell. The between-class trace grew faster, from 1.99 to 20.05.',164)
figure('controls',166,5.9/12.2)
heading(466,'Coupling changes the comparison')
paragraph(478,'The main comparison uses step 0.01, decay 0.001 and batches of 16. SGD uses momentum 0.9. Adam uses betas 0.9 and 0.999, epsilon 10⁻⁸ and bias correction. L2 enters the gradient before the optimizer updates its buffers. SGDW and AdamW shrink the weights separately. On 19 of 20 seeds, switching from coupled SGD to SGDW reversed the R ranking against AdamW. Raising SGDW decay tenfold almost recovered the coupled SGD median R (0.8135 versus 0.8142).',567)
heading(592,'Common starts and similar losses')
paragraph(605,'Both decoupled methods restarted from identical zero-error weights with fresh buffers. Five separate seeds set the AdamW step to 0.000646536, with both shrinkage factors fixed at 0.99999. At update 500 median loss was 0.00889 for AdamW and 0.00941 for SGDW. AdamW had lower R and NC1 in 20 of 20 pairs and lower D in 16. This exploratory check approximately matches progress.',682)
paragraph(691,'The result depends on the data. On balanced UCI digit subsets, AdamW had lower R than coupled SGD in 19 of 20 pairs at 4,000 updates. All comparisons describe training geometry only.',742,9.4,13.5,color=muted)
c.showPage()

header(3,'REDUCED MODEL')
text(left,79,'Feature geometry and classifier centering',21,'Serif')
paragraph(96,'<b>Can AdamW attract unequal features to a centered simplex with zero within-class scatter while the classifier row sum remains nonzero?</b> In a model with class-specific gates the answer is yes, locally. Each example has a trainable positive amplitude on one class-specific coordinate. The entire readout is trainable.',165)
figure('gated',168,5.2/11.8)
heading(440,'What the proof establishes')
paragraph(453,'At the positive equilibrium, all amplitudes agree. Each readout column has a positive target entry p and three negative entries −b, with p − 3b below zero. Centering the readout restores exact alignment without changing softmax predictions. For the parameter range in proof.md, the limiting AdamW update is locally stable below an explicit step threshold. The proof also handles bias correction and zero initial buffers. Full neural collapse would require raw self-duality, which fails here.',551)
heading(572,'Numerical checks and limits')
paragraph(585,'With eight perturbed starts at decay 0.6, the largest AdamW parameter error versus theory reached 1.19 × 10⁻⁶ at 120,000 updates. A second set at decay 0.001 reached 4.93 × 10⁻¹⁰ or less after two million updates, with row-sum norm 0.08246. The initialization supplies the gates. How a dense network might learn them from generic weights remains an open question here.',661)
rule(671)
text(left,689,'SOURCES AND SCOPE',8.5,'Bold',accent)
paragraph(698,'This is a conceptual reproduction. See <link href="https://www.jmlr.org/beta/papers/v27/24-1429.html" color="#076D60">Hong &amp; Ling (2026)</link> on minimizers, <link href="https://arxiv.org/abs/2602.16642" color="#076D60">Zhao et al. (2026)</link> on optimizer choice, and <link href="https://arxiv.org/abs/2611.11526" color="#076D60">Su et al. (2026)</link> on stability. Digits are from <link href="https://doi.org/10.24432/C50P49" color="#076D60">Alpaydin &amp; Kaynak (1998), UCI</link>, CC BY 4.0, sampled and centered. The main note and appendices give precise assumptions, measurements and checks.',747,8.8,12.3,color=muted)
c.showPage()
c.save()
reader = PdfReader(out)
assert len(reader.pages)==3
for page,term in zip(reader.pages,('75 of 80','0.99999','0.08246')):
    assert term in page.extract_text()
assert len(reader.pages[2]['/Annots'])>=4
print('Printable note validated.',out)
