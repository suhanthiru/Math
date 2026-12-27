"""Render figures offline in PNG and vector PDF."""
import os
from summarize import ROOT, read
os.environ['MPLCONFIGDIR'] = str(ROOT/'.mpl')
import matplotlib
matplotlib.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D

import csv
import numpy as np

DEST = ROOT/'figures'
DEST.mkdir(exist_ok=True)
INK, MUTED, RULE = '#172C40','#516477','#DBE3EB'
colors = dict(SC='#175B99',SD='#3994BD',AC='#12816C',AD='#CC5128')
names = dict(SC='SGD + L2',SD='SGDW',AC='Adam + L2',AD='AdamW')
styles = dict(SC='-',SD=(0,(3,1.6)),AC=(0,(5,1.6)),AD='-')
plt.rcParams.update({'font.size':10,'text.color':INK,'axes.labelcolor':MUTED,
                     'xtick.color':MUTED,'ytick.color':MUTED,'xtick.labelsize':9,
                     'ytick.labelsize':9,'axes.titlecolor':INK,'axes.spines.top':False,
                     'axes.spines.right':False,'axes.spines.left':False,'axes.edgecolor':RULE,
                     'axes.titleweight':'bold','axes.titlelocation':'left','axes.titlepad':11,
                     'axes.titlesize':11,'axes.axisbelow':True,'grid.color':RULE,
                     'grid.linewidth':.7,'lines.solid_capstyle':'round','pdf.fonttype':42,
                     'xtick.major.size':3,'ytick.major.size':0,'ytick.major.pad':5})

def frame(title,subtitle,shape=(1,3),size=(11.6,4.4),left=.071,top=.72,bottom=.2):
    fig,axes = plt.subplots(*shape,figsize=size)
    fig.subplots_adjust(left=left,right=.978,top=top,bottom=bottom,wspace=.29,hspace=.53)
    fig.text(.04,.955,title,fontsize=16,weight='bold',va='top')
    fig.text(.04,.955-.35/size[1],subtitle,fontsize=10.5,color=MUTED,va='top')
    for ax in axes.flat:
        ax.grid(axis='y')
        ax.tick_params(which='minor',length=0)
    return fig,axes.flat

def save(fig,name,foot):
    fig.text(.04,.035,foot,fontsize=9.3,color=MUTED,va='bottom')
    fig.savefig(DEST/(name+'.png'),dpi=175)
    fig.savefig(DEST/(name+'.pdf'),metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)

def key(fig,arms,y):
    handles = [Line2D([],[],color=colors[a],ls=styles[a],lw=2.5,label=names[a]) for a in arms]
    fig.legend(handles=handles,loc='center left',bbox_to_anchor=(.03,y),
               frameon=False,ncols=len(arms),fontsize=10)

def scatter():
    rows = list(csv.DictReader((ROOT/'tables'/'decomposition.csv').open()))
    fig,axes = frame('The two scatter measures rank the same runs differently',
                     'Each point compares AdamW with coupled momentum SGD on one Gaussian seed at update 4,000.',
                     (1,3),(11.6,4.95),left=.072,top=.735,bottom=.205)
    for j,(metric,title) in enumerate([('R','Total scatter ratio  R'),('NC1','Pseudoinverse  NC1'),('orthogonal','Outside the mean span  R⊥')]):
        ax = axes[j]
        def get(arm):
            return np.array([float(row[metric]) for row in rows if row['arm']==arm and row['t']=='4000'])
        x,y = get('SC'),get('AD')
        lo,hi = min(x.min(),y.min()),max(x.max(),y.max())
        lo,hi = lo-.11*(hi-lo),hi+.11*(hi-lo)
        ax.set_xlim(lo,hi)
        ax.set_ylim(lo,hi)
        ax.set_aspect('equal',adjustable='box')
        ax.plot([lo,hi],[lo,hi],ls='--',lw=1.1,c='#90A1B1')
        ax.scatter(x,y,c=colors['AD'] if (y>x).all() else colors['SC'],
                   s=36,alpha=.85,edgecolors='white',linewidths=.6,zorder=3)
        ax.set_title(title)
        ax.set_xlabel('SGD + L2')
        ax.set_ylabel('AdamW',labelpad=3)
        ax.grid(axis='both')
        ax.locator_params(axis='both',nbins=4)
    save(fig,'scatter','The dashed line marks equality. All 20 pairs fall above it for R and R⊥, and below it for NC1. Smaller values indicate less relative scatter.')

def trend(ax,rows,arm,metric,times,offset=0,floor=0):
    data = {t:[] for t in times}
    for r in rows:
        if r['arm']==arm and r['t'] in data:
            data[r['t']].append(max(floor,r[metric]))
    assert len(set(map(len,data.values())))==1
    low,mid,high = np.quantile(list(data.values()),[.25,.5,.75],axis=1)
    x = np.array(times)+offset
    ax.fill_between(x,low,high,color=colors[arm],alpha=.11,lw=0)
    ax.plot(x,mid,lw=2,color=colors[arm],ls=styles[arm])

def timeline():
    starts = {(r['seed'],r['arm']):r['first'] for r in read('long','runs')}
    rows = read('long','metrics')
    for r in rows:
        r['t'] -= starts[r['seed'],r['arm']]
    times = (0,1,2,5,10,20,30,50,75,100,150,200,300,400,500,750,1000,1250,1500,
             1750,2000,2500,3000,3500,4000,5000,6000,8000,10000,12000,16000,20000,24000,32000)
    fig,axes = frame('After zero error, lower loss can accompany greater scatter',
                     'Gaussian data   /   20 paired seeds   /   same step 0.01 and nominal decay 0.001   /   median and middle 50%',
                     (2,3),(12,7.5),left=.075,top=.755,bottom=.14)
    arms = ['SC','SD','AC','AD']
    key(fig,arms,.824)
    for j,(metric,title,log) in enumerate([('ce','Cross-entropy',1),('within','Within-class trace',1),
           ('between','Between-class trace',0),('R','Total scatter ratio  R',1),('NC1','Pseudoinverse  NC1',1),
           ('D','Simplex defect  D',0)]):
        ax = axes[j]
        for arm in arms:
            trend(ax,rows,arm,metric,times,1)
        ax.set_xscale('log')
        if log:
            ax.set_yscale('log')
        ax.set_xticks([1,11,101,1001,10001,32001],['0','10','100','1k','10k','32k'])
        if j>=3:
            ax.set_xlabel('Updates since first zero error')
        ax.set_title(title)
        ax.set_xlim(1,35000)
    save(fig,'trajectories','Time is log-scaled after adding one. Every run stayed at zero error after its first crossing. The final common checkpoint shown is +32,000.')

def contrasts():
    rows = list(csv.DictReader((ROOT/'tables'/'paired.csv').open()))
    groups = [('base','end','SC','SGD + L2  ·  4,000 steps'),('base','post_3000','SC','SGD + L2  ·  +3,000 after zero'),
              ('base','ce_0.01','SC','SGD + L2  ·  loss 0.01'),('fork','ce_0.01','SC','SGD + L2  ·  common start, loss 0.01'),
              ('long','end','SC','SGD + L2  ·  40,000 steps'),('digits','end','SC','SGD + L2  ·  digits, 4,000 steps'),
              ('base','end','SD','SGDW  ·  4,000 steps'),('base','ce_0.01','SD','SGDW  ·  loss 0.01'),
              ('calibrated','step_500','SD','SGDW  ·  calibrated, 500 steps'),
              ('calibrated','ce_0.01','SD','SGDW  ·  calibrated, loss 0.01')]
    fig,axes = frame('The conclusion depends on decay and training progress',
                     'Paired median difference, AdamW minus the named comparator. A negative value favors AdamW on that measure.',
                     size=(12.2,5.9),left=.265,top=.75,bottom=.175)
    for j,(metric,title) in enumerate([('R','Total scatter ratio  R'),('NC1','Pseudoinverse  NC1'),('D','Simplex defect  D')]):
        ax = axes[j]
        ax.set_title(title)
        ax.axvline(0,lw=1.1,c=INK)
        y = np.arange(len(groups))[::-1].astype(float)
        y[:6] += .65
        ax.set_yticks(y,[g[3] if not j else '' for g in groups])
        ax.set_ylim(-.6,y[0]+.6)
        for pos,(suite,phase,arm,_) in zip(y,groups):
            row, = [r for r in rows if r['rate'] in ('0.01','tuned') and r['phase']==phase and r['suite']==suite
                    and r['metric']==metric and r['a']=='AD' and r['b']==arm]
            assert row['n']=='20'
            lo,mid,hi = [float(row[k]) for k in ('lo','median_delta','hi')]
            color = colors[arm]
            ax.plot([lo,hi],[pos,pos],lw=2,c=color)
            ax.scatter(mid,pos,s=36,c=color,zorder=3,edgecolors='white',linewidths=.6)
        ax.locator_params(axis='x',nbins=5)
        ax.set_xlabel('Paired difference')
    save(fig,'controls','Lines span order statistics 6–15 of 20 seed differences (95.86% pointwise median intervals under independent sampling). Axes differ across panels.')

def gated():
    rows = read('gated','training')
    fig,axes = frame('Feature collapse can coexist with a nonzero classifier row sum',
                     'Class-gated model   /   8 paired perturbations   /   full-batch training to the same limiting loss   /   median and middle 50%',
                     size=(11.8,5.2),top=.655,bottom=.212)
    key(fig,['SC','AD'],.753)
    times = sorted(set(r['t'] for r in rows if r['t']>=100))
    for j,(metric,title) in enumerate([('R','Total scatter ratio  R'),('D','Simplex defect  D'),('rowsum','Classifier row-sum norm')]):
        ax = axes[j]
        for arm in ('SC','AD'):
            trend(ax,rows,arm,metric,times,floor=1e-14)
        ax.set_title(title)
        ax.set_xscale('log')
        ax.set_xticks([100,1000,10000,100000],['100','1k','10k','100k'])
        ax.set_xlabel('Updates')
        if j<2:
            ax.set_yscale('log')
            ax.set_yticks([1e-14,1e-10,1e-6,1e-2])
            ax.set_ylim(3e-15,.07)
        else:
            ax.set_ylim(-.2,7.4)
            ax.text(110000,5.48,'AdamW limit  6.667',ha='right',color=colors['AD'],fontsize=9)
    save(fig,'gated','The first two panels floor values at 10⁻¹⁴ for display. AdamW uses decay 0.6 and SGD uses 0.0008275 to match the limiting margin.')

def validation():
    fig,axes = frame('Matching loss changes how often the metrics disagree',
                     'Each point is a paired difference, AdamW minus momentum SGD with coupled L2. The shaded quadrant marks higher R and lower NC1.',
                     (1,2),(11.6,5.65),left=.093,top=.72,bottom=.194)
    fig.subplots_adjust(wspace=.28)
    for j,(table,label) in enumerate([('runs','At update 4,000'),('crossings','At the first loss 0.01 crossing')]):
        ax = axes[j]
        ax.set_xlim(-.29,.53)
        ax.set_ylim(-.029,.032)
        ax.fill_between([0,.53],-.029,0,color='#E4F2EE')
        ax.axhline(0,c=MUTED,lw=1)
        ax.axvline(0,c=MUTED,lw=1)
        counts = []
        for suite in ('fresh','base'):
            data = {(x['arm'],x['seed']):x for x in read(suite,table) if x['lr']==.01 and
                    (table=='runs' or x['target']==.01)}
            seeds = range(20,100) if suite=='fresh' else range(20)
            def diff(k):
                return np.array([data['AD',s][k]-data['SC',s][k] for s in seeds])
            x,y = diff('R'),diff('NC1')
            assert min(x)>-.29 and max(x)<.53 and min(y)>-.024 and max(y)<.032
            counts.append(int(np.sum((x>0)&(y<0))))
            if suite=='fresh':
                ax.scatter(x,y,edgecolors=colors['SC'],facecolors='white',s=26,alpha=.85,lw=1.1,label='Fresh seeds')
            else:
                ax.scatter(x,y,c=colors['AD'],s=31,edgecolors='white',lw=.6,label='Initial seeds')
        ax.text(.507,-.0265,f'{counts[0]}/80 fresh  ·  {counts[1]}/20 initial',ha='right',color='#126355',weight='bold',fontsize=9.7)
        ax.set_title(label)
        ax.set_xlabel('Difference in total scatter ratio  R')
        ax.set_ylabel('Difference in NC1')
        ax.grid(False)
    axes[0].legend(loc='upper left',frameon=False,fontsize=9)
    save(fig,'validation','The first crossing requires zero errors at both bracketing updates. All 100 pairs reached the target. A lower value indicates less scatter on either axis.')

if __name__=='__main__':
    validation()
    scatter()
    timeline()
    contrasts()
    gated()
