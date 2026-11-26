"""Render the phase diagram from boundaries.csv (Matplotlib, NumPy)."""
from pathlib import Path
import csv
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator
from matplotlib.patches import Patch

HERE=Path(__file__).resolve().parent
INK='#1C3342'; MUTED='#49606B'; TEAL='#127254'; BLUE='#BDD7EC'
GREEN='#71CA9A'; CORAL='#F4B59C'; EDGE='#DCE6E4'; PAPER='#FCFCF8'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'text.color':INK,
                     'axes.labelcolor':INK,'xtick.color':MUTED,'ytick.color':MUTED,
                     'mathtext.fontset':'dejavusans','axes.titleweight':'semibold'})
data={int(row['q']):list(map(int,list(row.values())[1:])) for row in csv.DictReader((HERE/'boundaries.csv').open())}
cmax=np.sqrt(5)/2
def draw(en=False):
    def T(de,eng): return eng if en else de
    fig=plt.figure(figsize=(9.8,10),facecolor=PAPER)
    fig.text(.08,.954,T('Nullstellen auf der Vollblockfamilie','Root locations on the full-block slice'),fontsize=20,weight='bold')
    fig.text(.08,.920,T('Projektive Rang-5-Konstruktion von Cinna Davis','Projective rank-five construction of Cinna Davis'),fontsize=12,color=MUTED)
    handles=[Patch(facecolor=BLUE,label=T('Reell, verzahnt','Real, interlacing')),Patch(facecolor=GREEN,label=T('Reell, unverzahnt','Real, no interlacing')),Patch(facecolor=CORAL,label=T('Komplexe Nullstellen*','Nonreal roots*'))]
    fig.legend(handles=handles,loc='upper left',bbox_to_anchor=(.072,.904),frameon=False,ncol=3,
               columnspacing=2.0,handlelength=1.5,handleheight=1,fontsize=11)
    fig.text(.08,.843,T('Berechnete Übergänge nach Feldgröße','Exact transitions by field size'),weight='bold',fontsize=15)
    ax=fig.add_axes([.16,.548,.77,.26],facecolor=PAPER)
    qrows=[17,25,64,256,1024,65536,None]
    lo,hi=.74,3.22
    for i,Q in enumerate(qrows):
        fr=(1,cmax,cmax) if Q is None else tuple(m/Q**3.5 for m in data[Q])
        x1,x2,x3=fr
        for x,y,col in [(lo,x1,BLUE),(x1,x2,GREEN),(x2,hi,CORAL)]:
            ax.barh(i,y-x,left=x,height=.63,color=col)
        ax.plot([x1,x2],[i,i],'|',ms=13,color=INK,markeredgewidth=1)
        if Q in (17,None):
            for x,dx,align in [(x1,-.02,'right'),(x2,.02,'left')]:
                val=f'{x:.3f}'.rstrip('0').rstrip('.')
                if not en: val=val.replace('.',',')
                ax.text(x+dx,i,val,fontsize=8,va='center',ha=align,weight='bold',
                        bbox=dict(boxstyle='round,pad=0.07',facecolor=PAPER,edgecolor='none',alpha=.92))
    ax.set_xlim(lo,hi);ax.set_ylim(len(qrows)-.46,-.63)
    ax.set_yticks(range(len(qrows)),['17','25','64','256','1 024','65 536',T('Grenzwert','Limit')])
    ax.tick_params(axis='both',length=0,pad=5)
    ax.text(-.10,1.04,'$q$',transform=ax.transAxes,weight='bold')
    ticks=[0.75,1,1.5,2,2.5,3]
    labs=[str(s).replace('.',',') if not en else str(s) for s in ticks]
    ax.set_xticks(ticks,labs)
    ax.set_xlabel(T('Skalierte Punktzahl','Scaled label count')+'   $c=m/q^{7/2}$',fontsize=11,labelpad=4)
    for spine in ax.spines.values(): spine.set_visible(False)
    fig.text(.081,.464,T('* Ab dem ersten komplexen Paar. Bei q = 17 hat zunächst nur F* nichtreelle Nullstellen',
                          '* Shading starts with the first nonreal pair. At q = 17 only F* has nonreal roots for'),
             fontsize=9.2,color=MUTED)
    fig.text(.081,.446,T('   (m = 61 775 und 61 776). Ab m = 61 777 haben beide Polynome nichtreelle Nullstellen.',
                        '   m = 61 775 and 61 776. From 61 777 onward both polynomials have nonreal roots.'),fontsize=9.2,color=MUTED)
    fig.text(.08,.391,T('Wo liegen die Nullstellen für große Felder?','Where are the roots for large fields?'),weight='bold',fontsize=15)
    bx=fig.add_axes([.16,.143,.77,.205],facecolor=PAPER)
    xmin=.54;xmax=1.31
    for a,b,col in [(xmin,1,BLUE),(1,cmax,GREEN),(cmax,xmax,CORAL)]: bx.axvspan(a,b,color=col,alpha=.56,lw=0)
    xs=np.linspace(xmin,cmax,800)
    disc=np.sqrt(np.maximum(0,5-4*xs**2))
    for branch in (1,-1):
        for side in (1,-1):
            bx.plot(xs,side*np.sqrt((3+branch*disc)/2),lw=2.1,color=INK)
    bx.axhline(0,color=TEAL,lw=1.5,ls=(0,(4,3)))
    bx.text(.556,.10,T('F* bei x = −1','F* at x = −1'),color=TEAL,fontsize=8.8)
    bx.axvline(1,color=MUTED,linestyle=':',lw=1)
    bx.axvline(cmax,color=MUTED,linestyle=':',lw=1)
    for y in [np.sqrt(1.5),-np.sqrt(1.5)]:
        bx.scatter([cmax],[y],s=25,c=INK,zorder=4)
    bx.text((cmax+xmax)/2,.55,T('vier Wurzeln\nwerden komplex','four roots\nbecome nonreal'),
            ha='center',va='center',fontsize=9,color=INK)
    bx.set_xlim(xmin,xmax);bx.set_ylim(-1.70,1.70)
    bx.set_yticks([-1.5,0,1.5],['−1.5' if en else '−1,5','0','1.5' if en else '1,5'])
    bx.set_ylabel(r'$y=\sqrt{q}\,(x+1)$')
    bx.set_xticks([.6,.8,1,cmax,1.3],['0.6' if en else '0,6','0.8' if en else '0,8','1',r'$\sqrt{5}/2$','1.3' if en else '1,3'])
    bx.tick_params(length=0,pad=6);bx.set_xlabel('$c$',labelpad=2)
    for s in bx.spines.values(): s.set_visible(False)
    fig.text(.08,.070,T('Die vier durchgezogenen Kurven sind gemeinsame Grenzlagen von H* und F*.',
                          'The four solid curves are limiting root positions shared by H* and F*.'),fontsize=9.7,color=MUTED)
    fig.text(.08,.051,T('Ihre kleinen Abstände bei endlichem q entscheiden über die Verzahnung.',
                          'Their small separations at finite q determine the interlacing order.'),fontsize=9.7,color=MUTED)
    fig.text(.08,.018,'Lieb–Stefanowicz   ·   26.11.2026',fontsize=8.5,color=MUTED)
    fig.text(.93,.018,T('Diskriminantenschwellen bei q = 17: anon5376, §002','Discriminant thresholds at q = 17: anon5376, §002'),ha='right',fontsize=7.3,color=MUTED)
    suf='EN' if en else 'DE'
    fig.savefig(HERE/f'Nullstellenbereiche-{suf}.png',dpi=200,facecolor=PAPER)
    fig.savefig(HERE/f'Nullstellenbereiche-{suf}.pdf',facecolor=PAPER,metadata={'Author':'Robert Stefanowicz'})
    plt.close(fig)
if __name__=='__main__': draw();draw(True)
