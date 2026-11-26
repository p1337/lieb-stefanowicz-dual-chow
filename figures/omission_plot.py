"""Draw the two limiting curves of Theorem 5.1 (no finite-field estimates)."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Patch
from matplotlib.lines import Line2D

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9, "pdf.fonttype":42})
t=np.linspace(0,1.16,600)
j=1+4*t
d=(5+10*t+9*t*t)/4
fig,ax=plt.subplots(figsize=(7.1,3.5))
fig.subplots_adjust(left=.1,right=.98,top=.97,bottom=.29)
ax.fill_between(t, 0,j,color="#dfebf4")
ax.fill_between(t, j,d,color="#81cca5")
ax.fill_between(t, d,7.5,color="#f6e5db")
ax.plot(t,j,color="#206aa1",lw=1.6)
ax.plot(t,d,color="#135331",ls="--",lw=1.8)
ax.scatter([1/3],[7/3],s=23,color="#1b3138",zorder=6)
ax.annotate(r"contact $(1/3,\,7/3)$",xy=(1/3,7/3),xytext=(.04,4.0),arrowprops=dict(arrowstyle="->",lw=.8),fontsize=9)
ax.set(xlim=(0,1.16),ylim=(0,7.5),xlabel=r"Omitted blocks, $t=\lim k/q^{15}$",ylabel=r"Squared label ratio, $c^2$")
ax.spines[['right','top']].set_visible(False)
fig.legend(handles=[Line2D([0],[0],color="#206aa1",label="Interlacing threshold"),
Line2D([0],[0],color="#135331",ls="--",label="Discriminant threshold")],loc="lower left",bbox_to_anchor=(.09,.073),ncol=2,frameon=False)
fig.legend(handles=[Patch(color="#dfebf4",label="Strict interlacing"),Patch(color="#81cca5",label="All real, no interlacing"),Patch(color="#f6e5db",label="Nonreal roots in both")],loc="lower left",bbox_to_anchor=(.09,.0),ncol=3,frameon=False,fontsize=8)
fig.savefig(Path(__file__).with_name("omission-limits.pdf"),metadata={"Author":"Robert Stefanowicz"})
