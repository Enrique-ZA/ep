"""Reproducible scientific figures for the Rxiv-Maker edition; no fitted parameters."""
from pathlib import Path
import math,json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
OUT=Path(__file__).resolve().parent.parent/'rxiv'/'FIGURES';OUT.mkdir(parents=True,exist_ok=True)
plt.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['Liberation Sans', 'Arimo', 'DejaVu Sans'],
    'mathtext.fontset': 'custom',
    'mathtext.rm': 'Liberation Sans',
    'mathtext.cal': 'STIXGeneral:italic',
    'mathtext.sf': 'Liberation Sans',
    'mathtext.tt': 'Liberation Sans',
    'mathtext.it': 'Liberation Sans:italic',
    'mathtext.bf': 'Liberation Sans:bold',
    'mathtext.fallback': 'stix',
    'font.size': 10,
    'axes.spines.top': False,
    'axes.spines.right': False,
    'axes.unicode_minus': True,
    'pdf.fonttype': 42,
})
a=1/137.035999084;m0=.510426609
xi=a*(1-math.pi*a*math.cos(math.pi/10)**2);ac=a/(2*math.pi)
A=ac*(1+xi*math.log(10)/(2*math.pi)*(1-1/207));B=ac*xi
R=207
for _ in range(10):R=207/(1+A-B*math.log(R))
de=A-B*math.log(R);AF=math.sqrt(.75)/(xi*R);nu=10*xi;C=math.pi/(20*xi);kf=1.5*xi;phase=10*(math.sqrt(a)+a/2)
def mass(n):
 if n==1:d=de
 elif n==5:d=-2/math.pi*math.atan(10/n)*(1+a*(10+math.pi))
 else:d=nu/math.pi*(n*math.atan(C/n)-207*math.atan(C/207))+AF*(math.sin(kf*n+phase)-math.sin(kf*207+phase))
 return m0*(n+d)
def save(fig,name):
 fig.savefig(OUT/f'{name}.pdf',bbox_inches='tight');fig.savefig(OUT/f'{name}.png',dpi=160,bbox_inches='tight');plt.close(fig)
fig,ax=plt.subplots(figsize=(7.0,3.7));N=np.arange(1,40,2);v=np.array([mass(int(n)) for n in N]);lock=N%10==5
ax.plot(N,m0*N,ls='--',lw=1,color='.6',label=r'$Nm_0$')
for mask,marker,label,col in [(~lock,'o','FREE','#236b8e'),(lock,'s','LOCKED','#b85e25')]:ax.scatter(N[mask],v[mask],marker=marker,color=col,label=label,zorder=3)
for n,label,pos in [(1,'electron',(3,4.0)),(5,'up',(7,.5)),(9,'down',(10,6.5))]:
 ax.annotate(label,(n,mass(n)),xytext=pos,fontsize=9,arrowprops={'arrowstyle':'-','color':'.35','lw':.7},bbox={'facecolor':'white','edgecolor':'none','pad':1.5})
ax.set(xlabel='Winding label N',ylabel='Mass (MeV)',xlim=(0,40));ax.legend(frameon=False,ncol=3,loc='upper left');ax.grid(alpha=.15);fig.tight_layout();save(fig,'spectrum')
labels=['e',r'$\mu$',r'$\tau$','u','d','s','c','b','t','W','Z','H']
z=np.array([-.098,-.056,.011,-.030,.045,-.021,.001,.021,.002,-.026,.004,.003]);fixed=np.array([True]*4+[False]*8)
fig,ax=plt.subplots(figsize=(7,3.5));ax.axhspan(-1,1,color='#e7f0f4');ax.axhline(0,color='.5',lw=.8)
for mask,fill,label in [(fixed,'#236b8e','Fixed integer'),(~fixed,'white','Selected integer')]:ax.scatter(np.arange(12)[mask],z[mask],facecolors=fill,edgecolors='#236b8e',s=48,label=label,zorder=3)
ax.set(xticks=np.arange(12),xticklabels=labels,ylabel=r'Pull $(m_{\rm model}-m_{\rm data})/\sigma_{\rm eff}$',ylim=(-1.15,1.15));ax.legend(frameon=False,ncol=2,loc='upper center');fig.tight_layout();save(fig,'residuals')
k=33*m0*(1+de);c=ac*m0;sig=1+math.sqrt(2)
def exact(M):return 2*c*c/(math.sqrt(M*M+4*c*c)+M)*1e6
m2=exact(k*sig);m3=exact(k/sig)
fig,axes=plt.subplots(1,2,figsize=(7,3.2))
for ax,vals,err,pred,scale,title in [(axes[0],[7.49,7.49],[[.19,.19],[.19,.19]],m2*m2,1e5,r'$\Delta m^2_{21}$ ($10^{-5}$ eV$^2$)'),(axes[1],[2.534,2.513],[[.023,.019],[.025,.021]],m3*m3,1e3,r'$\Delta m^2_{31}$ ($10^{-3}$ eV$^2$)')]:
 ax.errorbar(vals,[1,0],xerr=np.array(err),fmt='o',color='#236b8e',capsize=5,label='NuFIT 6.0')
 ax.scatter([pred*scale]*2,[1,0],marker='D',s=42,color='#b85e25',zorder=4,label='Model')
 ax.set(yticks=[1,0],yticklabels=['Without SK','With SK'],xlabel=title,ylim=(-.55,1.65));ax.grid(axis='x',alpha=.2)
axes[0].legend(frameon=False,loc='upper center',fontsize=8,ncol=2);fig.tight_layout();save(fig,'neutrinos')
(OUT/'data.json').write_text(json.dumps({'m0_MeV':m0,'R':R,'delta_e':de,'windings':N.tolist(),'spectrum_MeV':v.tolist(),'table3_rounded_pulls':z.tolist(),'neutrino_exact_eV':[0,m2,m3], 'rounded_pulls_sum_squares':float(z@z), 'pulls_note':'Rounded Table 3 display values; their sum of squares is not the unrounded discrepancy.','splittings_eV2':[m2*m2,m3*m3]},indent=2)+'\n')
assert 7.30e-5<m2*m2<7.68e-5 and 2.511e-3<m3*m3<2.534e-3
print('Figures generated; neutrino intervals checked.')
