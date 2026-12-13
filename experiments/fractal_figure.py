"""Draw fractal-rivals-zoom.png: a slice of the 3-rival race (rehearsal 1, swinging force), rival 1 and 2
starting with different outside words and wholeness, zoomed 10, 100 and 1000 times into an edge found by halving."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
import importlib.util, os
_s = importlib.util.spec_from_file_location("fractal", os.path.join(os.path.dirname(os.path.abspath(__file__)), "fractal.py"))
_m = importlib.util.module_from_spec(_s); _s.loader.exec_module(_m); run = _m.run
R3=np.ones((3,3))-np.eye(3); lam=lambda t: .5+.45*np.sin(t); G=150
def grid(cx,cy,w):
    xs=np.linspace(cx-w/2,cx+w/2,G); ys=np.linspace(cy-w/2,cy+w/2,G)
    X,Y=np.meshgrid(xs,ys); M=G*G
    S=np.zeros((M,3,3)); S[:,:,1]=0.3; S[:,:,2]=0.6; S[:,0,1]=0.5; S[:,0,2]=0.4; S[:,1,1]=0.15; S[:,1,2]=0.85
    S[:,0,0]=X.ravel(); S[:,1,0]=Y.ravel(); S[:,2,0]=0.4
    Z=run(np.clip(S,0,1),lam,R3,rho=1.0,T=200)
    C=Z[...,0]; w_=C.argmax(-1); o=np.where(C.max(-1)>0.5,w_,3)
    return xs,ys,o.reshape(G,G)
cmap=ListedColormap(['#257de0','#f47230','#00b894','#d9d9d9'])
xs,ys,o=grid(0.5,0.5,0.96)
# pick an edge point between rival1 and rival2 near center
def fate(x,y):
    S=np.zeros((1,3,3)); S[:,:,1]=0.3; S[:,:,2]=0.6; S[:,0,1]=0.5; S[:,0,2]=0.4; S[:,1,1]=0.15; S[:,1,2]=0.85; S[0,0,0]=x; S[0,1,0]=y; S[0,2,0]=0.4
    C=run(S,lam,R3,rho=1.0,T=200)[...,0]; return int(C.argmax(-1)[0]) if C.max()>0.5 else 3
d=np.argwhere(((o[:,1:]==0)&(o[:,:-1]==1))|((o[:,1:]==1)&(o[:,:-1]==0)))
print(len(d)); r,c=d[len(d)//2]; cy=ys[r]; a,b=xs[c],xs[c+1]; fa=fate(a,cy)
for _ in range(40):
    m=(a+b)/2
    if fate(m,cy)==fa: a=m
    else: b=m
cx=(a+b)/2
fig,ax=plt.subplots(1,4,figsize=(16,4.4))
for n,w in enumerate([0.96,0.096,0.0096,0.00096]):
    if n: xs,ys,o=grid(cx,cy,w)
    ax[n].imshow(o,origin='lower',extent=[xs[0],xs[-1],ys[0],ys[-1]],cmap=cmap,vmin=0,vmax=3,interpolation='nearest')
    ax[n].set_title(['Whole slice','Zoom x10','Zoom x100','Zoom x1000'][n],fontsize=12,color='#191919')
    ax[n].set_xticks([]);ax[n].set_yticks([])
    if n==0: ax[n].plot(cx,cy,'o',mfc='none',mec='#191919',ms=10)
ax[0].set_xlabel('Rival 1 starting hold →',color='#666666'); ax[0].set_ylabel('Rival 2 starting hold →',color='#666666')
from matplotlib.patches import Patch
fig.legend(handles=[Patch(color=c,label=l) for c,l in zip(['#257de0','#f47230','#00b894','#d9d9d9'],['Rival 1 wins','Rival 2 wins','Rival 3 wins','No winner yet'])],loc='lower center',ncol=4,frameon=False,fontsize=11)
fig.suptitle('Three rivals, rehearsal on, swinging force: rivals start with different outside words and wholeness; the edge between winners stays a clean curve at every zoom',fontsize=13,color='#191919')
plt.tight_layout(rect=[0,0.07,1,0.94]); plt.savefig('fractal-rivals-zoom.png',dpi=110)
print('done',cx,cy)
