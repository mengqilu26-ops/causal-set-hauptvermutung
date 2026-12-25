"""Checks for frames-counterexample.tex (needs numpy, scipy). About a minute.
Part 1: sup over diamonds J that fit in a T_2-cell of |int_J cos(k x^1)| gamma^{d/4} / V^{1/2}
        must stay bounded as the boost gamma grows (Lemma K1).
Part 2: d=2 sprinkling of the wave metric g_1; smallest Lambda needed in e_0-cells and in T_2-cells,
        tested against the wave volume and against the flat volume."""
import numpy as np
from scipy.special import j1
rng=np.random.default_rng(1)
cd={2:.5,3:np.pi/12,4:np.pi/24}

def wave_int(d,om,kap,tau,m=4000):
    """int over the centred rest-frame diamond of cos(om t+kap x), Gauss-free midpoint rule in t"""
    t=(np.arange(m)+.5)/m*tau/2; R=tau/2-t
    F={2:lambda:2*np.sin(kap*R)/kap, 3:lambda:2*np.pi*R*j1(kap*R)/kap,
       4:lambda:4*np.pi*(np.sin(kap*R)-kap*R*np.cos(kap*R))/kap**3}[d]()
    return 2*np.sum(np.cos(om*t)*F)*tau/2/m

print("Part 1: sup of |int cos| gamma^(d/4)/V^(1/2), k=2pi, cells of height 1")
for d in (2,3,4):
    out=[]
    for g in (1e1,1e2,1e3,1e4,1e5):
        b=np.sqrt(1-1/g**2); best=0
        for _ in range(3000):
            w1=np.sinh(rng.uniform(-1,np.arccosh(g)+1)); 
            wt=0 if d==2 else rng.exponential(.5)
            w0=np.sqrt(1+w1**2+wt**2)
            # w0-b*w1 without cancellation
            h=g*((1+wt**2+w1**2/g**2)/(w0+b*w1) if w1>0 else w0-b*w1)
            tau=rng.uniform(.02,1)/h; k=2*np.pi
            om=k*w1; kap=k*np.sqrt(1+w1**2)
            if kap*tau>800: continue
            best=max(best,abs(wave_int(d,om,kap,tau))*g**(d/4)/np.sqrt(cd[d]*tau**d))
        out.append(best)
    print(" d=%d "%d," ".join("g=%.0e:%.3f"%(g,o) for g,o in zip((1e1,1e2,1e3,1e4,1e5),out)))

def needed(u,v,H):
    """smallest Lambda with |N-mu|<=sqrt(Lambda mu)+Lambda over all intervals between elements.
    H(u,v)=mu of the box [0,u]x[0,v]"""
    o=np.argsort(u); u=u[o]; v=v[o]; n=len(u); r=np.empty(n,int); r[np.argsort(v)]=np.arange(n)
    G=np.zeros((n+1,n+1),np.int32); G[np.arange(n)+1,r+1]=1; G=G.cumsum(0,dtype=np.int32).cumsum(1,dtype=np.int32)
    lam=0
    for i in range(n):
        j=np.arange(i+1,n); j=j[r[j]>r[i]]
        if not len(j): continue
        N=G[j+1,r[j]+1]-G[i,r[j]+1]-G[j+1,r[i]]+G[i,r[i]]
        mu=H(u[j],v[j])-H(u[i],v[j])-H(u[j],v[i])+H(u[i],v[i]); mu=np.maximum(mu,1e-12)
        for dev in (np.abs(N-mu),np.abs(N-2-mu)):   # closed and open interval
            L=((np.sqrt(mu+4*dev)-np.sqrt(mu))/2)**2; lam=max(lam,L.max())
    return lam

print("Part 2: d=2, g_1 = (1+a cos k x) eta, a=.5, k=2pi, cells of null sides 1 in their own frame")
a=.5;k=2*np.pi
# x=(v-u)/sqrt2, dt dx=du dv
c=k/np.sqrt(2)
def H(u,v): return u*v+a*(np.cos(c*(v-u))-0)/c**2*1.0  # d2/dudv cos(c(v-u))/c^2 = cos(c(v-u))
for rho in (1000,4000):
    for name,g in (("e_0 cell",1),("boost 10",10),("boost rho/8",rho/8),("boost rho",rho)):
        res=[]
        for rep in range(3):
            n=rng.poisson(rho*(1+a)); U=rng.random(n)/g+rng.random()*3; V=rng.random(n)*g+rng.random()*3
            keep=rng.random(n)*(1+a)<1+a*np.cos(c*(V-U)); U=U[keep];V=V[keep]
            res.append((needed(U,V,lambda u,v:rho*H(u,v)),needed(U,V,lambda u,v:rho*u*v)))
        m=np.mean(res,0); print(" rho=%d %-12s Lambda against g_1 volume %.1f, against flat volume %.1f"%(rho,name,*m),flush=True)
