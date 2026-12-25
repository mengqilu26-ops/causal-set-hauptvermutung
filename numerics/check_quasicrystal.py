"""Boost-invariant quasicrystal in d=3: P={x in Z[sqrt2]^3 : q*(x*)<=w^2}, q=x^2+y^2-sqrt2 t^2.
Counts in causal diamonds of random position, direction and boost against density*volume.
The effective Lambda is the least L with |N-mu| <= sqrt(L mu)+L.  A Poisson sprinkling and Z^3 are controls."""
import numpy as np
rng=np.random.default_rng(1); S=2**.5; k=2**.25; w=2.0
dens=(4/3)*np.pi*w**3/k/(2*S)**3/k      # per unit physical volume dT dx dy, T=k t
def cand(lo,hi,W):                        # a+b sqrt2 in [lo,hi], |a-b sqrt2|<=W
    b=np.arange(np.floor((lo-W)/(2*S)),np.ceil((hi+W)/(2*S))+1)
    out=[]
    for da in range(-int(W)-2,int(W)+3):
        a=np.round(b*S)+da; x=a+b*S; y=a-b*S
        m=(x>=lo)&(x<=hi)&(abs(y)<=W); out.append(np.c_[x[m],y[m]])
    return np.concatenate(out)
def cone(p,q,T,x,y):
    f=lambda d0,d1,d2:(d0>=0)&(d0*d0>=d1*d1+d2*d2)
    return f(T-p[0],x-p[1],y-p[2])&f(q[0]-T,q[1]-x,q[2]-y)
def count(p,q,tau,mode):
    """for each T slice the diamond lies in |x-axis point| <= bounded box; enumerate"""
    n=0; 
    if mode=='qc': Ts=cand(p[0]/k,q[0]/k,w/k); Ts,ts=Ts[:,0]*k,Ts[:,1]
    else: Ts=np.arange(np.ceil(p[0]),q[0]+1); ts=0*Ts
    for T,tst in zip(Ts,ts):
        if T>q[0]: continue
        a,b=T-p[0],q[0]-T
        x0,x1=max(p[1]-a,q[1]-b),min(p[1]+a,q[1]+b); y0,y1=max(p[2]-a,q[2]-b),min(p[2]+a,q[2]+b)
        if x0>x1 or y0>y1: continue
        if mode=='qc': X=cand(x0,x1,w); Y=cand(y0,y1,w)
        else:
            X=np.arange(np.ceil(x0),np.floor(x1)+1); Y=np.arange(np.ceil(y0),np.floor(y1)+1)
            X=np.c_[X,0*X]; Y=np.c_[Y,0*Y]
        if len(X)*len(Y)==0: continue
        A,B=X[:,None,0],Y[None,:,0]
        m=cone(p,q,T,A,B)
        if mode=='qc': m&=(X[:,None,1]**2+Y[None,:,1]**2+S*tst**2<=w*w)
        n+=int(m.sum())
    return n
def Lam(N,mu):
    d=abs(N-mu); return ((-mu**.5+(mu+4*d)**.5)/2)**2
cd=np.pi/12

if __name__=="__main__":
    import sys,time
    # usage: check_quasicrystal.py tau rapidity samples ; run several in parallel, each stops after 50 s
    tau,rap,n=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); r={'qc':[],'Z3':[]}; t0=time.time()
    rng=np.random.default_rng(1000*tau+int(10*rap))
    while len(r['qc'])<n and time.time()-t0<50:
        th=rng.uniform(0,2*np.pi)
        v=tau*np.array([np.cosh(rap),np.sinh(rap)*np.cos(th),np.sinh(rap)*np.sin(th)])
        p=rng.uniform(-50,50,3); V=cd*tau**3
        r['qc'].append(Lam(count(p,p+v,tau,'qc'),dens*V)); r['Z3'].append(Lam(count(p,p+v,tau,'Z3'),V))
    print(f"tau={tau:3d} boost=e^{rap:g} samples={len(r['qc']):3d} mean count={dens*cd*tau**3:8.1f}  max Lambda: quasicrystal {max(r['qc']):6.2f}   Z^3 {max(r['Z3']):8.2f}",flush=True)
