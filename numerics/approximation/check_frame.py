"""Flatness test read off a causal set (order + interval counts only), d=3.  About 15 s.
A chain a0<a1<a2<a3 gives coordinates: S(x,y)=(N(x,y)/(rho c_d))^(2/d) plays the role of squared
proper time, G=Gram matrix of a_i-a_0, b_i(x)=<a_i-a_0,x-a_0>.  Predicted S(x,y)=-(db)^T G^-1 (db).
defect = rms over probe pairs of |N/rho - c_d S_pred^(d/2)| / rms(N/rho).
Chains are sampled at random; the best conditioned ones are used.  'exact' uses exact volumes."""
import sys, numpy as np
from multiprocessing import Pool
c3=np.pi/12
def mink(n,rng):                  # diamond of volume 1 in 1+2 Minkowski
    T=(1/c3)**(1/3); q=np.c_[rng.uniform(0,T,9*n),rng.uniform(-T/2,T/2,(9*n,2))]
    r=np.hypot(q[:,1],q[:,2]); return q[(r<=q[:,0])&(r<=T-q[:,0])][:n]
def cube(n,rng): return rng.random((n,3))
def relM(p,Q): D=Q-p; return D[:,0]>=np.hypot(D[:,1],D[:,2])
def relC(p,Q): return (Q>=p).all(1)
def volM(p,q): s=(q-p)[0]**2-((q-p)[1:]**2).sum(); return c3*s**1.5 if s>0 and q[0]>p[0] else 0.
def volC(p,q): D=q-p; return D.prod() if (D>0).all() else 0.
def run(job):
    name,gen,rel,vol,n,exact=job; rng=np.random.default_rng(n+exact); P=gen(n,rng); m=min(n,3000)
    up={};dn={}
    def U(i):
        if i not in up: up[i]=rel(P[i],P)
        return up[i]
    def D(i):
        if i not in dn: dn[i]=rel(-P[i],-P)
        return dn[i]
    def N(i,j):
        if exact: return vol(P[i],P[j])
        return np.count_nonzero(U(i)&D(j))/n if U(i)[j] else 0.
    S=lambda i,j:(N(i,j)/c3)**(2/3)
    futs=lambda i:np.count_nonzero(U(i))/n
    lows=[i for i in range(m) if np.count_nonzero(D(i))<.02*n and futs(i)>.4]
    cand=[]
    for _ in range(400):
        lo=lows[rng.integers(len(lows))]
        c=np.flatnonzero(U(lo)[:m]); c=c[rng.permutation(len(c))[:40]]
        c=[j for j in c if j!=lo and .01<N(lo,j)<.1 and futs(j)>.04]
        if not c: continue
        hi=c[0]; mid=np.flatnonzero((U(lo)&D(hi))[:m]); mid=[j for j in mid if j not in (lo,hi)]
        if len(mid)<2: continue
        x=mid[rng.integers(len(mid))]; z=[j for j in mid if U(x)[j] and j!=x]
        if not z: continue
        a=[lo,x,z[rng.integers(len(z))],hi]
        if min(N(a[i],a[i+1]) for i in range(3))<2e-4: continue
        s=np.zeros((4,4))
        for i in range(4):
            for j in range(i+1,4): s[i,j]=s[j,i]=S(a[i],a[j])
        G=.5*(s[1:,1:]-s[0,1:]-s[0,1:,None]); ev=np.linalg.eigvalsh(G/abs(G).max())
        if ev[0]<0<ev[1]: cand.append((ev[1],a,G))
    cand.sort(key=lambda t:-t[0]); res=[]
    for _,a,G in cand[:15]:
        pr=np.flatnonzero(U(a[3])[:m]); pr=[j for j in rng.permutation(pr)[:200] if N(a[3],j)>.001][:25]
        if len(pr)<12: continue
        Gi=np.linalg.inv(G); b={x:np.array([.5*(S(i,x)-S(a[0],x)-S(a[0],i)) for i in a[1:]]) for x in pr}
        e=[];v=[]
        for x in pr:
            for y in pr:
                if x!=y and not U(y)[x]:
                    q=b[y]-b[x]; s=-q@Gi@q; v.append(N(x,y)); e.append(N(x,y)-(c3*s**1.5 if s>0 and q[2]<0 else 0))
        res.append(np.sqrt(np.mean(np.square(e)))/np.sqrt(np.mean(np.square(v))))
    return f"{name:18s}{'exact' if exact else n:>7}   {np.median(res):.4f}   {min(res):.4f}   {len(res)}"
if __name__=="__main__":
    M=("Minkowski 1+2",mink,relM,volM);C=("product order R^3",cube,relC,volC)
    jobs=[s+(n,0) for n in (4000,16000,64000) for s in (M,C)]+[M+(3000,1),C+(3000,1)]
    print('space                   n   median   smallest   frames used')
    with Pool(4) as p:
        for r in p.imap(run,jobs): print(r,flush=True)
    rng=np.random.default_rng(0); n=2000;q=n//4
    A=(rng.random((q,n//2))<.5).astype(np.float32);B=(rng.random((n//2,q))<.5).astype(np.float32)
    print("three-layer (Kleitman-Rothschild) order: longest chain 3, largest interval/n =",((A@B).max()+2)/n)
