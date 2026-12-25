"""Checks for conformal.tex. Needs numpy.
(1) Plane wave -dUdV+e^{2b}dX^2+e^{-2b}dY^2, b=B sin U, against the averaged flat metric:
    share of pairs whose order differs, in a unit cell of the flat frame and in a unit cell of the wave frame.
(2) Direct integration of null geodesics confirms the order formula used in (1).
(3) Dimension of the solutions of k.k.dH=0 (all null k) among polynomials of degree <=4."""
import numpy as np, itertools
rng=np.random.default_rng(1); B=0.5
g=np.linspace(0,2*np.pi,20001)
def cum(sgn):
    f=np.exp(sgn*2*B*np.sin(g)); c=np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2*np.diff(g))]); return c
cm,cp=cum(-1),cum(1); am,ap=cm[-1]/(2*np.pi),cp[-1]/(2*np.pi)
def I(c,a,U0,U1):   # integral of the periodic function; difference formed without cancellation
    per=lambda U:np.interp(np.mod(U,2*np.pi),g,c)-a*np.mod(U,2*np.pi)
    return a*(U1-U0)+per(U1)-per(U0)
def orders(U,V,X,Y):
    """differences between point 0 and point 1 of each pair"""
    s=np.where(U[1]>U[0],1,-1); d=np.abs(U[1]-U[0]); dV=s*(V[1]-V[0])
    lo,hi=np.minimum(U[0],U[1]),np.maximum(U[0],U[1]); x2,y2=(X[1]-X[0])**2,(Y[1]-Y[0])**2
    wave=dV>=x2/I(cm,am,lo,hi)+y2/I(cp,ap,lo,hi)
    flat=dV>=x2/(am*d)+y2/(ap*d)
    return wave,flat
n=4_000_000
print("(1) Gamma, share of mismatched pairs in the flat-frame cell, times Gamma/log(Gamma)")
for G in [1e1,1e2,1e3,1e4,1e5]:
    u,v,x,y=rng.random((4,2,n)); w,f=orders(G*u,v/G,x,y); m=np.mean(w!=f)
    print(f"  {G:8.0f} {m:.3e} {m*G/np.log(G):.3f}   related pairs {f.mean():.3f}")
u,v,x,y=rng.random((4,2,n)); w,f=orders(3*u,3*v,x,y); print("  wave-frame cell (size 3,3,1,1): mismatch",np.mean(w!=f))
print("(2) max |V reached - formula| over 200 null geodesics:",end=" ")
err=0
for _ in range(200):
    U0=rng.random()*6; L=rng.random()*20+.1; p,q=rng.normal(size=2); U=np.linspace(U0,U0+L,20001)
    b=B*np.sin(U); tr=lambda f:np.sum((f[1:]+f[:-1])/2)*(U[1]-U[0])
    X,Y=tr(p*np.exp(-2*b)),tr(q*np.exp(2*b)); V=tr(p*p*np.exp(-2*b)+q*q*np.exp(2*b))
    err=max(err,abs(V-X*X/I(cm,am,U0,U0+L)-Y*Y/I(cp,ap,U0,U0+L))/(1+V))
print(f"{err:.1e}")
print("(3) d, dimension found, (d+1)(d+2)/2")
for d in (2,3,4):
    mons=[m for m in itertools.product(range(5),repeat=d) if sum(m)<=4]
    rows=[]
    for _ in range(3*len(mons)*d):
        x=rng.uniform(-1,1,d); n_=rng.normal(size=d-1); n_/=np.linalg.norm(n_); k=np.r_[1,n_]
        r=[]
        for m in mons:
            t=0
            for a in range(d):
                if m[a]: t+=k[a]*m[a]*np.prod([x[c]**(m[c]-(c==a)) for c in range(d)])
            r.append(t)
        rows.append(np.outer(r,k).ravel())
    s=np.linalg.svd(np.array(rows),compute_uv=False); print("  ",d,int(np.sum(s<1e-9*s[0])),(d+1)*(d+2)//2)
