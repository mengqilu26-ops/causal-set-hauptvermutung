"""Checks for the note null-energy (L-numbers).  numpy, scipy, sympy."""
import numpy as np, sympy as sp
from scipy.optimize import minimize
rng=np.random.default_rng(1)
print("(1) NEC of the beam: Laplacian of (1+r^2)^(-(n-2)/2)")
r=sp.symbols('r',positive=True)
for n in (3,4,5):
    H=(1+r**2)**(-sp.Rational(n-2,2))
    print("  n=%d:"%n, sp.simplify((sp.diff(H,r,2)+(n-1)/r*sp.diff(H,r))*(1+r**2)**sp.Rational(n+2,2)))
print("(2) Ricci tensor of 2dudv+H(X)du^2+dX^2, d=5: only uu, equal to -Lap(H)/2")
u,v,x,y,z=X=sp.symbols('u v x y z'); H=sp.Function('H')(x,y,z)
g=sp.zeros(5); g[0,1]=g[1,0]=1; g[0,0]=H; g[2,2]=g[3,3]=g[4,4]=1; gi=g.inv(); R5=range(5)
G=[[[sum(gi[a,e]*(sp.diff(g[e,b],X[c])+sp.diff(g[e,c],X[b])-sp.diff(g[b,c],X[e])) for e in R5)/2 for c in R5] for b in R5] for a in R5]
Ric=sp.Matrix(5,5,lambda b,c: sp.simplify(sum(sp.diff(G[a][b][c],X[a])-sp.diff(G[a][b][a],X[c])+sum(G[a][a][e]*G[e][b][c]-G[a][c][e]*G[e][b][a] for e in R5) for a in R5)))
print("  ",[(i,j,Ric[i,j]) for i in R5 for j in R5 if Ric[i,j]!=0])
print("(3) d=5: threshold shift D-D0 between flat space and beam, random pairs in the unit box")
def action(P,a,b,T,dl):
    P=np.vstack([a,P.reshape(-1,3),b]); h=T/(len(P)-1); d=np.diff(P,axis=0); m=(P[1:]+P[:-1])/2
    s=1+(m**2).sum(1)/dl**2; A=.5*(d**2).sum()/h+.5*h*(s**-.5).sum()
    gm=-.5*h*(s**-1.5)[:,None]*m/dl**2
    gr=np.zeros_like(P); gr[1:]+=d/h+gm/2; gr[:-1]+=-d/h+gm/2
    return A,gr[1:-1].ravel()
def shifts(dl,N):
    a=rng.uniform(-1,1,(N,3)); b=rng.uniform(-1,1,(N,3)); T=rng.uniform(.05,2,N)
    t=(np.arange(2000)+.5)/2000; up=np.empty(N)
    for i in range(N):
        p=a[i]+t[:,None]*(b[i]-a[i]); up[i]=.5*T[i]*np.mean((1+(p**2).sum(1)/dl**2)**-.5)
    ex=[]
    for i in range(40):
        s=np.linspace(0,1,61)[1:-1,None]; P0=a[i]+s*(b[i]-a[i])
        o=minimize(action,P0.ravel(),args=(a[i],b[i],T[i],dl),jac=True,method='L-BFGS-B',options=dict(maxiter=2000))
        ex.append(o.fun-.5*((b[i]-a[i])**2).sum()/T[i])
    return up.mean(),up[:40].mean(),np.mean(ex),min(ex)
for dl in (.1,.03,.01,.003):
    m,m40,e,lo=shifts(dl,4000)
    print("  delta=%.3f  mean bound (straight path) %.2e = %.2f*delta;  40 pairs: bound %.2e, minimized %.2e (least %.1e)"%(dl,m,m/dl,m40,e,lo))
print("(4) Minkowski, d=4: volume of {r in J+(q), r not in J+(p)}, t<=T, for q-p=(1,1.05,0,0) (barely spacelike)")
def slab(T,N=2000000):
    # sample r-q uniformly in the cone of height T
    t=T*rng.random(N)**(1/4); w=rng.normal(size=(N,3)); w/=np.linalg.norm(w,axis=1)[:,None]; w*=(t*rng.random(N)**(1/3))[:,None]
    dt=t+1; dx=w+np.array([1.05,0,0]); return np.mean(dt**2<(dx**2).sum(1))*np.pi/3*T**4
for T in (10,20,40,80): print("    T=%d  %.4g"%(T,slab(T)))
