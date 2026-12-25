"""Exact test of (G2) with nonzero Weyl curvature: d=4 plane waves
ds^2=-2du dv-(e1 w^2 x^2+e2 w^2 y^2)du^2+dx^2+dy^2.  See counterexamples.md, section 5.
The volume of J(p,q) reduces to a one-dimensional integral over 0<u<U."""
import numpy as np
from scipy.integrate import quad
def f(e,x): return np.sin(x) if e>0 else np.sinh(x) if e<0 else x
def ratio(e1,e2,a):            # a=w*U ; V(p,q)/(c_4 tau^4)
    g=lambda s:np.prod([np.sqrt(f(e,a*s)*f(e,a*(1-s))/(a*f(e,a))) for e in (e1,e2)])
    return 6*quad(g,0,1,epsabs=1e-13,epsrel=1e-13)[0]
def mc(e1,e2,w,U,V,n=20_000_000):   # independent check: sample the causal relation itself
    r=np.random.default_rng(7); u=r.random(n)*U; R=1.3*np.sqrt(U*V/2)
    x,y=(r.random((2,n))*2-1)*R; lo,hi=-.2*V,1.2*V; v=lo+r.random(n)*(hi-lo)
    def S(du): return sum(w*z*z*(np.cos(w*du)/np.sin(w*du) if e>0 else np.cosh(w*du)/np.sinh(w*du)) for e,z in ((e1,x),(e2,y)))
    ok=(v>=S(u)/2)&(V-v>=S(U-u)/2)
    return ok.mean()*U*(2*R)**2*(hi-lo)/(np.pi/24*(2*U*V)**2)
print("MC against formula, a=1.5: vacuum",mc(1,-1,1.5,1,.05),ratio(1,-1,1.5)," focusing",mc(1,1,1.5,1,.05),ratio(1,1,1.5))
print("  w*U   vacuum (Ric=0, Weyl!=0): dev/(wU)^2, dev/(wU)^4 | one-direction wave dev/(wU)^2 | conf. flat dev/(wU)^2")
for a in (.05,.1,.3,.7,1,1.5,2):
    d=[ratio(*e,a)-1 for e in ((1,-1),(1,0),(1,1))]
    print(f"  {a:4}  {d[0]/a**2:+.5f} {d[0]/a**4:+.5f} | {d[1]/a**2:+.5f} | {d[2]/a**2:+.5f}")
