"""Numerical checks of the constructions in counterexamples.md (numpy, scipy; about a minute)."""
import numpy as np
from scipy.special import jv
rng=np.random.default_rng(1)
cd={2:.5,3:np.pi/12,4:np.pi/24}

def lam_needed(N,mu):
    "least L with |N-mu| <= sqrt(L mu)+L"
    d=np.abs(N-mu); r=(-np.sqrt(mu)+np.sqrt(mu+4*d))/2
    return r*r

print("1. Wave lemma: A_d = sup |int_J cos(k.x+phase)| k^{d/2}/sqrt(V), k spacelike, all boosts")
x,w=np.polynomial.legendre.leggauss(1500); t=(x+1)/4; w=w/4      # t in [0,1/2]
def ft(d,om,ka):
    R=.5-t; z=ka*R
    B={2:2*np.sin(z)/ka,3:2*np.pi*R*jv(1,z)/ka,4:4*np.pi*(np.sin(z)-z*np.cos(z))/ka**3}[d]
    return 2*np.sum(w*np.cos(om*t)*B)
for d in (2,3,4):
    best=(0,)
    for ka in np.geomspace(.5,1000,500):
        for q in np.concatenate([[0],np.geomspace(1e-5,1,60)]):   # q = 1-om/ka
            om=ka*(1-q) if q else 0.
            k2=ka*ka-om*om
            best=max(best,(abs(ft(d,om,ka))*k2**(d/4)/cd[d]**.5,ka,om))
    print(f"   d={d}: A={best[0]:.3f} at kappa={best[1]:.2f}, omega={best[2]:.2f}"+("  (proved bound 2.829)" if d==2 else ""))
assert abs(ft(4,0,1e-3)-cd[4])<1e-6 and abs(ft(3,0,1e-3)-cd[3])<1e-6

print("2. d=2 wave metric (1+eps cos kx)eta on the unit-height diamond, eps k^2 = 1")
def counts(u,v):
    n=len(u); o=np.argsort(u); u=u[o]; v=v[o]
    L=((u[:,None]<=u)&(v[:,None]<=v)).astype(np.float32)
    return u,v,L,L@L     # closed interval counts
def wave_int(u1,u2,v1,v2,k):   # int cos(kx) dt dx, x=(u-v)/2
    a=u2-u1;b=v2-v1
    return .5*np.cos(k*((u1+u2)/2-(v1+v2)/2)/2)*(4/k)**2*np.sin(k*a/4)*np.sin(k*b/4)
for rho in (1000,4000,16000):
    n=rng.poisson(rho/2); u,v,L,N=counts(rng.random(n),rng.random(n))
    i,j=np.nonzero(np.triu(L,1)); V=(u[j]-u[i])*(v[j]-v[i])/2; c=N[i,j]
    l1=lam_needed(c,rho*V)
    lam=l1.max(); eps=(np.sqrt(lam/rho)/(4*np.sqrt(2)))**(2/3); eps=eps  # eps=sqrt(lam/rho)k/(2A), k=eps^-1/2
    k=eps**-.5
    dV=eps*wave_int(u[i],u[j],v[i],v[j],k); l2=lam_needed(c,rho*(V+dV))
    s=(12*lam/rho)**.5
    # tau of the pair nearest the two tips; straight line is a lower bound in g2
    p=np.argmin(u+v);q=np.argmax(u+v)
    y=np.linspace(0,1,4001); X=((u[p]-v[p])*(1-y)+(u[q]-v[q])*y)/2
    t1=np.sqrt((u[q]-u[p])*(v[q]-v[p])); t2=t1*np.mean(np.sqrt(1+eps*np.cos(k*X)))
    print(f"   rho={rho:6d} n={n} Lambda needed: flat {l1.max():.2f}, wave {l2.max():.2f}; eps={eps:.3f} k={k:.2f} max bound ratio {np.max(np.abs(dV)/(eps/k*np.sqrt(8*V))):.3f}; tau flat {t1:.4f}, wave >= {t2:.4f}; diff/s^(2/3)={(t2-t1)/s**(2/3):.4f}")

print("3. Infinite d=2 lattice u=a+b sqrt2, v=a-b sqrt2 (density 1/sqrt2 in dt dx): random boxes, any boost")
r2=np.sqrt(2); worst=0
for V in np.geomspace(.1,3e5,24):
    m=0
    for _ in range(150):
        g=np.exp(rng.uniform(-5,5)); A=np.sqrt(2*V)*g; B=np.sqrt(2*V)/g   # V=AB/2
        u0,v0=rng.uniform(-1e3,1e3,2)
        b=np.arange(np.floor((u0-v0-B)/(2*r2))-1,np.ceil((u0+A-v0)/(2*r2))+2)
        lo=np.maximum(u0-b*r2,v0+b*r2); hi=np.minimum(u0+A-b*r2,v0+B+b*r2)
        N=np.maximum(0,np.floor(hi)-np.ceil(lo)+1).sum(); m=max(m,lam_needed(N,V/r2))
    worst=max(worst,m)
print(f"   largest Lambda needed over volumes 0.1..3e5: {worst:.2f}")

print("4. Hidden circle: d=2 diamond against (diamond x circle of circumference L), rho3=rho/L")
rho=2000;n=rng.poisson(rho/2);u,v,L2,N=counts(rng.random(n),rng.random(n))
i,j=np.nonzero(np.triu(L2,1)); V=(u[j]-u[i])*(v[j]-v[i])/2; ts=np.sqrt(2*V)
for Lc in (1e-1,1e-2,1e-3,1e-4):
    th=rng.random(n)*Lc; dth=np.abs(th[i]-th[j]); dth=np.minimum(dth,Lc-dth)
    # volume lost next to the two light cones, for the largest interval
    M=1000000; a,b,ph=rng.random((3,M)); e=np.minimum(ph,1-ph)*Lc
    lost=1-np.mean((a*b>=e*e)&((1-a)*(1-b)>=e*e))
    print(f"   L={Lc:g}: relations changed {np.sum(ts<dth)} of {len(i)}; rho*(volume lost, whole diamond)={rho*lost/2:.3f}")

print("5. Flat thin cylinders R x (circle), d=2, unit volume, same 1000-chain")
def volcyl(T,W): return W*T-W*W/2     # J(p,q), same circle point, T>=W
for T in (10**3,10**4,10**5):
    W=1/T; n=1000; h=np.arange(1,n)*T/n
    print(f"   duration {T}: chain ordered: {T/n>=W/2}; Lambda needed {lam_needed(np.arange(1,n)+1,n*volcyl(h,W)).max():.2f}")
