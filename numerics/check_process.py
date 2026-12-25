"""Variance of N in the Poincare-invariant random lattice (Theorem 3), divided by the Poisson variance rho V.
The frame is drawn from the invariant measure on a ball of rapidity 3 (d=4) or 4 (d=3), which approximates the invariant measure on G/Gamma."""
import multiprocessing
import numpy as np
import check_lattice as c
def job(a):
    d,Dq,T,n,eta0,seed=a; rng=np.random.default_rng(seed); s=np.sqrt(Dq); mu=c.cd[d]*T**d/s
    g=np.linspace(0,eta0,4001); w=np.cumsum(np.sinh(g)**(d-2)); w/=w[-1]; z=[]
    for _ in range(n):
        eta=np.interp(rng.random(),w,g); e=rng.normal(size=d-1); e/=np.linalg.norm(e)
        p=np.concatenate([[rng.uniform(0,s)],rng.uniform(0,1,d-1)])
        q=p+T*np.concatenate([[np.cosh(eta)],np.sinh(eta)*e])
        z.append((c.count(d-1,s,p,q)-mu)/np.sqrt(mu))
    z=np.array(z); return d,Dq,T,mu,z.mean(),(z**2).mean(),(z**2).std()/np.sqrt(n),np.abs(z).max()
if __name__=="__main__":
    J=[(4,7,T,n,3.,i) for i,(T,n) in enumerate(((3,6000),(4,6000),(6,6000),(8,6000),(12,6000),(16,4000),(24,1500)))]
    J+=[(3,3,T,6000,4.,50+i) for i,T in enumerate((3,6,12,24,48))]
    print(" d  D   T     rho V     mean    var/(rho V)  +-      max|z|")
    with multiprocessing.Pool(4) as P:
        for r in P.imap(job,J,chunksize=1): print("%2d %2d %3d %9.1f %8.3f %9.4f %8.4f %7.2f"%r,flush=True)
