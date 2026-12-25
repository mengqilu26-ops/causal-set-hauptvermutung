"""Lattice counts in causal diamonds, d = 3 and 4 (needs numpy and gcc; under a minute on 4 cores).
Anisotropic: x^2+y^2-3t^2, x^2+y^2+z^2-7t^2.  Control with null vectors: x^2+y^2-t^2, x^2+y^2+z^2-t^2."""
import ctypes,multiprocessing,subprocess,os,tempfile
import numpy as np
here=os.path.dirname(os.path.abspath(__file__)); so=os.path.join(tempfile.mkdtemp(),"c.so")
subprocess.check_call(["gcc","-O3","-shared","-fPIC","-o",so,os.path.join(here,"count.c"),"-lm"])
lib=ctypes.CDLL(so); lib.count.restype=ctypes.c_long
D=ctypes.c_double
def count(n,s,p,q): return lib.count(n,D(s),(D*4)(*p),(D*4)(*q))
rng=np.random.default_rng(7); cd={3:np.pi/12,4:np.pi/24}
def lam(N,mu):
    d=abs(N-mu); return ((-np.sqrt(mu)+np.sqrt(mu+4*d))/2)**2
def diamond(d,s,T,eta,special=None):
    n=d-1; e=rng.normal(size=n); e/=np.linalg.norm(e)
    if special is not None: e=np.array(special,float); e/=np.linalg.norm(e)
    v=np.concatenate([[np.cosh(eta)],np.sinh(eta)*e])*T
    p=np.concatenate([[rng.uniform(0,s)],rng.uniform(0,1,n)])
    return p,p+v
def run(d,Dq,T,eta,reps,special=None):
    s=np.sqrt(Dq); V=cd[d]*T**d; r=[];L=0
    for _ in range(reps):
        p,q=diamond(d,s,T,eta,special); N=count(d-1,s,p,q); mu=V/s
        r.append((N-mu)/np.sqrt(mu)); L=max(L,lam(N,mu))
    return np.sqrt(np.mean(np.square(r))),np.max(np.abs(r)),L
def job(a):
    d,Dq,Ts,etas=a; out=[f"d={d}, form |x|^2-{Dq}t^2: rms / max of (N-rho V)/sqrt(rho V), Lambda needed; columns: rapidity {etas}"]; worst=0
    for T in Ts:
        row=[]
        for eta in etas:
            work=T**(d-1)*np.exp(eta*(1 if d==4 else .5))      # skip the few most expensive cells
            if work>(4e5 if d==4 else 3e5): row.append("       -        "); continue
            a_,b,L=run(d,Dq,T,eta,40); worst=max(worst,L); row.append(f"{a_:5.2f}/{b:5.2f},{L:5.1f}")
        out.append(f"  T={T:4d} "+" | ".join(row))
    out.append(f"  largest Lambda {worst:.1f}")
    out.append("  T=8, boosts along x only: rapidity, rms, max, Lambda")
    for eta in(0,2,4,6): out.append("   %d  %.2f %.2f %.1f"%((eta,)+run(d,Dq,8,eta,40,[1]+[0]*(d-2))))
    return "\n".join(out)
if __name__=="__main__":
    J=[(3,3,(2,8,32,128),(0,1,2,4,6)),(3,1,(2,8,32,128),(0,1,2,4,6)),(4,7,(2,4,8,16,32,64),(0,1,2,3,4)),(4,1,(2,4,8,16,32,64),(0,1,2,3,4))]
    with multiprocessing.Pool(4) as P:
        for r in P.imap(job,J): print(r,flush=True)
