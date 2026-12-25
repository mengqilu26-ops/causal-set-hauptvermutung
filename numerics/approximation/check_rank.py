"""Rank test read off a causal set (order + interval counts only).  About 20 s.
Pick p<q, A = elements below p, B = elements above q.  If the region is flat of dimension d, then
S(a,b)=N(a,b)^(2/d) = alpha_a + beta_b + 2 rho^(2/d)<a,b> + noise, so the doubly centred matrix has rank d.
r_k = fraction of its Frobenius norm outside the best rank-k approximation.  'exact' = exact volumes."""
import numpy as np
from multiprocessing import Pool
def diamond(D):
    def gen(n,rng):
        out=[];k=0
        while k<n:
            q=rng.uniform(-.5,.5,(4*n,D)); q[:,0]+=.5; r=np.linalg.norm(q[:,1:],axis=1)
            q=q[r<=np.minimum(q[:,0],1-q[:,0])]; out.append(q);k+=len(q)
        return np.concatenate(out)[:n]
    return gen
cube=lambda D:(lambda n,rng:rng.random((n,D)))
def cone(P,Q): D=Q[None]-P[:,None]; return D[...,0]>=np.linalg.norm(D[...,1:],axis=-1)
def prod(P,Q): return (Q[None]>=P[:,None]).all(-1)
def vcone(P,Q): D=Q[None]-P[:,None]; return np.maximum(D[...,0]**2-(D[...,1:]**2).sum(-1),0)**(P.shape[1]/2)
def vprod(P,Q): return np.maximum(Q[None]-P[:,None],0).prod(-1)
SPACES={"Minkowski d=2":(diamond(2),cone,vcone),"Minkowski d=3":(diamond(3),cone,vcone),"Minkowski d=4":(diamond(4),cone,vcone),
        "product order R^3":(cube(3),prod,vprod),"product order R^4":(cube(4),prod,vprod)}
def run(job):
    name,n,exact=job; gen,le,vol=SPACES[name]; rng=np.random.default_rng(7); res={}
    P=gen(n,rng); c=P.mean(0); M=P[:4000]; R=[]
    for rep in range(6):
        # p<q: random related pair with sizeable past, future and interval
        I=rng.integers(len(M),size=400); past=np.array([le(P,M[i:i+1])[:,0].mean() for i in I]); fut=np.array([le(M[i:i+1],P)[0].mean() for i in I])
        bal=le(M[I],M[I])*np.minimum(past[:,None],fut[None])*(past[:,None]<.3)
        for i,x in enumerate(I): bal[i,I==x]=0
        i,j=np.unravel_index(bal.argmax(),bal.shape); p,q=M[I[i]],M[I[j]]
        A=P[le(P,p[None])[:,0]]; B=P[le(q[None],P)[0]]
        A=A[rng.permutation(len(A))[:200]]; B=B[rng.permutation(len(B))[:200]]
        if exact: N=vol(A,B)
        else: N=np.concatenate([le(A[s:s+20],P) for s in range(0,len(A),20)]).astype(np.float32)@le(P,B).astype(np.float32)
        row=[]
        for d in (2,3,4):
            S=N**(2/d); S=S-S.mean(0)-S.mean(1)[:,None]+S.mean(); sv=np.linalg.svd(S,compute_uv=False)**2
            row.append(np.sqrt(sv[d:].sum()/sv.sum()))
        R.append(row)
    return f"{name:20s}{'exact' if exact else n:>7}   "+"   ".join(f"{x:.4f}" for x in np.median(R,0))
if __name__=="__main__":
    jobs=[(k,n,0) for n in (4000,16000,64000) for k in SPACES]+[(k,4000,1) for k in SPACES]
    print("residual outside rank d, using exponent 2/d\nspace                     n   d=2      d=3      d=4")
    with Pool(4) as p:
        for r in p.imap(run,jobs): print(r,flush=True)
    rng=np.random.default_rng(0); n=2000;q=n//4
    A=(rng.random((q,n//2))<.5).astype(np.float32);B=(rng.random((n//2,q))<.5).astype(np.float32)
    print("three-layer (Kleitman-Rothschild) order: longest chain 3, largest interval/n =",((A@B).max()+2)/n)
