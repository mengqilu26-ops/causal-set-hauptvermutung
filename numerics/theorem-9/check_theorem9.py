"""End-to-end test of Theorem 9: two different spacetimes, one causal set.
X1 = flat diamond of unit duration, X2 = same set with g2 = w^(2/d) eta, w = 1 + a*phi.
The causal orders agree, so one finite set C sits in both. Phi is the map of the proof,
F2^-1 o F1, F_i(y) = volumes of J(f_i p_j, y) for d landmark elements p_j. Volumes are exact.
f2 = f1 for d = 3, 4. For d = 2 f2 is a different embedding of the same order (null coordinates resampled, ranks kept).
Lambda is the smallest value for which both embeddings pass (faith) on the tested intervals, so
the true Lambda is at least this and the test is stricter than the theorem.
Output: A = sup |Phi* g2 - g1| on a ball, ratios A/eps and |Phi f1c - f2c|/eps, eps = (Lambda/rho)^(1/2)."""
import numpy as np, math, sys
from math import gamma, pi

def cd(d): n=d-1; return 2*pi**(n/2)/gamma(n/2+1)*0.5**d/d
def ip(x,y): return -x[...,0]*y[...,0]+(x[...,1:]*y[...,1:]).sum(-1)

class Quad:                       # phi = quadratic polynomial, integral over a diamond in closed form
    def __init__(s,d,rng):
        M=rng.normal(size=(d,d)); s.M=(M+M.T)/d; s.b=rng.normal(size=d)/d; s.d=d
    def phi(s,x): return np.einsum('...i,ij,...j',x,s.M,x)+x@s.b
    def mean(s,p,q):
        d=s.d; n=d-1; m=(p+q)/2; w=q-p; t2=-ip(w,w)
        T2=t2/4; Et=T2*2/((n+2)*(n+3)); al=T2*(n+1)/((n+3)*(n+2)); be=(Et+al)/np.maximum(t2,1e-300)
        eta=np.diag([-1.]+[1.]*n)
        return s.phi(m)+al*np.trace(s.M@eta)+be*np.einsum('...i,ij,...j',w,s.M,w)
class Wave:                       # phi = cos(k x), d = 2, exact
    def __init__(s,k): s.k=k; s.d=2
    def phi(s,x): return np.cos(s.k*x[...,1])
    def mean(s,p,q):
        m=(p+q)/2; w=q-p; du=w[...,0]-w[...,1]; dv=w[...,0]+w[...,1]
        return np.cos(s.k*m[...,1])*np.sinc(s.k*du/4/pi)*np.sinc(s.k*dv/4/pi)

def vol(p,q,a,f):
    w=q-p; t2=np.maximum(-ip(w,w),0); d=w.shape[-1]
    return cd(d)*t2**(d/2)*(1+a*(f.mean(p,q) if a else 0))
def grad(p,q,a,f,h=1e-5):
    d=q.shape[-1]
    return np.stack([(vol(p,q+h*e,a,f)-vol(p,q-h*e,a,f))/(2*h) for e in np.eye(d)],-1)

def indiamond(x): return np.abs(x[...,0])+np.linalg.norm(x[...,1:],axis=-1)<=0.5
def sprinkle(d,N,rng,wt=None):
    out=[];n=0
    while n<N:
        x=rng.uniform(-.5,.5,size=(4*N,d)); x=x[indiamond(x)]
        out.append(x); n+=len(x)
    return np.concatenate(out)[:N]

def counts(X,pairs):
    out=[]
    for p,q in pairs:
        w1=X-p; w2=q-X
        out.append(((w1[:,0]>=0)&(ip(w1,w1)<=1e-15)&(w2[:,0]>=0)&(ip(w2,w2)<=1e-15)).sum())
    return np.array(out)
def lam(n,pairs,rho,a,f):
    P=np.array([p for p,q in pairs]); Q=np.array([q for p,q in pairs])
    mu=rho*vol(P,Q,a,f); D=np.abs(n-mu)
    return max(1.0,(((-np.sqrt(mu)+np.sqrt(mu+4*D))/2)**2).max())
def simplex(n):                                                   # n+1 unit vectors in R^n, regular simplex
    E=np.eye(n+1)-1/(n+1); U=np.linalg.svd(E)[2][:n]
    V=E@U.T; return V/np.linalg.norm(V,axis=1,keepdims=True)
def testpairs(X,rng,n):
    d=X.shape[1]; P=[]
    while len(P)<n:
        m=len(P)%3
        if m==0: a,b=X[rng.integers(len(X),size=2)]              # elements
        elif m==1: a,b=sprinkle(d,2,rng)                         # arbitrary points
        else:                                                    # large diamonds
            a,b=sprinkle(d,2,rng)*0.3; a[0]-=.33; b[0]+=.33
            if not(indiamond(a) and indiamond(b)): continue
        if a[0]>b[0]: a,b=b,a
        if ip(b-a,b-a)<0: P.append((a,b))
    return P

def run(d,N,bs,f,rng,npairs=1500,ball=0.04,R=.3):
    """One shared causal set, all amplitudes a = b/sqrt(N). Same C and same f1, f2 for each a."""
    X1=sprinkle(d,N,rng); rho=N/cd(d); X2=X1
    if d==2:                                                      # resample null coordinates, keep ranks
        u=X1[:,0]-X1[:,1]; v=X1[:,0]+X1[:,1]
        new=lambda z:np.sort(rng.uniform(-.5,.5,N))[np.argsort(np.argsort(z))]
        u2,v2=new(u),new(v); X2=np.stack([(u2+v2)/2,(v2-u2)/2],1)
        i,j=rng.integers(N,size=(2,20000))
        o=lambda X:((X[j]-X[i])[:,0]>=0)&(ip(X[j]-X[i],X[j]-X[i])<=0)
        assert (o(X1)==o(X2)).all()
    T1,T2=testpairs(X1,rng,npairs),testpairs(X2,rng,npairs); n1,n2=counts(X1,T1),counts(X2,T2)
    x0=np.zeros(d); x0[0]=.12
    # landmarks: d points on the slice t = x0-R, spread as a regular simplex. DF degenerates only on that slice.
    S=simplex(d-1); idx=[np.argmin(((X1-(x0-R*np.concatenate([[1],.4*v])))**2).sum(1)) for v in S]
    P1,P2=X1[idx],X2[idx]
    near=np.where(((X1-x0)**2).sum(1)<ball**2)[0][:400]
    g=rng.normal(size=(400,d)); g*=(ball*rng.uniform(size=(400,1))**(1/d))/np.linalg.norm(g,axis=1,keepdims=True)
    Y=np.concatenate([x0+g,X1[near]])
    F=lambda P,y,a:np.stack([vol(p,y,a,f) for p in P],-1)
    DF=lambda P,y,a:np.stack([grad(p,y,a,f) for p in P],-2)
    tgt=F(P1,Y,0); eta=np.diag([-1.]+[1.]*(d-1)); out=[]
    for b in bs:
        a=b/math.sqrt(N)
        if a>.6: out.append(None); continue
        L=max(lam(n1,T1,rho,0,f),lam(n2,T2,rho,a,f)); Z=Y.copy()
        ok=(vol(P1[:,None],Y[None],0,f)>0).all()                 # a landmark can miss its place when N is small
        try:
            for _ in range(30): Z=Z-np.linalg.solve(DF(P2,Z,a),(F(P2,Z,a)-tgt)[...,None])[...,0]
            ok=ok and np.abs(F(P2,Z,a)-tgt).max()<1e-10
        except np.linalg.LinAlgError: ok=False
        if not ok: out.append('undefined'); continue
        J=np.linalg.solve(DF(P2,Z,a),DF(P1,Y,0))
        h=((1+a*f.phi(Z))**(2/d))[:,None,None]*np.einsum('nji,jk,nkl->nil',J,eta,J)-eta
        eps=math.sqrt(L/rho); A=np.abs(h).max(); dZ=np.linalg.norm(Z[400:]-X2[near],axis=1)
        out.append((L,eps,A,A/eps,(dZ.max() if len(near) else 0)/eps))
    return out

def table(d,Ns,seeds=4,bs=(0,3,10,30,100,300)):
    txt=[]
    for N in Ns:
        R=[run(d,N,bs,Quad(d,np.random.default_rng(100*d+s)),np.random.default_rng(7*N+s)) for s in range(seeds)]
        for i,b in enumerate(bs):
            r=[x[i] for x in R if x[i]]; bad=r.count('undefined'); r=[x for x in r if x!='undefined']
            if not r:
                if bad: txt.append(f'{d:2d} {N:6d} {b:6d} {b/math.sqrt(N):8.4f}  Phi undefined in all runs')
                continue
            m=max(r,key=lambda x:x[3])
            txt.append(f"{d:2d} {N:6d} {b:6d} {b/math.sqrt(N):8.4f} {m[0]:8.2f} {m[1]:8.4f} {m[2]:8.4f} {m[3]:7.3f} {np.mean([x[3] for x in r]):7.3f} {max(x[4] for x in r):8.3f}"+(f'  (Phi undefined in {bad} runs)' if bad else ''))
    return "\n".join(txt)

if __name__=="__main__":
    print("TEST 1. fixed smooth phi. Theorem 9: A/eps bounded (up to eps^-2delta) in N and a.  a = b/sqrt(N)")
    print("max and mean over 4 causal sets with 4 different phi; the first columns belong to the max")
    print(" d      N      b        a   Lambda      eps        A   A/eps    mean  pos/eps")
    from multiprocessing import Pool
    jobs=[(2,(1000,4000,16000,64000)),(3,(1000,4000,16000,64000)),(4,(2000,8000)),(4,(32000,)),(4,(100000,))]
    with Pool(4) as pool: print("\n".join(pool.starmap(table,jobs,chunksize=1)))
    print("\nTEST 2. d=2, phi=cos(kx), a=0.3, exact Lambda/rho of the pair as rho->inf (Lemma 20 mechanism).")
    print("A/eps must GROW like k^(d/2)=k: constants depend on derivatives, and delta=0 fails")
    rng=np.random.default_rng(5); a=.3
    u=rng.uniform(-.5,.5,size=(400000,2))
    s=rng.uniform(-.5,.5,size=(400000,2)); lo=np.minimum(u,s); hi=np.maximum(u,s)
    c=lambda z:np.stack([(z[:,0]+z[:,1])/2,(z[:,1]-z[:,0])/2],1)
    for k in (10,20,40,80,160):
        f=Wave(k); p,q=c(lo),c(hi); V=vol(p,q,0,f); V2=vol(p,q,a,f)
        e=(np.abs(V2-V)/(np.sqrt(V)+np.sqrt(V2))).max()        # smallest eps at which counts can fit both
        A=a                                                     # sup|g2-g1| for Phi=id, d=2: w^(2/d)-1
        print(f" k={k:4d} eps>={e:.5f}  A={A}  A/eps={A/e:8.1f}  A/(eps k)={A/e/k:.3f}")
