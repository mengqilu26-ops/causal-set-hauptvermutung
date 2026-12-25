"""Independent checks for the review of frames-counterexample / frames-proof. Needs numpy, scipy, sympy.
A  curvature: null Ricci of phi^-2 eta, and scalar curvature of the wave metric (sympy)
B  Lemma K1 / P-geom: optimiser (not random search) for sup |int_J cos| gamma^{d/4}/V^{1/2} over tested diamonds
C  real point sets in d=2,3,4: density rho(1+a cos kx), counted in boosted cells against flat volume,
   in unboosted cells against flat volume, with diamonds chosen to be the worst for the wave
D  class-B chart bound |g-eta|<=1/10 at a_0=1/20"""
import numpy as np, sympy as sp
from scipy.special import jv,gamma as G_
from scipy.optimize import differential_evolution
from numpy.polynomial.legendre import leggauss
rng=np.random.default_rng(11)

print("A. curvature")
def ricci(g,x):
    n=len(x); gi=g.inv()
    Ga=[[[sum(gi[a,e]*(sp.diff(g[e,b],x[c])+sp.diff(g[e,c],x[b])-sp.diff(g[b,c],x[e])) for e in range(n))/2 for c in range(n)] for b in range(n)] for a in range(n)]
    return sp.Matrix(n,n,lambda b,c:sum(sp.diff(Ga[a][b][c],x[a])-sp.diff(Ga[a][b][a],x[c])+sum(Ga[a][a][e]*Ga[e][b][c]-Ga[a][c][e]*Ga[e][b][a] for e in range(n)) for a in range(n)))
for d in (3,4):
    x=sp.symbols('x0:%d'%d); ph=sp.Function('p')(*x); eta=sp.diag(-1,*[1]*(d-1))
    R=ricci(eta/ph**2,x); th=sp.symbols('th'); k=sp.Matrix([1,sp.cos(th),sp.sin(th)]+[0]*(d-3))
    H=sp.hessian(ph,x); print(" d=%d Ric(k,k)-(d-2)phi''/phi ="%d,sp.simplify((k.T*R*k)[0]-(d-2)*(k.T*H*k)[0]/ph))
for d in (2,3,4):
    x=sp.symbols('x0:%d'%d); a=sp.symbols('a'); g=sp.diag(-1,*[1]*(d-1))*(1+a*sp.cos(x[1]))**sp.Rational(2,d)
    S=(g.inv()*ricci(g,x)).trace(); f=sp.lambdify(x[1],S.subs(a,sp.Rational(1,20))); X=np.linspace(0,6.283,2001)
    print(" d=%d a=1/20 k=1: scalar curvature ranges over [%.4f, %.4f]"%(d,f(X).min(),f(X).max()))

xg,wg=leggauss(1500)
def wave(d,om,kap,tau):   # int over centred rest-frame diamond of cos(om t+kap x)
    t=(xg+1)/2*tau/2; r=np.maximum(tau/2-t,1e-300); nu=(d-1)/2
    return tau/2*np.sum(wg*np.cos(om*t)*(2*np.pi*r/kap)**nu*jv(nu,r*kap))
vol=lambda d,tau: 2*np.pi**((d-1)/2)/G_((d+1)/2)*(tau/2)**d/d
print("B. sup of |int_J cos(kx)| g^(d/4)/V^(1/2), J of T2-height <=1, k=2 pi")
def diamond(d,g,z):       # rapidity of w relative to T2 frame, transverse momentum, height
    rap,wt,h=z; m=np.sqrt(1+wt*wt); eta=rap*(np.arccosh(g)+3)
    H0=m*np.cosh(eta); w1=m*np.sinh(np.arccosh(g)-eta)       # T2 energy, lab w^1
    return h/H0,w1
for d in (2,3,4):
    o=[]
    for g in (10,1e2,1e3,1e4,1e6):
        def F(z):
            tau,w1=diamond(d,g,z); k=2*np.pi; kap=k*np.sqrt(1+w1*w1)
            if kap*tau>1500: return 0.
            return -abs(wave(d,k*w1,kap,tau))*g**(d/4)/np.sqrt(vol(d,tau))
        o.append(-differential_evolution(F,[(-1,1),(0,0 if d==2 else 4),(.001,1)],seed=1,maxiter=60,popsize=12,tol=1e-6).fun)
    print(" d=%d"%d," ".join("%.3f"%v for v in o))

print("C. sampled points, least Lambda over tested diamonds; a=0.5, k=2 pi")
def lam(N,mu): return ((np.sqrt(mu+4*abs(N-mu))-np.sqrt(mu))/2)**2
def cell(d,g,rho,a,nd=3000):
    """points of density rho(1+a cos k x) seen in the frame T2 (coords y), unit cell; diamonds inside it"""
    k=2*np.pi; ph=rng.random()*2*np.pi; n=rng.poisson(rho*(1+a)*2**d); P=rng.random((n,d))*2-1
    ch=g; u=P[:,1]-P[:,0]; v=P[:,1]+P[:,0]; e=g+np.sqrt(g*g-1)
    x=(u*e+v/e)/2                                    # lab x^1 after boost with factor g
    P=P[rng.random(n)*(1+a)<1+a*np.cos(k*x+ph)]; best=0;bm=0
    for i in range(nd):
        eta=(rng.random()*2-1)*min(4,np.log(2*g)/2+1.5); m=1; L=.5*rng.random()**.5
        w=np.zeros(d); w[0]=np.cosh(eta); w[1]=np.sinh(eta)
        if d>2 and i%2:
            t=rng.normal(size=d-2)*.5; w[2:]=t; s=np.sqrt(1+t@t); w[0]*=s; w[1]*=s
        D=w*L/w[0]; c=(rng.random(d)-.5)*.6; p=c-D; q=c+D
        A=P-p; B=q-P
        N=np.sum((A[:,0]>0)&(B[:,0]>0)&(A[:,0]**2>=(A[:,1:]**2).sum(1))&(B[:,0]**2>=(B[:,1:]**2).sum(1)))
        mu=rho*vol(d,2*np.sqrt(D[0]**2-D[1:]@D[1:])); best=max(best,lam(N,mu))
    return best
for d,rhos in ((2,(2000,8000,32000)),(3,(2000,8000,32000)),(4,(2000,8000,32000))):
    for rho in rhos:
        T=(rho/np.log(rho))**(2/d); r=[np.mean([cell(d,g,rho,a,1000) for _ in range(2)]) for g,a in ((1,0),(1,.5),(4*T,.5),(rho,.5))]
        print(" d=%d rho=%5d log rho=%.1f | no wave %.1f | wave, unboosted cell %.1f | boost %.0f: %.1f | boost rho: %.1f"%(d,rho,np.log(rho),r[0],r[1],4*T,r[2],r[3]),flush=True)

print("D. chart bound: max |(f(y)/f(x))^(2/d)-1|, a=1/20 (needs <=0.1)")
for d in (2,3,4): print(" d=%d: %.4f ;  a=1/22: %.4f"%(d,(1.05/.95)**(2/d)-1,((1+1/22)/(1-1/22))**(2/d)-1))
