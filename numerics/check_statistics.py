"""Numerical checks for statistics.tex.  Needs numpy only.  Run: python3 check.py {stress|noise|chi2|wave}"""
import sys, numpy as np
rng=np.random.default_rng(1)
# smooth bump b on [1,2], integral 1
tg=np.linspace(1,2,4001)[1:-1]; b0=np.exp(-1/((tg-1)*(2-tg))); Z=b0.sum()*(tg[1]-tg[0])
def b(t):
    r=np.zeros_like(t); m=(t>1.0001)&(t<1.9999); u=t[m]; r[m]=np.exp(-1/((u-1)*(2-u)))/Z; return r
def db(t):
    r=np.zeros_like(t); m=(t>1.0001)&(t<1.9999); u=t[m]
    r[m]=np.exp(-1/((u-1)*(2-u)))/Z*(3-2*u)/((u-1)*(2-u))**2; return r
def sphere(n):              # directions on S^{n-1}, n=2 (d=3) or n=3 (d=4), with weights
    if n==2:
        th=2*np.pi*np.arange(96)/96; return np.c_[np.cos(th),np.sin(th)],np.full(96,2*np.pi/96)
    x,w=np.polynomial.legendre.leggauss(28); ph=2*np.pi*np.arange(56)/56
    X,P=np.meshgrid(x,ph,indexing='ij'); s=np.sqrt(1-X**2)
    return np.c_[(s*np.cos(P)).ravel(),(s*np.sin(P)).ravel(),X.ravel()],np.repeat(w,56)*2*np.pi/56
def basis_sym(d):
    out=[]
    for i in range(d):
        for j in range(i,d):
            e=np.zeros((d,d)); e[i,j]=e[j,i]=1; out.append(e)
    return out
def psi_coeff(T,n,wt,eta):  # psi(n)=S(n,n), S trace-free, with int psi n n = T
    d=len(eta); B=basis_sym(d); nn=np.einsum('ka,kb->kab',n,n)
    A=np.array([[np.sum(wt*np.einsum('kab,ab->k',nn,e)*nn[:,i,j]) for e in B]+[0] for i in range(d) for j in range(i,d)]
               +[[np.sum(e*eta) for e in B]+[0]])
    rhs=np.array([T[i,j] for i in range(d) for j in range(i,d)]+[0],complex)
    c,*_=np.linalg.lstsq(A,rhs,rcond=None); S=sum(c[k]*B[k] for k in range(len(B)))
    return np.einsum('kab,ab->k',nn,S)
def stress():
    """omega t^{d-2} = -d/dt[b(t) psi(x+tn)] : check pairing = T.h and zero force iff div T=0 (plane waves)"""
    for d in (3,4):
        eta=np.diag([-1.]+[1.]*(d-1)); v,wt=sphere(d-1); n=np.c_[np.ones(len(v)),v]
        t=np.linspace(1,2,1601); dt=t[1]-t[0]
        for trial in range(3):
            K=rng.normal(size=d)*2                     # covector, field e^{iK.x}
            G=rng.normal(size=(d,d)); G=G+G.T
            # impose K_a T^{ab}=0, trace 0 by projection in the space of symmetric matrices
            B=basis_sym(d); con=np.array([[*(K@e),np.sum(e*eta)] for e in B]).T
            _,s,Vt=np.linalg.svd(con); N=Vt[len(s):]; T=sum(c*sum(N[r,k]*B[k] for k in range(len(B))) for r,c in enumerate(rng.normal(size=len(N))))
            Tbad=G-eta*np.trace(eta@G)/d
            res=[]
            for TT in (T,Tbad):
                ps=psi_coeff(TT,n,wt,eta); kn=n@K
                E=np.exp(1j*np.outer(t,kn))
                om=-(db(t)[:,None]+1j*kn*b(t)[:,None])*E*ps       # omega*t^{d-2} at x=0
                # pairing with h=H e^{-iK.x}: t^{-1}*t^{-(d-2)}... measure t^{d-3}dt, factor t int_0^t
                H=G; hn=np.einsum('ka,kb,ab->k',n,n,H)
                I=np.where(abs(kn)>1e-9,(1-np.exp(-1j*np.outer(t,kn)))/(1j*kn),t[:,None])
                pair=np.sum(om*hn*I*wt)*dt
                # force at z=0: int[omega(z-w,w)-omega(z,w)] w  t^{d-3}dt dn ; omega t^{d-2} n
                f=np.einsum('tk,ka->a',(om*np.exp(-1j*np.outer(t,kn))-om)*wt,n)*dt
                res+= [abs(pair-np.sum(TT*H)), np.abs(f).max(), np.abs(TT).max()]
            print(f"d={d} TT tensor: pairing err {res[0]:.1e}, force {res[1]:.1e} | not div-free: pairing err {res[3]:.1e}, force {res[4]:.2f}")
def noise():
    """fluctuation of the force v_c in a shell of thickness delta=rho^(-2/3): predicted ~ (rho delta)^(1/2)=rho^(1/6)"""
    # only the shell matters, so points are sampled in 1<r<2, | |t|-r | < 2 delta  (exact for a Poisson process)
    for rho in (1e4,1e5,1e6,1e7,1e8,1e9):
        de=rho**(-2/3); out=[]
        for _ in range(1500):
            m=rng.poisson(rho*np.pi*3*8*de); r=np.sqrt(1+3*rng.random(m)); th=2*np.pi*rng.random(m)
            sg=np.sign(rng.random(m)-.5); t=sg*(r+de*(4*rng.random(m)-2)); q=.5*(r*r-t*t); k=abs(q)<de
            w=(-np.sign(q)*sg)[k]; out.append([np.sum(w*t[k]),np.sum(w*(r*np.cos(th))[k]),np.sum(w*(r*np.sin(th))[k])])
        a=np.sqrt(np.mean(np.array(out)**2)); print(f"rho={rho:.0e} rms force {a:.2f}  /rho^(1/6) = {a/rho**(1/6):.2f}")
def chi2():
    """d=4 flat diamond, wave of wavenumber k in unknown direction, a^2 rho*|psi|^2 = L: chi^2 of mixture vs flat"""
    v=np.linspace(-1,1,40001); tq,wq=np.polynomial.legendre.leggauss(80)
    def Ih(q):   # int_J cos(q e.x), J unit diamond in R^4
        s=0
        for t,w in zip(tq,wq):
            R=.5*(1-abs(t)); z=np.maximum(q*R,1e-6)
            s=s+w*.5*4*np.pi*R**3*np.where(z<1e-2,1/3,(np.sin(z)-z*np.cos(z))/z**3)
        return s
    V=Ih(np.array([0.]))[0]
    for c in (.25,.5):
        for k in (1e2,1e3,1e4,1e5):
            u=np.concatenate([1-np.geomspace(1e-14,1,20000)[::-1]]); 
            cor=(Ih(k*np.sqrt(2-2*u))+Ih(k*np.sqrt(2+2*u)))/(V+Ih(np.array([2*k]))[0])
            L=c*np.log(k); f=np.exp(L*cor)-1; val=np.sum((f[1:]+f[:-1])/2*np.abs(np.diff(u)))
            print(f"L={c} log k, k={k:.0e}: L={L:.2f} chi2={val:.2e}, TV<= {.5*np.sqrt(val):.1e}")
def wave():
    """(V - c_d tau^d)/a for the vertical pair at x1=0 in (1+a cos k x1)^(2/d) eta; must stay away from 0"""
    a=1e-3
    for d,cd in ((2,.5),(3,np.pi/12),(4,np.pi/24)):
        for k in (10,40,160):
            x=np.linspace(-.5,.5,200001); R=.5-abs(x); 
            # volume of slice x1=const of unit diamond: 2-dim: 2R ; general: int over |y|^2.. of 2(.5-sqrt(x^2+y^2))
            if d==2: A=2*R
            else:
                y,wy=np.polynomial.legendre.leggauss(60); A=0*x; Y=np.sqrt(np.maximum(.25-x*x,0))
                for yy,ww in zip(y,wy):
                    r=(yy+1)/2*Y; A=A+ww/2*Y*2*(.5-np.sqrt(x*x+r*r))*(2 if d==3 else 2*np.pi*r)
            V=np.sum(A*(1+a*np.cos(k*x)))*(x[1]-x[0]); tau=(1+a)**(1/d)
            print(f"d={d} k={k}: (c_d tau^d - V)/(a c_d) = {(cd*tau**d-V)/a/cd:.3f}")
globals()[sys.argv[1]]()
