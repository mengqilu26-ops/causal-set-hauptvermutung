"""Checks for proper-times.tex (T-numbers).  Needs numpy, sympy.  About a minute."""
import numpy as np, sympy as sp
rng=np.random.default_rng(1)

# ---------- 1. The factor of Theorem T1: Omega given as a function of its own proper length s
def profile(M,d,P=1.0,n=200001):
    s=np.linspace(0,1,n)
    def step(t):
        t=np.clip(t,1e-9,1-1e-9); a=np.exp(-1/t); b=np.exp(-1/(1-t)); return a/(a+b)
    chi=np.where(s<1/3,0,np.where(s<1/2,step((s-1/3)*6),np.where(s<5/6,1,step((1-s)*6))))
    Om=M**(2*chi)
    I=lambda y: np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2)*(s[1]-s[0])])
    x=I(1/Om); mean=I(Om**(d-1))[-1]/x[-1]
    k=mean**(-1/d)                       # Omega=k*M^(2chi): mean of Omega^d over x is 1
    dlog=np.max(np.abs(np.gradient(np.log(Om),s)))
    return s,x,Om*k,k,dlog
print("1. profile: min and max of Omega = local proper-time ratios; max |d log Omega/d(s/P)|")
for d in (2,3,4):
    for M in (2,4,16):
        s,x,Om,k,dl=profile(M,d); print(f"   d={d} M={M:3d}  min {Om.min():.4f}  max {Om.max():.4f}  slope {dl:.1f} (divide by the period P)")

# ---------- 2. Sprinklings, d=2: least Lambda in (F1) over all intervals between elements of a cell
M=2; d=2; s,x,Om,k,_=profile(M,d)
L=6.0                                     # period in x^1
xx=x/x[-1]*L; ff=Om**2
F1=np.concatenate([[0],np.cumsum((ff[1:]+ff[:-1])/2*np.diff(xx))]); F1*=L/F1[-1]
G=np.concatenate([[0],np.cumsum(((F1-xx)[1:]+(F1-xx)[:-1])/2*np.diff(xx))]); mean_h=G[-1]/L
G-=mean_h*xx                              # periodic, G'' = f-1
f=lambda y: np.interp(np.mod(y,L),xx,ff)
g=lambda y: np.interp(np.mod(y,L),xx,G)
def lam(rho,gam,cx):
    """diamond cell of unit height at boost gam; null coords u=t-x,v=t+x; returns least Lambda for f-volume, flat volume"""
    e=gam+np.sqrt(max(gam*gam-1,0)); U,V=1/e,1*e   # u-width, v-width
    n=rng.poisson(rho*ff.max()*U*V/2); u=rng.random(n)*U; v=rng.random(n)*V
    y=cx+(v-V/2-u+U/2)/2; keep=rng.random(n)*ff.max()<f(y); u,v,y=u[keep],v[keep],y[keep]
    o=np.argsort(u); u,v,y=u[o],v[o],y[o]; n=len(u); r=np.argsort(np.argsort(v))
    A=np.zeros((n+1,n+1),np.int32); A[np.arange(n)+1,r+1]=1; A=A.cumsum(0).cumsum(1)
    best=[0,0]
    for i in range(n):
        j=np.arange(i+1,n); j=j[r[j]>r[i]]
        if len(j)==0: continue
        N=A[j+1,r[j]+1]-A[i,r[j]+1]-A[j+1,r[i]]+A[i,r[i]]
        flat=(u[j]-u[i])*(v[j]-v[i])/2
        # int (f-1) over the rectangle = 2*(second difference of G)
        ex=2*(g(cx+(v[j]-V/2-u[i]+U/2)/2)+g(cx+(v[i]-V/2-u[j]+U/2)/2)-g(cx+(v[j]-V/2-u[j]+U/2)/2)-g(cx+(v[i]-V/2-u[i]+U/2)/2))
        for q,vol in enumerate((flat+ex,flat)):
            m=np.sqrt(rho*np.maximum(vol,0)); D=np.abs(N-m*m)     # sqrt(L)*m+L>=D
            r0=(-m+np.sqrt(m*m+4*D))/2; best[q]=max(best[q],(r0**2).max())
    return n,best
cr=xx[np.argmax(ff)]+1e-3; cm=xx[len(xx)*2//3]; tr=0.5*xx[len(xx)//6]
print(f"2. d=2, proper-time ratio {Om.max():.3f} on the crest, {Om.min():.3f} in the trough, period {L}")
for rho in (1000,3000):
    for name,gam,c in (("rest, crest",1,cm),("rest, trough",1,xx[len(xx)//6]),("boost rho",rho,cm),("boost 10 rho",10*rho,1.0)):
        n,b=lam(rho,gam,c); print(f"   rho={rho} {name:13s} n={n:5d}  Lambda: true volume {b[0]:7.1f}   flat volume {b[1]:8.1f}")

# ---------- 3. Proper time over long durations and volume of large diamonds, d=2 (exact order, same points)
print("3. d=2, pair (0,x)->(T,x) starting in the trough: tau_1/tau_2 (lower bound: ride the crest) and V_1/V_2")
x0=xx[len(xx)//6]; dist=min(abs(cm-x0),L-abs(cm-x0))
for T in (5,50,500,5000):
    ex=2*(g(x0+T/2)+g(x0-T/2)-2*g(x0)); V=T*T/2
    print(f"   T={T:5d}  tau ratio >= {max(Om.min(),Om.max()*(T-4*dist)/T):.3f}   volume ratio {1+ex/V:.5f}")

# ---------- 4. Remark: from the flat side volumes agree, proper times do not (d>=3): sqrt(mean f^(2/d))
print("4. flat rest frame, wave with a=0.5: tau_2/tau_1 by maximizing over paths, against sqrt(mean f^(2/d))")
for d in (2,3,4):
    a=.5; th=np.linspace(0,2*np.pi,20001)[:-1]; pred=np.sqrt(np.mean((1+a*np.cos(th))**(2/d)))
    # discretize u in [0,1]; phase W*u; maximize sum sqrt(w_i du dv_i), sum dv_i=1, by projected fixed point
    m=20000; uu=(np.arange(m)+.5)/m; w=(1+a*np.cos(2*np.pi*40*uu))**(2/d)
    dv=np.ones(m)/m
    for _ in range(200):
        gr=np.sqrt(w/m/dv); dv=dv*gr; dv/=dv.sum()
    print(f"   d={d}  maximized {np.sum(np.sqrt(w*dv/m)):.6f}  formula {pred:.6f}  expansion {1-(d-2)*a*a/(4*d*d):.6f}")

# ---------- 5. One-sided law, d=2: mean of f over boosted cells
print("5. sup |mean of f-1| over diamonds of unit height at boost gamma, times gamma (d=2 predicts O(1))")
for gam in (10,100,1000,10000):
    e=2*gam; c=rng.random(20000)*L; z=rng.random((2,20000)); U=z[0]/e; V=z[1]*e
    ex=2*np.abs(g(c+(V-U)/4*0+V/2)+g(c-U/2)-g(c+V/2-U/2)-g(c)); print(f"   gamma={gam:6d}  sup|V_1-V_2|*gamma = {ex.max()*gam:.3f}")

# ---------- 6. Ricci tensor of phi^{-2} g on null vectors, g a plane wave with general profile (d=4)
u,v,X,Y=sp.symbols('u v X Y'); q=(u,v,X,Y); H=sp.Function('H')(u,X,Y); ph=sp.Function('p')(u,v,X,Y)
def ricci(gm):
    gi=gm.inv(); n=4
    Ga=[[[sum(gi[a,e]*(sp.diff(gm[e,b],q[c])+sp.diff(gm[e,c],q[b])-sp.diff(gm[b,c],q[e])) for e in range(n))/2 for c in range(n)] for b in range(n)] for a in range(n)]
    R=sp.zeros(n)
    for b in range(n):
        for c in range(n):
            R[b,c]=sum(sp.diff(Ga[a][b][c],q[a])-sp.diff(Ga[a][b][a],q[c])+sum(Ga[a][a][e]*Ga[e][b][c]-Ga[a][c][e]*Ga[e][b][a] for e in range(n)) for a in range(n))
    return R,Ga
g0=sp.Matrix([[H,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]])
R0,Ga=ricci(g0); R1,_=ricci(g0/ph**2)
xi,et=sp.symbols('xi eta'); K=sp.Matrix([1,-(H+xi**2+et**2)/2,xi,et])
hess=sp.Matrix(4,4,lambda b,c: sp.diff(ph,q[b],q[c])-sum(Ga[a][b][c]*sp.diff(ph,q[a]) for a in range(4)))
print("6. Ric[g/p^2](k,k)-Ric[g](k,k)-(d-2)Hess p(k,k)/p =",sp.simplify((K.T*(R1-R0-2*hess/ph)*K)[0]))

# ---------- 7. Theorem Q1, d=4: proper times against the flat partner of equal volume element
print("7. Q1, d=4: tau_1/tau_2 on random timelike pairs of the unit cube of M_1; predicted I_0(1)^(1/4) = %.5f"%np.i0(1)**.25)
for Gam in (10,100,1000,10000):
    m=2000; U=np.sort(rng.random((2,m)),0)*Gam; U1=np.maximum(U[1],U[0]+.2*Gam); w=np.linspace(0,1,4001)
    Uw=U[0][:,None]+(U1-U[0])[:,None]*w; tr=lambda y:(y[:,1:]+y[:,:-1]).sum(1)/2*(w[1]-w[0])
    m1=tr(np.exp(-np.sin(Uw)));m2=tr(np.exp(np.sin(Uw)))         # means of G^{-1}=diag(e^{-2b},e^{2b})
    X=rng.random((2,m))*.4; dV=rng.random(m)/Gam; dU=U1-U[0]
    t2=dU*dV-(X[0]**2/m1+X[1]**2/m2); vp=np.i0(1)**.25; t1=vp**2*(dU*dV-(X**2).sum(0)/np.i0(1))
    ok=(t2>.05)&(t1>.05); q=np.sqrt(t1[ok]/t2[ok]); print(f"   Gamma={Gam:6d} pairs {ok.sum():4d}  mean {q.mean():.5f}  spread {q.std():.5f}")
