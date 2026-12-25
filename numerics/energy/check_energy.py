"""Checks for the energy note. (1),(2) symbolic; (3),(4) numerical."""
import numpy as np, sympy as sp
def ricci(g,X):
    n=len(X); gi=sp.simplify(g.inv())
    G=[[[sum(gi[a,e]*(sp.diff(g[e,b],X[c])+sp.diff(g[e,c],X[b])-sp.diff(g[b,c],X[e])) for e in range(n))/2 for c in range(n)] for b in range(n)] for a in range(n)]
    R=sp.zeros(n)
    for b in range(n):
        for c in range(b,n):
            R[b,c]=R[c,b]=sum(sp.diff(G[a][b][c],X[a])-sp.diff(G[a][b][a],X[c])+sum(G[a][a][e]*G[e][b][c]-G[a][c][e]*G[e][b][a] for e in range(n)) for a in range(n))
    return R
def metric(form,D): # quadratic form in differentials D -> matrix
    return sp.hessian(sp.expand(form),D)/2
u,v,x,y,nu,Gm,b=sp.symbols('u v x y nu Gamma b',positive=True)
D=du,dv,dx,dy=sp.symbols('du dv dx dy'); X=(u,v,x,y)
E=sp.Matrix([[sp.cos(Gm*u),sp.sin(Gm*u)],[sp.sin(Gm*u),-sp.cos(Gm*u)]])
q=sp.Matrix([x,y]); dq=sp.Matrix([dx,dy]); J=sp.Matrix([[0,-1],[1,0]])
print("(1) vacuum wave against null radiation")
g2=metric(2*du*dv+nu*Gm*(q.T*E*q)[0]*du**2+dx**2+dy**2,D)
g1=metric(2*du*dv-nu**2*(x**2+y**2)*du**2+dx**2+dy**2,D)
print(" Ric(g2)=0:",sp.simplify(ricci(g2,X))==sp.zeros(4)); print(" Ric(g1):",sp.simplify(ricci(g1,X)).tolist())
P=sp.eye(2)-nu/Gm*E; Pp=sp.diff(P,u); K=sp.diff(P*P,u)/2
xn=P*q; dxn=P*dq+Pp*q*du
vq=-(q.T*K*q)[0]/2; dvn=dv+sum(sp.diff(vq,s)*ds for s,ds in ((u,du),(x,dx),(y,dy)))
pull=2*du*dvn+nu*Gm*(xn.T*E*xn)[0]*du**2+(dxn.T*dxn)[0]
Com=Pp*P-P*Pp
claim=2*du*dv-nu**2*(q.T*P*q)[0]*du**2+(dq.T*P*P*dq)[0]+(q.T*Com*dq)[0]*du
print(" pulled-back metric as claimed:",sp.simplify(sp.expand(pull-claim))==0," [P',P] =",sp.simplify(Com).tolist())
a=sp.symbols('a'); S=sp.Matrix([[0,0],[-2*a,0]]); R=sp.Matrix([[sp.cos(u/2),-sp.sin(u/2)],[sp.sin(u/2),sp.cos(u/2)]])
SS=R*S*R.T; print(" S'+S^2=aE(u):",sp.simplify(sp.diff(SS,u)+SS*SS-a*E.subs(Gm,1))==sp.zeros(2))
print("(2) conformal pair: Ricci of phi(u)^-2 g1")
ph=1+b/Gm**2*sp.cos(Gm*u); Rc=sp.simplify(ricci(sp.simplify(g1/ph**2),X))
print(" only R_uu:",all(Rc[i,j]==0 for i in range(4) for j in range(4) if (i,j)!=(0,0)),
 " R_uu-(2nu^2+2phi''/phi)=",sp.simplify(Rc[0,0]-2*nu**2-2*sp.diff(ph,u,2)/ph))
print("(3) globally hyperbolic pair, d=4: min over points and null directions of Ric(g2)(k,k)/(1+|xi|/Gamma)^2")
Ps=sp.sqrt(1+x**2+y**2); r2=x**2+y**2
for wname,W in (("gauss",sp.exp(-r2**2/16)),):   # stand-in for a cutoff
    phg=1+b/Gm**2*sp.cos(Gm*u)*W; dP=sp.diff(Ps,x)*dx+sp.diff(Ps,y)*dy
    g=metric(2*du*dv-Ps*du**2+dx**2+dy**2+dP**2/Gm**2,D)
    n=4; gi=sp.simplify(g.inv())
    Gs=[[[sum(gi[c,e]*(sp.diff(g[e,i],X[j])+sp.diff(g[e,j],X[i])-sp.diff(g[i,j],X[e])) for e in range(n))/2 for j in range(n)] for i in range(n)] for c in range(n)]
    R1=ricci(g,X)
    H=sp.Matrix(n,n,lambda i,j: sp.diff(phg,X[i],X[j])-sum(Gs[c][i][j]*sp.diff(phg,X[c]) for c in range(n)))
    f=sp.lambdify((u,x,y,Gm,b),R1+2*H/phg,'numpy'); f1=sp.lambdify((u,x,y,Gm,b),R1,'numpy')
    rng=np.random.default_rng(1)
    for G0 in (10.,100.,1000.):
        for b0 in (0.005,1.0):
            m=9
            for _ in range(1500):
                th=rng.uniform(0,2*np.pi); r=rng.uniform(0,2.5); xi=G0*rng.normal(size=2)*rng.uniform(0,3)
                M=np.array(f(rng.uniform(0,1),r*np.cos(th),r*np.sin(th),G0,b0),float); k=np.array([1,0,*xi])
                m=min(m,k@M@k/(1+np.hypot(*xi)/G0)**2)
            print(f"  Gamma={G0:6.0f} b={b0}: min {m:+.4f}")

print("(4) causal thresholds of the vacuum wave and of null radiation, nu=1/4, |u|<=1, |X|<=1")
from scipy.linalg import expm
rng=np.random.default_rng(2); Jn=np.array([[0,-1.],[1,0]])
rot=lambda t:np.array([[np.cos(t),-np.sin(t)],[np.sin(t),np.cos(t)]]); En=lambda t:np.array([[np.cos(t),np.sin(t)],[np.sin(t),-np.cos(t)]])
n0=.25
for G0 in (10.,100.,1000.,10000.):
    a0=n0/G0; A=np.block([[np.zeros((2,2)),np.eye(2)],[.25*np.eye(2)+a0*np.diag([1.,-1.]),-Jn]]); worst=0
    for _ in range(3000):
        u0,u1=np.sort(rng.uniform(-1,1,2)); U=u1-u0
        if U<1e-3: continue
        X0,X1=rng.uniform(-.7,.7,(2,2))
        A1=.5*n0*((X0@X0+X1@X1)*np.cos(n0*U)-2*X0@X1)/np.sin(n0*U)
        fr=lambda t:np.block([[rot(t/2),np.zeros((2,2))],[.5*Jn@rot(t/2),rot(t/2)]])
        F=fr(G0*u1)@expm(A*G0*U)@np.linalg.inv(fr(G0*u0))   # (x,dx/du2)
        P0=np.eye(2)-a0*En(G0*u0); P1=np.eye(2)-a0*En(G0*u1); x0=P0@X0; x1=P1@X1
        p0=np.linalg.solve(F[:2,2:],x1-F[:2,:2]@x0); p1=F[2:,:2]@x0+F[2:,2:]@p0
        A2=.5*G0*(x1@p1-x0@p0)
        def K(t):
            Pp=-n0*(En(t+np.pi/2)); PP=np.eye(2)-a0*En(t); return .5*(PP@Pp+Pp@PP)
        A2-=.5*(X1@K(G0*u1)@X1-X0@K(G0*u0)@X0)
        d=X1-X0; worst=max(worst,abs(A2-A1)*G0/(1+d@d/U))
    print(f"  Gamma={G0:7.0f}: max Gamma|A1-A2|/(1+|dX|^2/U) = {worst:.4f}")
