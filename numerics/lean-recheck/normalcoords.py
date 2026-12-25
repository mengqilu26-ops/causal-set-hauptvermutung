# non-flat metric satisfying every NormalCoords field exactly (symbolic), d=2,3
# D z u = (1-cQ) u + c m(z,u) z , Q=m(z,z); omega(z)(x) v = -3c( m(z,v)x - m(x,v)z )
# Gamma = D^{-1}( D'(x)y + omega(x) D y )
import sympy as sp, sys
from itertools import product
d=int(sys.argv[1]); c=sp.Rational(1,7)
Z=sp.symbols('z0:%d'%d); z=sp.Matrix(Z)
eta=sp.diag(*([-1]+[1]*(d-1)))
m=lambda a,b:(a.T*eta*b)[0]
Q=sp.expand(m(z,z))
E=[sp.Matrix([1 if i==j else 0 for i in range(d)]) for j in range(d)]
Dm=(1-c*Q)*sp.eye(d)+c*z*(z.T*eta)
g=(Dm.T*eta*Dm).applyfunc(sp.expand)
ginv=(g.inv()).applyfunc(sp.simplify)
# Levi-Civita symbols from g alone
G=[[[sp.simplify(sum(ginv[a,k]*(sp.diff(g[k,i],Z[j])+sp.diff(g[k,j],Z[i])-sp.diff(g[i,j],Z[k])) for k in range(d))/2) for j in range(d)] for i in range(d)] for a in range(d)]
def Gam(x,y): return sp.Matrix([sum(G[a][i][j]*x[i]*y[j] for i in range(d) for j in range(d)) for a in range(d)])
# g_zero
print('g_zero', g.subs({s:0 for s in Z})==eta)
# geodesic: Gamma(s z)(z,z)=0  (homogeneous: check at generic z)
s=sp.symbols('s')
geo=Gam(z,z).applyfunc(sp.simplify); print('geodesic', geo==sp.zeros(d,1))
# D_parallel: D'(z) z u = D(z) Gamma(z)(z,u); at s z follows by substitution since z=(sz)/s
ok=True
for u in E:
    lhs=sum(((Dm*u).diff(Z[i])*Z[i] for i in range(d)),sp.zeros(d,1))
    rhs=Dm*Gam(z,u)
    ok&=((lhs-rhs).applyfunc(sp.simplify)==sp.zeros(d,1))
print('D_parallel',ok)
print('symm',all(sp.simplify(G[a][i][j]-G[a][j][i])==0 for a in range(d) for i in range(d) for j in range(d)))
# compat g'(x)(u,v)=g(Gamma(x,u),v)+g(u,Gamma(x,v))
ok=True
for i,j,k in product(range(d),repeat=3):
    lhs=sp.diff(g[j,k],Z[i])
    rhs=(Gam(E[i],E[j]).T*g*E[k])[0]+(E[j].T*g*Gam(E[i],E[k]))[0]
    ok&=sp.simplify(lhs-rhs)==0
print('compat',ok)
# Riemann with the sign convention of riem
def riem(i,j,k):
    x,y,v=E[i],E[j],E[k]
    t=Gam(y,v).diff(Z[i])-Gam(x,v).diff(Z[j])+Gam(x,Gam(y,v))-Gam(y,Gam(x,v))
    return t
import pickle, random, numpy as np
R={}
for i,j,k in product(range(d),repeat=3):
    if i<j: R[i,j,k]=(Dm*riem(i,j,k))
R0=riem(0,1,1).subs({s:0 for s in Z}); print('riem(e0,e1)e1 at 0 =',list(R0),' (nonzero => not flat); expected 6c m(e1,e1) e0 =',6*c)
# numeric operator norm of curvature on bivectors in the frame, sup over ball
f={key:sp.lambdify(Z,val,'numpy') for key,val in R.items()}
Df=sp.lambdify(Z,Dm,'numpy')
pairs=[(i,j) for i in range(d) for j in range(i+1,d)]
def opnorm(zv):
    D=np.array(Df(*zv),float); Di=np.linalg.inv(D)
    # W[(ij),(k,l)]= m(D R(E_i,E_j)E_k , e_l) -> frame comps
    T=np.zeros((d,d,d,d))
    for (i,j,k),h in f.items():
        val=np.array(h(*zv),float).ravel()*np.array([-1]+[1]*(d-1))
        T[i,j,k]=val; T[j,i,k]=-val
    T=np.einsum('ijkl,ia,jb,kc->abcl',T,Di,Di,Di)
    anti=np.abs(T+T.transpose(0,1,3,2)).max()
    M=np.array([[T[a,b,p,q] for (p,q) in pairs] for (a,b) in pairs])
    return np.linalg.norm(M,2),anti
rng=np.random.default_rng(0)
for rho in [0.5,0.8,1.0]:
    best=0;an=0
    for _ in range(4000):
        v=rng.normal(size=d); v*=rho*rng.random()**(1/d)/np.linalg.norm(v)
        n,a=opnorm(v); best=max(best,n); an=max(an,a)
    print('rho',rho,'sup opnorm k≈%.4f'%best,'k rho^2=%.3f'%(best*rho**2),'antisym err %.1e'%an)
