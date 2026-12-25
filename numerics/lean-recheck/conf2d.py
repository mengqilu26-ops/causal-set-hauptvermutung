# 2D metrics g = -e^{2 phi} du dv, u=t-x, v=t+x. Test of (G2), height_le, Prop 14, near estimate.
import numpy as np
from numpy.polynomial.legendre import leggauss
GX,GW=leggauss(24); GX=(GX+1)/2; GW=GW/2
class Phi:
    """phi = sum a_i cos(ku_i u + kv_i v + c_i)  (+ linear) ; time function T = u*al+v*be + sum b_j sin(...)"""
    def __init__(s,a,ku,kv,c,al=.5,be=.5,b=None,mu=None,mv=None,m0=None):
        s.a,s.ku,s.kv,s.c=map(np.atleast_1d,(a,ku,kv,c)); s.al,s.be=al,be
        z=np.zeros(1)
        s.b,s.mu,s.mv,s.m0=[np.atleast_1d(z if q is None else q) for q in (b,mu,mv,m0)]
    def ph(s,u,v):
        A=u[...,None]*s.ku+v[...,None]*s.kv+s.c
        return (s.a*np.cos(A)).sum(-1)
    def d(s,u,v):
        A=u[...,None]*s.ku+v[...,None]*s.kv+s.c
        S=-s.a*np.sin(A); return (S*s.ku).sum(-1),(S*s.kv).sum(-1)
    def duv(s,u,v):
        A=u[...,None]*s.ku+v[...,None]*s.kv+s.c
        return (-s.a*np.cos(A)*s.ku*s.kv).sum(-1)
    def K(s,u,v): # gauss curvature |K| = 4 e^{-2phi} phi_uv (sign: +)
        return 4*np.exp(-2*s.ph(u,v))*s.duv(u,v)
    def T(s,u,v):
        A=u[...,None]*s.mu+v[...,None]*s.mv+s.m0
        return s.al*u+s.be*v+(s.b*np.sin(A)).sum(-1)
    def dT(s,u,v):
        A=u[...,None]*s.mu+v[...,None]*s.mv+s.m0
        C=s.b*np.cos(A); return s.al+(C*s.mu).sum(-1), s.be+(C*s.mv).sum(-1)
def rays(P,zu,zv,rap,n=24,rec=False):
    """exp map from origin. frame: e0-e1=2a d_u, e0+e1=2b d_v ; z = zu*a d_u + zv*b d_v => <z,z>=-zu zv, z0=(zu+zv)/2, z1=(zv-zu)/2"""
    zu=np.asarray(zu,float); zv=np.asarray(zv,float)
    o=np.zeros_like(zu); f0=float(P.ph(np.zeros(1),np.zeros(1))[0])
    y=np.stack([o,o,o-f0-rap,o-f0+rap]) # u,v,ln a, ln b
    def F(y):
        a=np.exp(y[2]);b=np.exp(y[3]); du=zu*a; dv=zv*b
        pu,pv=P.d(y[0],y[1]); return np.stack([du,dv,-2*pu*du,-2*pv*dv])
    h=1./n; out=[y]; 
    for i in range(n):
        k1=F(y);k2=F(y+h/2*k1);k3=F(y+h/2*k2);k4=F(y+h*k3); y=y+h/6*(k1+2*k2+2*k3+k4); out.append(y)
    return np.array(out) if rec else y
def shoot(P,U,V,rap,n=24):
    f0=float(P.ph(np.zeros(1),np.zeros(1))[0]); a0=np.exp(-f0-rap); b0=np.exp(-f0+rap)
    zu=U/a0; zv=V/b0
    for it in range(60):
        y=rays(P,zu,zv,rap,n); ru=U/y[0]; rv=V/y[1]
        zu=zu*ru; zv=zv*rv
        if max(abs(ru-1).max(),abs(rv-1).max())<1e-14: break
    return zu,zv
def vol(P,U,V):
    u=U[:,None,None]*GX[None,:,None]; v=V[:,None,None]*GX[None,None,:]
    u,v=np.broadcast_arrays(u,v)
    return 0.5*U*V*(np.exp(2*P.ph(u,v))*GW[None,:,None]*GW[None,None,:]).sum((1,2))
def ball(P,rho,rap,nth=72,n=24):
    th=np.linspace(0,2*np.pi,nth,endpoint=False); z0=rho*np.cos(th); z1=rho*np.sin(th)
    Y=rays(P,z0-z1,z0+z1,rap,n,rec=True); u,v,la,lb=Y[:,0],Y[:,1],Y[:,2],Y[:,3]
    k=abs(P.K(u,v)).max(); Tu,Tv=P.dT(u,v)
    kap=min((2*np.exp(la)*Tu).min(),(2*np.exp(lb)*Tv).min())
    return k,kap
def jac(P,zu,zv,rap,n=60):
    """D(z) as 2x2 matrix in (e0,e1) components, via the Jacobi ODE J''=-K(<z,z>J-<J,z>z)"""
    Y=rays(P,np.array([zu]),np.array([zv]),rap,2*n,rec=True)[:,:,0]; K=P.K(Y[:,0],Y[:,1])
    z=np.array([(zu+zv)/2,(zv-zu)/2]); eta=np.diag([-1.,1.]); zz=z@eta@z
    M=-(zz*np.eye(2)-np.outer(z,eta@z))
    J=np.zeros((2,2)); Jp=np.eye(2); h=1./n
    for i in range(n):
        K0,K1,K2=K[2*i],K[2*i+1],K[2*i+2]
        f=lambda J,Jp,k:(Jp,k*M@J)
        a1,b1=f(J,Jp,K0);a2,b2=f(J+h/2*a1,Jp+h/2*b1,K1);a3,b3=f(J+h/2*a2,Jp+h/2*b2,K1);a4,b4=f(J+h*a3,Jp+h*b3,K2)
        J=J+h/6*(a1+2*a2+2*a3+a4);Jp=Jp+h/6*(b1+2*b2+2*b3+b4)
    return J
