# uniformity of k, kappa over a compact diamond X (incl. boundary points), continuity of exp in the base point, and (G2) end to end in d=2
import numpy as np, jax, jax.numpy as jnp
import fields as f
from scipy.integrate import solve_ivp, quad
met=f.met2; tf=f.time_fn(2); LCm=f.LC(met); Ro=f.riem_orig(met); dtg=jax.jit(jax.grad(tf))
Nf=lambda t,y:1+0.3*np.sin(t+2*y); af=lambda t,y:1+0.25*np.cos(1.5*t-y)+0.1*t*t
def null(p,s,t1):  # null curve dy/dt=s N/a
    return solve_ivp(lambda t,y:[s*Nf(t,y[0])/af(t,y[0])],(p[0],t1),[p[1]],rtol=1e-12,atol=1e-13,dense_output=True).sol
p0=np.array([0.,0.]); q0=np.array([1.2,0.1]); T0,T1=0.,1.2
L0,R0=null(p0,-1,1.2),null(p0,1,1.2); L1,R1=null(q0,1,0.),null(q0,-1,0.)
def slice_(t,l0,r0,l1,r1): return max(l0(t)[0],l1(t)[0]),min(r0(t)[0],r1(t)[0])
def flow(p,F,z,n=200):
    def rhs(s,Y):
        x,v,P=Y[:2],Y[2:4],Y[4:].reshape(2,2); return None
    @jax.jit
    def go(p,F,z):
        def g(y):
            x,v,P=y; G=LCm(x); return (v,-jnp.einsum('ajk,j,k->a',G,v,v),-jnp.einsum('ajk,j,kb->ab',G,v,P))
        ax=lambda y,k,h: jax.tree_util.tree_map(lambda a,b:a+h*b,y,k)
        def st(y,_):
            h=1/n;k1=g(y);k2=g(ax(y,k1,h/2));k3=g(ax(y,k2,h/2));k4=g(ax(y,k3,h))
            y2=jax.tree_util.tree_map(lambda a,b,c,e,r:a+h/6*(b+2*c+2*e+r),y,k1,k2,k3,k4); return y2,None
        return jax.lax.scan(st,(p,F@z,F),None,length=n)[0]
    return go(jnp.array(p),jnp.array(F),jnp.array(z))
flowj=None
def mk(n=100):
    def go(p,F,z):
        def g(y):
            x,v,P=y; G=LCm(x); return (v,-jnp.einsum('ajk,j,k->a',G,v,v),-jnp.einsum('ajk,j,kb->ab',G,v,P))
        ax=lambda y,k,h: jax.tree_util.tree_map(lambda a,b:a+h*b,y,k)
        def st(y,_):
            h=1/n;k1=g(y);k2=g(ax(y,k1,h/2));k3=g(ax(y,k2,h/2));k4=g(ax(y,k3,h))
            return jax.tree_util.tree_map(lambda a,b,c,e,r:a+h/6*(b+2*c+2*e+r),y,k1,k2,k3,k4),None
        return jax.lax.scan(st,(p,F@z,F),None,length=n)[0]
    def info(p,F,z):
        x,v,P=go(p,F,z); J=jax.jacfwd(lambda z:go(p,F,z)[0])(z)
        dt=jax.grad(tf)(x)@P; R=jnp.einsum('ae,ebcd,bf,cg,dh->afgh',jnp.linalg.inv(P),riem(x),P,P,P)
        return x,jnp.abs(R[0,1,0,1]),dt[0]-jnp.abs(dt[1]),jnp.linalg.det(J)
    return jax.jit(jax.vmap(info,(None,None,0))), jax.jit(go)
def riem(x):
    G=LCm; g=G(x); dg=jax.jacfwd(G)(x)
    return (jnp.einsum('abdc->abcd',dg)-dg+jnp.einsum('ace,ebd->abcd',g,g)-jnp.einsum('ade,ebc->abcd',g,g))
info,go=mk()
rho=0.4; rng=np.random.RandomState(0)
th=np.linspace(0,2*np.pi,24,endpoint=False); Z=np.concatenate([rho*r*np.stack([np.cos(th),np.sin(th)],1) for r in (0.0,0.5,1.0)])
ks=[];kp=[];dets=[]
for t in np.linspace(0,1.2,9):
    l,r=slice_(t,L0,R0,L1,R1)
    for y in ([l] if r-l<1e-9 else np.linspace(l,r,5)):
        F=f.frame(met,np.array([t,y]),tf,0.0); x,k,ka,de=info(jnp.array([t,y]),F,jnp.array(Z)); ks.append(float(k.max()));kp.append(float(ka.min()));dets.append((float(de.min()/np.linalg.det(F)),float(de.max()/np.linalg.det(F))))
print("X=J((0,0),(1.2,0.1)), rho=0.4, points incl. boundary:",len(ks)," k in [%.3f,%.3f], sup k rho^2=%.3f, kappa in [%.3f,%.3f], det dexp ratio in [%.4f,%.4f]"%(min(ks),max(ks),max(ks)*rho**2,min(kp),max(kp),min(a for a,b in dets),max(b for a,b in dets)))
# continuity of exp in p with a continuous frame field
p=np.array([0.5,0.05]); z=jnp.array([0.3,-0.2]); x0=go(jnp.array(p),f.frame(met,p,tf,0.),z)[0]
print("continuity |exp_{p+h}(z)-exp_p(z)|:",[(h,float(np.linalg.norm(go(jnp.array(p+h),f.frame(met,p+h,tf,0.),z)[0]-x0))) for h in (1e-1,1e-2,1e-3)])
# (G2) in d=2: c_2=1/2
k=max(ks); kap=min(kp); K=23*16*k/kap**2; worst=0;worstK=0
for n in range(60):
    p=np.array([0.3,0.0])+0.1*rng.randn(2); F=np.array(f.frame(met,p,tf,0.)); w0=rng.uniform(0.05,0.13); w=np.array([w0,w0*np.tanh(rng.uniform(-3,3))])
    q=np.array(go(jnp.array(p),jnp.array(F),jnp.array(w))[0]); tau2=w[0]**2-w[1]**2
    l0,r0,l1,r1=null(p,-1,q[0]),null(p,1,q[0]),null(q,1,p[0]),null(q,-1,p[0])
    gx,gw=np.polynomial.legendre.leggauss(20)
    # split at the corners: use null-type split via dense quad
    def inner(t):
        lo,hi=slice_(t,l0,r0,l1,r1)
        if hi<=lo: return 0.
        y=(hi+lo)/2+(hi-lo)/2*gx; return (hi-lo)/2*np.sum(gw*Nf(t,y)*af(t,y))
    from scipy.optimize import brentq
    c1=brentq(lambda t:l0(t)[0]-l1(t)[0],p[0],q[0]); c2=brentq(lambda t:r0(t)[0]-r1(t)[0],p[0],q[0]); br=sorted([p[0],c1,c2,q[0]])
    V=sum(quad(inner,a,b,epsabs=1e-13,epsrel=1e-11)[0] for a,b in zip(br,br[1:]))
    r=float(tf(jnp.array(q))-tf(jnp.array(p))); e=abs(V/(0.5*tau2)-1); worst=max(worst,e/r**2); worstK=K
print("(G2) d=2: max |V/(c tau^2)-1|/r^2 = %.4f over 60 random pairs (boost up to cosh 3); Lean constant K=23*4^2 k/kappa^2 = %.1f"%(worst,worstK))
