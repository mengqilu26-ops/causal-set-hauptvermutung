import os
os.environ["XLA_FLAGS"]="--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1"
os.environ["OMP_NUM_THREADS"]="1"
import jax, jax.numpy as jnp, numpy as np, sys
jax.config.update("jax_enable_x64",True)
from jax import jacfwd, jit, lax
def met2(x):  # d=2, N,a depend on t,x
    t,y=x; N=1+0.3*jnp.sin(t+2*y); a=1+0.25*jnp.cos(1.5*t-y)+0.1*t*t
    return jnp.array([[-N**2,0.],[0.,a**2]])
def met3(x):  # d=3 with shift and anisotropic non diagonal spatial part
    t,y,w=x
    N=1+0.2*jnp.sin(t+y-2*w); b=jnp.array([0.2*jnp.cos(t-w),0.15*jnp.sin(2*y+t)])
    h=jnp.array([[1+0.3*jnp.sin(y+t),0.2*jnp.cos(w*y)],[0.2*jnp.cos(w*y),1.2+0.3*jnp.cos(2*t+w)]])
    hb=h@b
    return jnp.block([[jnp.array([[-N**2+b@hb]]),hb[None,:]],[hb[:,None],h]])
def met4(x):  # d=4 generic
    A=jnp.array(np.random.RandomState(3).randn(4,4,4)); B=jnp.array(np.random.RandomState(4).randn(4,4))
    P=jnp.sin(jnp.einsum('ijk,k->ij',A,x)+B); P=0.07*(P+P.T)
    return jnp.diag(jnp.array([-1.,1,1,1]))+P
def time_fn(d):
    c=jnp.array([0.15,-0.1,0.12][:d-1])
    return lambda x: x[0]*(1+0.1*jnp.sin(x[1]))+c@jnp.sin(x[1:])   # t with timelike gradient, not a coordinate
def LC(met):
    def G(x):
        g=met(x); dg=jacfwd(met)(x)   # dg[i,j,k]=d_k g_ij
        L=0.5*(jnp.einsum('ijk->ijk',dg)+jnp.einsum('ikj->ijk',dg)-jnp.einsum('jki->ijk',dg)) # L_i,jk
        return jnp.einsum('ai,ijk->ajk',jnp.linalg.inv(g),L)
    return G
def frame(met,p,tf,boost):
    """orthonormal frame F: columns; F[:,0] future timelike; optionally boosted away from grad t"""
    d=len(p); g=np.array(met(p)); dt=np.array(jax.grad(tf)(p)); T=-np.linalg.inv(g)@dt
    nn=T@g@T; assert nn<0; T=T/np.sqrt(-nn)
    cols=[T]; eta=np.diag([-1.]+[1.]*(d-1))
    for i in range(1,d):
        v=np.eye(d)[i].copy()
        for a,c in enumerate(cols): v=v-eta[a,a]*(v@g@c)*c
        cols.append(v/np.sqrt(v@g@v))
    F=np.stack(cols,1)
    if boost:
        ch,sh=np.cosh(boost),np.sinh(boost); L=np.eye(d); L[0,0]=L[1,1]=ch; L[0,1]=L[1,0]=sh; F=F@L
    return jnp.array(F)
def build(met,p,F,N=300):
    G=LC(met); d=len(p)
    def flow(z):
        def f(y):
            x,v,P=y; g=G(x)
            return (v,-jnp.einsum('ajk,j,k->a',g,v,v),-jnp.einsum('ajk,j,kb->ab',g,v,P))
        ax=lambda y,k,h: jax.tree_util.tree_map(lambda a,b:a+h*b,y,k)
        def step(y,_):
            h=1.0/N; k1=f(y);k2=f(ax(y,k1,h/2));k3=f(ax(y,k2,h/2));k4=f(ax(y,k3,h))
            return jax.tree_util.tree_map(lambda a,b,c,e,r:a+h/6*(b+2*c+2*e+r),y,k1,k2,k3,k4),None
        y,_=lax.scan(step,(p,F@z,F),None,length=N); return y
    exp=lambda z: flow(z)[0]
    dexp=jacfwd(exp)
    pull=lambda z: dexp(z).T@met(exp(z))@dexp(z)
    Gz=LC(pull)
    D=lambda z: jnp.linalg.inv(flow(z)[2])@dexp(z)     # independent of D_parallel
    allf=lambda z: dict(x=exp(z),P=flow(z)[2],J=dexp(z),H=jacfwd(dexp)(z),g=pull(z),dg=jacfwd(pull)(z),
        G=Gz(z),Gp=jacfwd(Gz)(z),D=D(z),Dp=jacfwd(D)(z),v=flow(z)[1])
    return jit(allf)
def riem_lean(G,Gp,x,y,v):  # Gp[a,b,c,m]=d_m G^a_bc ; riem G G' x y v
    return (jnp.einsum('abcm,m,b,c',Gp,x,y,v)-jnp.einsum('abcm,m,b,c',Gp,y,x,v)
        +jnp.einsum('abc,b,c',G,x,jnp.einsum('abc,b,c',G,y,v))-jnp.einsum('abc,b,c',G,y,jnp.einsum('abc,b,c',G,x,v)))
def riem_orig(met):
    G=LC(met)
    def R(x):
        g=G(x); dg=jacfwd(G)(x)  # MTW: R^a_bcd = d_c G^a_bd - d_d G^a_bc + G^a_ce G^e_bd - G^a_de G^e_bc
        return (jnp.einsum('abdc->abcd',dg)-jnp.einsum('abcd->abcd',dg)+jnp.einsum('ace,ebd->abcd',g,g)-jnp.einsum('ade,ebc->abcd',g,g))
    return jit(R)
def area(x,y): return np.sqrt(max(x@x*(y@y)-(x@y)**2,0))
def run(name,met,p,rho,boost,npts,seed=0,N=300):
    d=len(p); p=jnp.array(p); tf=time_fn(d); F=frame(met,p,tf,boost); A=build(met,p,F,N); Ro=riem_orig(met)
    eta=np.diag([-1.]+[1.]*(d-1)); rng=np.random.RandomState(seed); m={}
    def upd(k,v): m[k]=max(m.get(k,0),float(v))
    a0=A(jnp.zeros(d)); upd('g_zero',abs(a0['g']-eta).max()); upd('D_zero',abs(a0['D']-np.eye(d)).max()); upd('Gamma(0)=0',abs(a0['G']).max())
    pairs=[(i,j) for i in range(d) for j in range(i+1,d)]
    kmax=0; kap=1e9; sat=0; pts=[]; wrong={}
    def w(k,v): wrong[k]=max(wrong.get(k,0),float(v))
    for n in range(npts):
        z=rng.randn(d); z*=rho*(0.999 if n<npts//2 else rng.rand()**(1/d))/np.linalg.norm(z); s=rng.rand()
        a={k:np.array(v) for k,v in A(jnp.array(z)).items()}; pts.append((z,a))
        G,Gp,D,Dp,g=a['G'],a['Gp'],a['D'],a['Dp'],a['g']
        upd('Gamma_symm',abs(G-G.transpose(0,2,1)).max())
        x,y,u,v=rng.randn(4,d)
        cmp=np.einsum('ijk,k,i,j',a['dg'],x,u,v)-(np.einsum('abc,b,c',G,x,u)@g@v+u@g@np.einsum('abc,b,c',G,x,v)); upd('compat',abs(cmp))
        # Gamma as the transform of the connection of the original metric
        Gt=np.linalg.solve(a['J'],(np.einsum('ajk,jb,kc->abc',np.array(LC(met)(jnp.array(a['x']))),a['J'],a['J'])+a['H']).reshape(d,-1)).reshape(d,d,d)
        upd('Gamma=transformed LC',abs(G-Gt).max())
        # at s z with radial vector z
        b={k:np.array(q) for k,q in A(jnp.array(s*z)).items()}
        upd('geodesic',abs(np.einsum('abc,b,c',b['G'],z,z)).max())
        lhs=np.einsum('abm,m->ab',b['Dp'],z); rhs=b['D']@np.einsum('abc,b->ac',b['G'],z)
        upd('D_parallel',abs(lhs-rhs).max()); w('D_parallel sign flipped',abs(lhs+rhs).max()); w('Gamma(sz)(z,.) itself',abs(rhs).max())
        upd('D(z) z = z',abs(D@z-z).max()); upd('g = mink(D,D)',abs(g-D.T@eta@D).max())
        R=riem_lean(G,Gp,x,y,u); Rm=np.array(Ro(jnp.array(a['x'])))
        J=a['J']; R2=np.einsum('abcd,b,c,d',Rm,J@u,J@x,J@y)
        upd('riem = textbook R(x,y)u',abs(J@R-R2).max()); w('riem size',abs(R).max())
        w('riem with GG terms flipped',abs(J@(2*(np.einsum('abcm,m,b,c',Gp,x,y,u)-np.einsum('abcm,m,b,c',Gp,y,x,u))-R)-R2).max())
        # curvature form on bivectors in frame components
        Di=np.linalg.inv(D); fr=np.zeros((d,)*4)
        fr=np.einsum('ae,ebcd,bf,cg,dh->afgh',np.linalg.inv(a['P']),Rm,a['P'],a['P'],a['P'])  # R^a_{u x y} in frame
        low=np.einsum('ae,efgh->afgh',eta,fr)  # eta(R(x,y)u, v): low[v,u,x,y]
        upd('antisym in (u,v)',abs(low+low.transpose(1,0,2,3)).max())
        M=np.array([[low[j,i,k,l] for (k,l) in pairs] for (i,j) in pairs]); kz=np.linalg.norm(M,2); kmax=max(kmax,kz)
        for _ in range(200):
            x,y,u,v=rng.randn(4,d)
            q=abs((eta@(D@np.array(riem_lean(G,Gp,x,y,u))))@v) if _<3 else abs(np.einsum('vuxy,v,u,x,y',low,v,D@u,D@x,D@y))
            r=q/(area(D@x,D@y)*area(D@u,v)); upd('curv ratio / k(z)',r/kz)
        dtf=np.array(jax.grad(tf)(jnp.array(a['x'])))@J@Di   # dt as function of frame components
        kap=min(kap,dtf[0]-np.linalg.norm(dtf[1:]))
        upd('vol density',abs(np.sqrt(abs(np.linalg.det(g)))-np.sqrt(abs(np.linalg.det(np.array(met(jnp.array(a['x']))))))*abs(np.linalg.det(J))))
        upd('sqrtDet=|det D|',abs(np.sqrt(abs(np.linalg.det(g)))-abs(np.linalg.det(D))))
    near=max(np.linalg.norm(a['D']-np.eye(d),2)/(kmax*(z@z)/5) for z,a in pts)
    print(f"== {name} d={d} rho={rho} boost={boost}: k(sup sampled)={kmax:.4f} k rho^2={kmax*rho**2:.3f} kappa(sampled)={kap:.4f}  max|Dz-1|/(k|z|^2/5)={near:.3f}")
    for k,v in m.items(): print(f"   {k:28s} {v:.2e}")
    for k,v in wrong.items(): print(f"   [scale/wrong sign] {k:28s} {v:.2e}")
    sys.stdout.flush()
if __name__=="__main__":
    run('A',met2,[0.2,0.3],0.5,0.0,10); run('A',met2,[0.2,0.3],0.5,0.6,10)
    run('B',met3,[0.1,-0.2,0.4],0.4,0.0,8); run('B',met3,[0.1,-0.2,0.4],0.4,0.5,8)
