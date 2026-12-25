import numpy as np, sys, time
from conf2d import *
from scipy.optimize import minimize
def build(x,m):
    x=np.asarray(x); 
    a,ku,kv,c=x[:m],x[m:2*m],x[2*m:3*m],x[3*m:4*m]
    al,be=np.exp(x[4*m]),np.exp(x[4*m+1]); b=x[4*m+2]; mu,mv,m0=x[4*m+3:4*m+6]; rap=x[4*m+6]
    return Phi(a,ku,kv,c,al,be,b,mu,mv,m0),rap
def setup(P,rap,fr=1.):
    rho=1.0
    for _ in range(40):
        k,kap=ball(P,rho,rap)
        if k*rho**2>1: rho*=max(.3,min(.98,.97/np.sqrt(k)/rho))
        elif not kap>0: rho*=.8
        else: break
    else: return None
    rho*=fr; k,kap=ball(P,rho,rap,120,30)
    return (rho,k,kap) if kap>0 and k*rho**2<=1 else None
xi=np.concatenate([np.linspace(-9,9,37),np.linspace(-1,1,9)])
def evaluate(P,rap,fr=1.):
    s=setup(P,rap,fr)
    if s is None: return None
    rho,k,kap=s; res={}
    # prop 14 + height: w0 up to rho/4
    w0=np.array([.05,.3,.7,.999])*rho/4
    W0,XI=np.meshgrid(w0,xi); W0=W0.ravel();XI=XI.ravel()
    be=np.tanh(XI); zu=2*W0/(1+np.exp(2*XI)); zv=2*W0/(1+np.exp(-2*XI))  # zu*zv=tau^2,(zu+zv)/2=w0
    y=rays(P,zu,zv,rap); U,V=y[0],y[1]; vo=vol(P,U,V); R=vo/(zu*zv/2)
    e=8*k*W0**2; up=(1+e)*np.sqrt((1+e)/(1-e)); lo=(1-e)*np.sqrt((1-e)/(1+e))
    if k>0: res['p14']=np.nanmax(np.where(R>1,(R-1)/(up-1),(1-R)/(1-lo)))
    r=P.T(U,V)-P.T(np.zeros(1),np.zeros(1)); res['height']=np.max(W0*kap/r)
    # G2
    r0=min(kap*rho/8,kap/np.sqrt(46*16*k) if k>0 else 1e9); Kc=23*16*k/kap**2
    # choose w0 so that r=r0*frac ; r ~ linear: iterate
    for fac in(1.,.4):
        W=np.full_like(xi,r0/kap*fac)
        for _ in range(30):
            zu=2*W/(1+np.exp(2*xi)); zv=2*W/(1+np.exp(-2*xi)); y=rays(P,zu,zv,rap); r=P.T(y[0],y[1])-P.T(np.zeros(1),np.zeros(1)); W=W*np.clip(r0*fac/r,.2,1.5)
        zu=2*W/(1+np.exp(2*xi)); zv=2*W/(1+np.exp(-2*xi)); y=rays(P,zu,zv,rap); r=P.T(y[0],y[1])-P.T(np.zeros(1),np.zeros(1))
        R=vol(P,y[0],y[1])/(zu*zv/2); q=abs(R-1)/(Kc*r**2); i=q.argmax()
        if q[i]>res.get('G2',(0,))[0]: res['G2']=(q[i],xi[i],R[i]-1,r[i],r0)
        res['hG2']=max(res.get('hG2',0),(W*kap/r).max())
    # near estimate at a few points of the ball
    m=0
    for th in rng.uniform(0,2*np.pi,3):
        z0,z1=.999*rho*np.cos(th),.999*rho*np.sin(th); D=jac(P,z0-z1,z0+z1,rap,20)
        m=max(m,np.linalg.norm(D-np.eye(2),2)/(k*(z0*z0+z1*z1)/5))
    res['near']=m; res['par']=(rho,k,kap); return res
if __name__=='__main__':
    seed=int(sys.argv[1]); rng=np.random.default_rng(seed); t0=time.time(); best={}
    m=3; N=0
    def rnd():
        sc=10**rng.uniform(-.5,1); amp=10**rng.uniform(-2,.3)
        return np.concatenate([rng.normal(size=m)*amp,rng.normal(size=m)*sc,rng.normal(size=m)*sc,rng.uniform(0,6.28,m),
          [rng.normal()*rng.choice([0,1,3]),0,rng.normal()*rng.choice([0,.3])],rng.normal(size=2)*3,[rng.uniform(0,6),0.]])
    def fr(P,x): # default: frame adapted to T at p, sometimes boosted
        Tu,Tv=P.dT(np.zeros(1),np.zeros(1)); return .5*np.log(Tu[0]/Tv[0]) if Tu>0 and Tv>0 else None
    vals={'G2':[], 'p14':[], 'height':[], 'near':[]}
    while time.time()-t0<25:
        x=rnd(); P,_=build(x,m); rap=fr(P,x)
        if rap is None: continue
        x[-1]=rap+rng.normal()*rng.choice([0,0,1]); 
        r=evaluate(P,x[-1],rng.choice([1.,.3])); 
        if r is None: continue
        N+=1
        for key in vals:
            v=r[key][0] if key=='G2' else r[key]
            if np.isfinite(v): vals[key].append((v,tuple(x)))
    print('seed',seed,'metrics',N)
    for key in vals:
        L=sorted(vals[key],reverse=True)[:1]; print(key,'random max',L[0][0])
        def obj(x):
            P,rap=build(x,m)
            try: r=evaluate(P,rap)
            except Exception: return 0.
            if r is None: return 0.
            v=r[key][0] if key=='G2' else r[key]; return -v if np.isfinite(v) else 0.
        t1=time.time()
        class Stop(Exception): pass
        bestv=[0,None]
        def o(x):
            v=obj(x)
            if v<bestv[0]: bestv[0]=v; bestv[1]=np.array(x)
            if time.time()-t1>25: raise Stop
            return v
        try:
            minimize(o,np.array(L[0][1]),method='Nelder-Mead',options=dict(maxfev=4000,adaptive=True))
        except Stop: pass
        P,rap=build(bestv[1],m); print('   optimised',-bestv[0], evaluate(P,rap))
