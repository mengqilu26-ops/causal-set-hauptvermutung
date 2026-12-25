# validation: gamma has tau=sigma, causal; mean counts match rho*V (flat exact; V by independent series check)
import numpy as np, time
from geo import *
rng=np.random.default_rng(0)
for n in GEO:
    e=0
    if 'bumpy' not in n:
        for _ in range(20):
            f=random_geodesic(n,rng); s=np.linspace(0,1,11); g=f(s)
            e=max(e,abs(tau(n,g[0],g)-s).max(), abs(tau(n,g[4],g[4:])-(s[4:]-s[4])).max())
    # small-diamond volume -> c_d l^d
    gid,d=GEO[n]; f=random_geodesic(n,rng); r=[]
    for l in (.4,.2,.1):
        g=f(np.array([.3,.3+l])); rho=2e6/(CD[d]*l**d); buf=np.zeros((3000000,5))
        N=L.sprinkle(gid,d,R,g[0].copy(),g[1].copy(),rho,5,buf,3000000,-1); r.append((N/2e6-1)/l**2)
    print(n,'geodesic err %.1e'%e,' (V/c l^d-1)/l^2 :',np.round(r,3),' +-',np.round(7e-4/np.array([.16,.04,.01]),3))
for n,rho in (('flat3',1e8),('flat4',1e10),('planewave4',1e10),('RxS2',1e8)):
    d=GEO[n][1]; s=scale(rho,d); f=random_geodesic(n,rng); t=time.time()
    a=run_chain(n,rho,*diam_thm3(f,s,s**.5)[:2],1); b=run_chain(n,rho,*diam_thm7(f,s,s**(.5 if d==4 else 3/7))[:2],1)
    print(n,rho,'s=%.4f'%s,a-1,b-1,'%.2fs'%(time.time()-t))
