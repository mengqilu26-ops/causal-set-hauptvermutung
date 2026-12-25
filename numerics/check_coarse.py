"""Numerical checks for coarse.tex (run time under a minute).
A: C^0-rough, non-conformal 2D metrics: volume error is O(delta), uniformly in the wavelength.
B: order-one conformal waves at the discreteness length: volumes (and counts) unchanged, proper times not.
C: a hidden circle of length L: volume error is O(L).
D: the metric read off from volumes of a rough space is the coarse one (extrapolation step)."""
import numpy as np
rng=np.random.default_rng(1)

def A():
    print("A  g=-dt^2+a^2dx^2, a=1+delta sin(kx+1)sin(kt): sup|V_g-V_flat| over 4000 pairs")
    n=4000
    t0=rng.uniform(0,.6,n); T=rng.uniform(.02,1,n)*(1-t0)
    x0=rng.uniform(-.3,.3,n); x1=x0+rng.uniform(-1.05,1.05,n)*T
    for d in (.1,.03):
        for k in (5,20,80,320):
            a=lambda t,x:1+d*np.sin(k*x+1)*np.sin(k*t)
            m=max(600,int(12*k)); h=T/m
            def ray(x,t,h,s):
                out=np.empty((m+1,n)); out[0]=x
                for i in range(m):
                    k1=s/a(t,x); x=x+h*s/a(t+h/2,x+h*k1/2); t=t+h; out[i+1]=x
                return out
            pr,pl=ray(x0,t0,h,1),ray(x0,t0,h,-1)
            qr,ql=ray(x1,t0+T,-h,-1)[::-1],ray(x1,t0+T,-h,1)[::-1]   # right/left edge of past of q
            lo,hi=np.maximum(pl,ql),np.minimum(pr,qr)
            w=np.maximum(hi-lo,0)
            # width in volume: integral of a dx, in closed form
            tt=t0+np.arange(m+1)[:,None]*h
            W=w-(d/k)*np.sin(k*tt)*(np.cos(k*hi+1)-np.cos(k*lo+1))*(w>0)
            V=((W[1:]+W[:-1])/2).sum(0)*h
            dx=x1-x0; V0=np.where(T>abs(dx),(T*T-dx*dx)/2,0)
            print(f"   delta={d:4} k={k:4}  sup err/delta = {abs(V-V0).max()/d:.4f}   (|curvature| ~ delta k^2 = {d*k*k:.0f})")

def B():
    print("B  Omega^2=1+cos(kx)/2 with k=1/s, s=rho^(-1/2); sprinkled w.r.t. the ROUGH volume, compared with FLAT volumes")
    for rho in (1000,4000,16000):
        k=rho**.5; res=[]
        for rough in (0,1):
            # box u,v in [0,1.42]: V=du dv/2
            L=2**.5; N=rng.poisson(1.6*rho)
            u,v=rng.uniform(0,L,(2,N)); x=(v-u)/2
            om=1+.5*np.cos(k*x)*rough
            keep=rng.uniform(0,1.6,N)<om; u,v=u[keep],v[keep]; n=len(u)
            i,j=rng.integers(0,n,(2,3000)); ok=(u[j]>u[i])&(v[j]>v[i]); i,j=i[ok],j[ok]
            Vf=(u[j]-u[i])*(v[j]-v[i])/2
            cnt=np.array([((u>=u[a])&(u<=u[b])&(v>=v[a])&(v<=v[b])).sum() for a,b in zip(i,j)])
            res.append((abs(cnt-rho*Vf)/np.sqrt(rho*Vf+1)).max()); e=abs(cnt/rho-Vf).max()*rho**.5
        print(f"   rho={rho:6} sup|N-rho V_flat|/sqrt(rho V_flat+1): flat {res[0]:.2f}, rough {res[1]:.2f}; rho^(1/2) sup|N/rho-V_flat| (rough) = {e:.2f}; proper-time ratio along x=0: {1.5**.5:.3f}")

def C():
    print("C  2D x circle of length L (normalised volume): sup volume loss / L")
    g=(np.arange(300)+.5)/300
    for L in (.4,.2,.1,.05):
        worst=0
        for _ in range(60):
            U,Vv=rng.uniform(.02,1.4,2); th=rng.uniform(0,L)
            a,b=np.meshgrid(g,g); t1=np.sqrt(a*b*U*Vv); t2=np.sqrt((1-a)*(1-b)*U*Vv)
            f=0
            for q in (np.arange(40)+.5)/40*L:
                c=lambda z:min(z%L,L-z%L)
                f=f+((t1>=c(q))&(t2>=c(q-th)))
            if U*Vv<min(th,L-th)**2: f=0*a
            worst=max(worst,U*Vv/2*(1-np.mean(f)/40))
        print(f"   L={L:5} {worst/L:.3f}")

def D():
    print("D  flat 2D x Omega^2=1+0.3 sin(2x)+cos(kx)/2: conformal factor at a point, read from V(x,x+Rw)/R^2 by extrapolation")
    f=lambda x:1+.3*np.sin(2*x)
    z,w=np.polynomial.legendre.leggauss(400)
    for k in (100,400,1600):
        e=[]
        for x0 in np.linspace(-.5,.5,41):
            Rs=np.linspace(.4,.8,4); val=[]
            for R in Rs:   # diamond centred on x0, duration R, width (R/2-|y|)*2
                y=z*R/2; Y=np.concatenate([(y-R/2)/2,(y+R/2)/2]); W=np.concatenate([w,w])*R/4
                smooth=(W*(R-2*abs(Y))*f(x0+Y)).sum()
                # exact integral of the wave: 1/2 cos(k x0) * (2-2cos(kR/2))*2/k^2
                val.append((smooth+.5*np.cos(k*x0)*4*(1-np.cos(k*R/2))/k**2)/(R*R/2))
            P=sum(val[i]*np.prod([Rs[j]/(Rs[j]-Rs[i]) for j in range(4) if j!=i]) for i in range(4))
            e.append(abs(P-f(x0)))
        print(f"   k={k:5}  sup|recovered - coarse Omega^2| = {max(e):.2e}   (rough Omega^2 differs from coarse by up to 0.5)")
A();B();C();D()
