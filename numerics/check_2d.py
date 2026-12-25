"""(G2) and the shifting lemma in d=2, boosts up to 1000.
g = -W(U,V) dU dV, U=T+X, V=T-X, W=1+0.3 sin(U+0.4)+0.2 cos(1.7V)+0.2 sin(U-V).
Volume = (1/2) int W dU dV. Proper time: maximize int sqrt(W U'V') over V(U)
(convex problem in the unknown nodes, Newton), in boosted unit coordinates."""
import numpy as np
from scipy.linalg import solve_banded
W=lambda U,V:1+.3*np.sin(U+.4)+.2*np.cos(1.7*V)+.2*np.sin(U-V)
WV=lambda U,V:-.34*np.sin(1.7*V)-.2*np.cos(U-V)
WVV=lambda U,V:-.578*np.cos(1.7*V)-.2*np.sin(U-V)
gx,gw=np.polynomial.legendre.leggauss(40); gx=(gx+1)/2; gw=gw/2
def vol(p,a,b):
    return .5*a*b*np.einsum('i,j,ij',gw,gw,W(p[0]+a*gx[:,None],p[1]+b*gx[None,:]))
def tau(p,a,b,N=200):
    # nodes U_i uniform, V_i=p1+b*y_i ; L=sum sqrt(h*W_mid*(y_{i+1}-y_i)) * sqrt(ab)
    h=1/N; y=np.linspace(0,1,N+1); Um=p[0]+a*(np.arange(N)+.5)*h
    def parts(y):
        d=np.diff(y); m=(y[1:]+y[:-1])/2; V=p[1]+b*m
        return d,W(Um,V),b*WV(Um,V),b*b*WVV(Um,V)
    def L(y):
        d,w,_,_=parts(y); return np.sum(np.sqrt(h*w*d)) if (d>0).all() else -1
    for _ in range(60):
        d,w,w1,w2=parts(y); f=np.sqrt(h*w*d)
        A=w1/(2*w); fl=f*(A/2-1/(2*d)); fr=f*(A/2+1/(2*d))
        c=w2/(2*w)-w1**2/(4*w*w)
        rr=f*(c/4-1/(4*d*d)+A*A/4+A/(2*d)); ll=f*(c/4-1/(4*d*d)+A*A/4-A/(2*d)); lr=f*(c/4+1/(4*d*d)+A*A/4)
        G=fr[:-1]+fl[1:]; D=rr[:-1]+ll[1:]; O=lr[1:-1]
        ab=np.zeros((3,N-1)); ab[1]=D; ab[0,1:]=O; ab[2,:-1]=O
        step=-solve_banded((1,1),ab,G); t=1.
        y2=y.copy()
        while True:
            y2[1:-1]=y[1:-1]+t*step
            if L(y2)>=L(y)-1e-14: break
            t/=2
            if t<1e-8: y2=y.copy(); break
        done=np.abs(y2-y).max()<1e-12; y=y2
        if done: break
    return np.sqrt(a*b)*L(y)
def tauR(p,a,b): # Richardson, error O(h^4)
    return (4*tau(p,a,b,400)-tau(p,a,b,200))/3
if __name__=="__main__":
    rng=np.random.default_rng(1)
    print("(G2): max |V/(tau^2/2)-1| / r^2 and / tau^2, r = height")
    pts=rng.uniform(-3,3,(12,2))
    for g in [1,3,10,100,1000]:
        for r in [.4,.1]:
            m=0;mt=0
            for p in pts:
                for s in (1,-1):
                    a,b=(2*r*g**2/(1+g**2),2*r/(1+g**2)) ; 
                    if s<0:a,b=b,a
                    t=tauR(p,a,b); e=abs(vol(p,a,b)/(t*t/2)-1); m=max(m,e/r**2); mt=max(mt,e/t**2)
            print(f"rapidity factor {g:5d} r={r}: {m:.4f}  {mt:.4f}")
    print("shift: max [tau(phi_-u p,z)-tau(p,z)]/sqrt(u), and /u for tau>=0.5")
    for u in [1e-2,1e-3,1e-4]:
        m=mk=0
        for p in pts:
            for a,b in [(1,1),(1,1e-1),(1,1e-3),(1,1e-5),(1,1e-8)]:
                q=(p[0]-u,p[1]-u); d=tauR(q,a+u,b+u)-tauR(p,a,b); m=max(m,d/np.sqrt(u))
                if b==1: mk=max(mk,d/u)
        print(u,round(m,3),round(mk,3))
