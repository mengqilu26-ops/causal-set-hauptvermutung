"""Checks for frames-proof.  (1) max over T1-good diamonds J of |int_J exp(i k.x)| * Gamma^(d/2), k = unit spacelike
covector seen with boost Gamma.  Bounded = the ripple is invisible once Gamma >= C (rho/Lambda)^(2/d).
(2) d=2: one sampled set, density rho(1+e cos x^1), counted in unboosted cells of M2 (rippled) and of M1 (flat, boosted)."""
import numpy as np
rng=np.random.default_rng(3)
th=(np.arange(6000)+.5)*np.pi/6000
zt=np.linspace(0,2500,100001); J1t=np.concatenate([np.cos(th[None]-z[:,None]*np.sin(th[None])).mean(1) for z in np.array_split(zt,400)])
def Bhat(d,r,K):                      # Fourier transform of the (d-1)-ball of radius r at |k|=K
    z=r*K
    if d==2: return 2*np.sin(z)/K
    if d==3: return 2*np.pi*r*np.interp(z,zt,J1t)/K
    return 4*np.pi*(np.sin(z)-z*np.cos(z))/K**3
def F(d,tau,s):                       # k.k=1, k.Delta=s, rest frame of J
    k0=s/tau; K=np.sqrt(1+k0*k0); h=tau/2
    n=int(400+12*K*h); t=(np.arange(n)+.5)*h/n
    return abs(2*np.sum(np.cos(k0*t)*Bhat(d,h-t,K))*h/n)
print("max |F| Gamma^(d/2) over diamonds with T1-extents <= 1")
for d in (2,3,4):
    row=[]
    for G in (10,30,100,300,1000):
        v=np.sqrt(1-1/G**2); m=0
        for i in range(3000):
            a=rng.random()**.3; b=min(1,a*10**(-rng.random()*2.2*np.log10(G)*(i%4>0)))     # extents in x0+x1, x0-x1
            tr=0 if d==2 or i%2 else rng.random()*.99
            tau=np.sqrt(a*b*(1-tr)); s=G/2*((1-v)*a-(1+v)*b)
            m=max(m,F(d,tau,s))
        row.append(m*G**(d/2))
    print(d," ".join("%.3f"%x for x in row))
def lam(N,mu):                        # least L with |N-mu|<=sqrt(L mu)+L
    x=(-np.sqrt(mu)+np.sqrt(mu+4*abs(N-mu)))/2; return x*x
rho,e=200000,.1; G=rho/5; v=np.sqrt(1-1/G**2)
print("d=2, rho=%d, ripple %.1f, Gamma=%d; largest effective Lambda over 4000 diamonds"%(rho,e,G))
def test(phase,vol):
    n=rng.poisson(rho*4*(1+e)); P=rng.random((n,2))*2-1            # coordinates (x0,x1) of the cell
    P=P[rng.random(n)*(1+e)<1+e*np.cos(phase(P[:,0],P[:,1]))]
    u,w=P[:,0]+P[:,1],P[:,0]-P[:,1]; m=0
    for _ in range(4000):
        c=rng.random(2)*.8-.4; a,b=.5*10**(-2*rng.random(2)); u0,w0=c-np.array([a,b])/2
        N=np.sum((u>u0)&(u<u0+a)&(w>w0)&(w<w0+b)); m=max(m,lam(N,rho*vol(u0,w0,a,b)))
    return m
flat=lambda u,w,a,b:a*b/2
def rip(u,w,a,b): # int of 1+e cos((U-W)/2) over the rectangle, dvol=dU dW/2
    f=lambda U,W:4*np.cos((U-W)/2); return a*b/2+e/2*(f(u+a,w+b)-f(u,w+b)-f(u+a,w)+f(u,w))
p2=lambda t,x:x
p1=lambda t,x:G*((x+t)/(G*G*(1+v))-(1+v)*(t-x))/2                  # G(x - v t)
print("M2 frame against rippled volume: %.1f"%test(p2,rip)); print("M1 frame against flat volume:    %.1f"%test(p1,flat))
print("M2 frame against flat volume:    %.1f  (the ripple is visible here)"%test(p2,flat))
G=3;v=np.sqrt(1-1/9); print("M1 frame, Gamma=3, flat volume:  %.1f  (comparable frames: visible)"%test(p1,flat))
