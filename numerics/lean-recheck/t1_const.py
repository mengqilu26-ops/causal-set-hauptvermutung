# exact cases: de Sitter/anti-de Sitter, R x S^n, R x H^n, plane waves, FRW. k and kappa exact or bounded in the stringent direction.
import numpy as np
from numpy.polynomial.legendre import leggauss
X,W=leggauss(60); X01=(X+1)/2; W01=W/2
from math import pi,gamma
def cd(d): n=d-1; return 2*(pi**(n/2)/gamma(n/2+1))*(0.5**d)/d
def Kc(d,k,kap): return 23*4**d*k/kap**2
def r0max(d,k,kap): return min(kap/8/np.sqrt(k), kap/np.sqrt(46*4**d*k))   # rho=1/sqrt k, the largest allowed
def bounds(d,e): return ((1-e)**(d/2)*((1-e)/(1+e))**((d-1)/2),(1+e)**(d/2)*((1+e)/(1-e))**((d-1)/2))
# (a) constant curvature K=+-1: V as a function of tau
def Vconst(d,tau,K):
    h=2*np.tanh(tau/4) if K>0 else 2*np.tan(tau/4)   # tau = 2*int_0^h dt/(1-K t^2/4)
    n=d-1; om=2*pi**(n/2)/gamma(n/2)
    t=h*X01; wt=h*W01; s=0
    for ti,wi in zip(t,wt):
        R=h-ti; r=R*X01; s+=wi*(om*r**(n-1)*(1+K/4*(r*r-ti*ti))**(-d)*R*W01).sum()
    return 2*s
print("check c_d",[cd(d) for d in(2,3,4)],Vconst(4,1e-4,1)/1e-16)
for d in(2,3,4):
  for K in(1,-1):
    out=[]
    for f in(.2,1.):                      # t = normal time of p, kappa<=1; frame e=direction of w (gamma=1 is worst here)
        r=f*r0max(d,1,1); R=Vconst(d,r,K)/(cd(d)*r**d)-1; out.append(R/(Kc(d,1,1)*r*r))
    p=[]
    for w0 in(.1,.2,.2499):
        R=Vconst(d,w0,K)/(cd(d)*w0**d); lo,up=bounds(d,8*w0**2); p.append((R-1)/(up-1) if R>1 else (1-R)/(1-lo))
    print("const curv",d,K,"G2 ratio",out,"prop14 use of bound",p)
