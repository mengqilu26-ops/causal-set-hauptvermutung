import numpy as np
from conf2d import *
rng=np.random.default_rng(1)
P=Phi(rng.normal(size=4)*.2,rng.normal(size=4),rng.normal(size=4),rng.uniform(0,6,4))
# exp-map differential vs Jacobi ODE; sign of K checked by this
rap=.3; zu,zv=.7,.4
D=jac(P,zu,zv,rap)
f=lambda z0,z1: rays(P,np.array([z0-z1]),np.array([z0+z1]),rap,200)[:,0]
z0,z1=(zu+zv)/2,(zv-zu)/2; h=1e-5; y=f(z0,z1)
cols=[]
for d0,d1 in((1,0),(0,1)):
    dy=(f(z0+h*d0,z1+h*d1)-f(z0-h*d0,z1-h*d1))/(2*h)
    cu=dy[0]/np.exp(y[2]); cv=dy[1]/np.exp(y[3]); cols.append([(cu+cv)/2,(cv-cu)/2])
print("D by ODE\n",D,"\nD by finite differences of exp\n",np.array(cols).T)
# rho-step refinement of tau and V
U=np.array([.3,.02,.3]);V=np.array([.25,1e-6,1e-5])
for n in(12,24,96):
    zu,zv=shoot(P,U,V,rap,n); print(n,zu*zv,vol(P,U,V))
