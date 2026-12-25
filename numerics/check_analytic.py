"""Lemma 2 of notes/analytic.tex for polynomials p of degree n: largest p(0) if |p(R)| <= |R|^(-a) for 1/n <= |R| <= 1.
Two-sided data should give n^a, one-sided data (1/n <= R <= 1) exponential growth, one-sided data from 1/n^2 give n^(2a)."""
import numpy as np
from numpy.polynomial import chebyshev as Ch
from scipy.optimize import linprog
def best(n,a,r,two):
    t=np.cos(np.linspace(0,np.pi,30*n)); x=(1+r)/2+(1-r)/2*t
    if two: x=np.concatenate([x,-x]); y=x; z=0.
    else: y=(x-(1+r)/2)/((1-r)/2); z=-(1+r)/(1-r)
    A=Ch.chebvander(y,n)*(np.abs(x)**a)[:,None]
    s=linprog(-Ch.chebvander(np.array([z]),n)[0],A_ub=np.vstack([A,-A]),b_ub=np.ones(2*len(x)),bounds=(None,None),method='highs')
    return -s.fun
for d in (2,3,4):
    a=d/2
    for n in (8,16,32,48):
        print(f"d={d} n={n:3d}  two-sided /n^a = {best(n,a,1/n,True)/n**a:7.3f}   one-sided from 1/n^2, /n^(2a) = {best(n,a,1/n**2,False)/n**(2*a):7.3f}   one-sided from 1/n: {best(n,a,1/n,False):.2e}")
