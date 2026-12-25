"""Stress test of the diamond volume estimate (G2) in d = 3, 4 for strongly boosted pairs.

Metric g = Omega^2 eta with Omega = exp(0.3 sin(k.x)), k generic. Null cones are flat, so
V(p,q) = integral of Omega^d over the flat diamond (Gauss quadrature); tau is found by
maximising length over polynomial paths in the rest frame of the pair. For d >= 3 this metric
has Ric(w,w) != 0 for null w, so the boost growth of curvature is really tested.
Prints sup |V/(c_d tau^d)-1| divided by r^2 (should stay bounded) and by tau^2 (should blow up).
"""
import math
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(2)
A = 0.3
gx, gw = np.polynomial.legendre.leggauss(12); gx = (gx+1)/2; gw = gw/2
tx, tw = np.polynomial.legendre.leggauss(16); tx = (tx+1)/2; tw = tw/2

def nodes(d):
    """Quadrature nodes/weights on the unit-proper-time flat diamond centred at 0."""
    if d == 3:
        a = np.arange(16)*2*np.pi/16; S = np.c_[np.cos(a), np.sin(a)]; sw = np.full(16, 2*np.pi/16)
    else:
        c, cw = np.polynomial.legendre.leggauss(8); a = np.arange(16)*2*np.pi/16
        S = np.array([[math.sqrt(1-z*z)*math.cos(b), math.sqrt(1-z*z)*math.sin(b), z] for z in c for b in a])
        sw = np.repeat(cw, 16)*2*np.pi/16
    P, Wt = [], []
    for sgn in (1, -1):
        for t, w1 in zip(gx/2, gw/2):
            R = .5-t
            for u, w2 in zip(gx*R, gw*R):
                P.append(np.c_[np.full(len(S), sgn*t), u*S]); Wt.append(w1*w2*u**(d-2)*sw)
    return np.vstack(P), np.hstack(Wt)
Q = {d: nodes(d) for d in (3, 4)}
cd = {3: math.pi/12, 4: math.pi/24}
for d in Q: assert abs(Q[d][1].sum()-cd[d]) < 1e-12

def ratio(d, r, b, k, x0, n):
    """V/(c_d tau^d) for a pair of height r, flat proper time b*r, centred at x0, direction n."""
    T = b*r; g = 1/b; v = math.sqrt(1-b*b)
    L = np.eye(d); L[0, 0] = g; L[0, 1:] = g*v*n; L[1:, 0] = g*v*n; L[1:, 1:] += (g-1)*np.outer(n, n)
    kr = L.T@k*T; ph = k@x0                       # k.x = ph + kr.z,  z in unit rest-frame diamond
    P, Wt = Q[d]
    V = np.sum(Wt*np.exp(A*d*np.sin(ph+P@kr)))
    m = 5
    B = np.array([tx*(1-tx)*tx**j for j in range(m)]); dB = np.array([(j+1)*tx**j-(j+2)*tx**(j+1) for j in range(m)])
    def neg(c):
        c = c.reshape(d-1, m); y = c@B; dy = c@dB; q = 1-(dy**2).sum(0)
        if q.min() <= 0: return 10., np.zeros(c.size)
        s = ph+kr[0]*(tx-.5)+kr[1:]@y; O = np.exp(A*np.sin(s)); q = np.sqrt(q)
        G = np.einsum('t,it,jt->ij', tw*O*A*np.cos(s)*q, kr[1:, None]*np.ones_like(y), B)-np.einsum('t,it,jt->ij', tw*O/q, dy, dB)
        return -np.sum(tw*O*q), -G.ravel()
    t = -minimize(neg, np.zeros((d-1)*m), jac=True, method='BFGS', options=dict(gtol=1e-12)).fun
    return V/(cd[d]*t**d)

for d in (3, 4):
    print("d =", d)
    print("     r  tau/r   err/r^2   err/tau^2")
    for r in (.4, .1):
        for b in (1, .3, .1, .03, .01, .003):
            e = 0
            for _ in range(80):
                k = rng.normal(size=d); k *= 2/np.linalg.norm(k); n = rng.normal(size=d-1); n /= np.linalg.norm(n)
                e = max(e, abs(ratio(d, r, b, k, rng.uniform(-2, 2, d), n)-1))
            print("  %5.2f %6.3f %8.4f %12.4g" % (r, b, e/r**2, e/(b*r)**2))
