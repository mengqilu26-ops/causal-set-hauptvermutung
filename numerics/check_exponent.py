"""Numerical checks for exponent.tex (sanity checks, not a proof).
A. Lower-bound family: Omega^d = 1+psi, psi(x) = kappa l^2 chi(x/l), int chi = 0, static.
   sup over intervals of |V2-V1| / (kappa l^2 sqrt(V1 l^d)) must stay bounded as l -> 0.
B. The same family in 2D satisfies (G2): sup |V/(c tau^2)-1|/r^2 bounded as l -> 0.
C. A real sprinkling: Lambda needed by the same points for g1 and for g2, and the gap in tau.
D. Upper bound, anchors: (tau - sum tau(z_i,z_{i+1})) / (n s^2/l) bounded (flat, d=2,3,4).
"""
import numpy as np
from scipy.optimize import minimize
from math import gamma, pi
rng = np.random.default_rng(3)

def chi_factory(k):
    """radial chi on R^k, support |x|<1, chi(0)=1, integral 0"""
    b = lambda r: np.where(r < 1, (1-np.minimum(r, 1)**2)**4, 0.)
    r = (np.arange(20000)+.5)/20000
    I0 = np.sum(b(r)*r**(k-1)); I1 = np.sum(b(r)*r**(k+1))
    a = I0/I1
    return lambda r: b(r)*(1-a*r**2)

def c(d):   # volume of unit-proper-time diamond
    return 2*pi**((d-1)/2)/gamma((d+1)/2)/d*2.**(-d)

print("A. sup |V2-V1| / (kappa l^2 sqrt(V1 l^d)), 6000 intervals incl. nearly null and small")
for d in (2, 3, 4):
    k = d-1; chi = chi_factory(k)
    m = {1: 4000, 2: 120, 3: 36}[k]
    g = (np.arange(m)+.5)/m*2-1
    G = np.stack(np.meshgrid(*[g]*k, indexing='ij'), -1).reshape(-1, k)
    G = G[(G**2).sum(1) < 1]; w = (2/m)**k; ch = chi(np.sqrt((G**2).sum(1)))
    ch -= ch.mean()
    row = []
    for l in (.2, .1, .05, .025, .0125):
        best = 0
        for i in range(6000):
            tau = 10**rng.uniform(np.log10(l)-1.5, 0)
            L = tau*10**rng.uniform(0, 2) if i % 2 else tau      # height
            if L > 1: L = 1.
            tau = min(tau, L)
            n = rng.normal(size=k); n /= np.linalg.norm(n)
            D = n*np.sqrt(max(L*L-tau*tau, 0))
            mid = rng.normal(size=k)*l*10**rng.uniform(-1, .5) + D*rng.uniform(-.5, .5)
            P, Q = mid-D/2, mid+D/2; X = l*G
            T = np.maximum(0, L-np.linalg.norm(X-P, axis=1)-np.linalg.norm(X-Q, axis=1))
            best = max(best, abs((ch*T).sum()*w*l**k)/np.sqrt(c(d)*tau**d*l**d))
        row.append(best)
    print("  d=%d  l=.2...0125:" % d, *["%.4f" % z for z in row])

xg, wg = np.polynomial.legendre.leggauss(64); sg = (xg+1)/2
chi1 = chi_factory(1); kap = 1.
def W(x, l): return 1+kap*l*l*chi1(np.abs(x)/l)
def vol(u0, v0, u1, v1, l):
    U = u0+(u1-u0)*sg; V = v0+(v1-v0)*sg
    return (u1-u0)*(v1-v0)/8*np.einsum('i,j,ij', wg, wg, W((V[None]-U[:, None])/2, l))
kk = np.arange(10); BB = np.array([sg*(1-sg)*sg**j for j in kk]); dB = np.array([(j+1)*sg**j-(j+2)*sg**(j+1) for j in kk])
def tau2(u0, v0, u1, v1, l):
    def neg(cf):
        df = 1+cf@dB
        if df.min() <= 0: return 10.
        U = u0+(u1-u0)*sg; V = v0+(v1-v0)*(sg+cf@BB)
        return -.5*np.sum(wg*np.sqrt(W((V-U)/2, l)*df))
    return np.sqrt((u1-u0)*(v1-v0))*-minimize(neg, np.zeros(10), method='BFGS', options=dict(gtol=1e-10)).fun
print("B. sup |V/(tau^2/2)-1|/r^2 for g2 in 2D, r from l/10 to 3l, 200 pairs each")
for l in (.2, .1, .05, .025):
    b = 0
    for _ in range(200):
        r = l*10**rng.uniform(-1, .5); e = 10**rng.uniform(-2, 0)
        t0 = 0; x0 = rng.uniform(-1.2, 1.2)*l; dx = rng.choice([-1, 1])*r*np.sqrt(1-e*e)
        x0 -= dx/2; a = (t0-x0, t0+x0, r-x0-dx, r+x0+dx)
        b = max(b, abs(vol(*a, l)/(tau2(*a, l)**2/2)-1)/r**2)
    print("  l=%.4f  %.4f" % (l, b))

print("C. sprinkling of the flat diamond (tau=2,d=2); kappa l^3 = 3 sqrt(log rho/rho)")
for rho in (1000, 10000, 100000):
    l = (3*np.sqrt(np.log(rho)/rho))**(1/3)
    N = rng.poisson(rho*2); u, v = rng.uniform(-1, 1, (2, N))
    L1 = L2 = 0
    for i in range(6000):
        uv = np.sort(rng.uniform(-1, 1, (2, 2)), axis=1)
        if i % 2:                    # diamonds centred on the tube
            h = 10**rng.uniform(np.log10(l)-1, 0)/2; t = rng.uniform(-1+h, 1-h); uv = np.array([[t-h, t+h]]*2)
        (a, b), (p, q) = uv
        n = np.sum((u >= a) & (u <= b) & (v >= p) & (v <= q))
        for j in (0, 1):
            m = rho*(b-a)*(q-p)/2
            if j:                    # exact: V2-V1 = int psi T dx
                x = l*np.linspace(-1, 1, 801); ps = kap*l*l*chi1(np.abs(x)/l)
                T = np.maximum(0, np.minimum(b+x, q-x)-np.maximum(a+x, p-x))
                m += rho*np.sum(ps*T)*(x[1]-x[0])
            D = abs(n-m); val = ((-np.sqrt(m)+np.sqrt(m+4*D))/2)**2
            if j: L2 = max(L2, val)
            else: L1 = max(L1, val)
    print("  rho=%6d l=%.3f log rho=%.1f  Lambda(g1)=%.1f  Lambda(g2)=%.1f  tau2-tau1 on axis=%.4f  /(log rho/rho)^(1/3)=%.3f"
          % (rho, l, np.log(rho), L1, L2, 2*(np.sqrt(1+kap*l*l)-1), 2*(np.sqrt(1+kap*l*l)-1)/(np.log(rho)/rho)**(1/3)))

print("D. anchor loss / (n s^2/l), random anchors in s-diamonds around a straight line of length 1")
for d in (2, 3, 4):
    row = []
    for n, s in ((10, .01), (30, .002), (100, .0005), (300, .0001)):
        l = 1/n; z = np.zeros((n+1, d)); z[:, 0] = np.arange(n+1)*l
        for i in range(1, n):
            while 1:
                w = rng.uniform(-s/2, s/2, d)
                if abs(w[0])+np.linalg.norm(w[1:]) <= s/2: break
            z[i] += w
        D = np.diff(z, axis=0)
        row.append((1-np.sqrt(D[:, 0]**2-(D[:, 1:]**2).sum(1)).sum())/(n*s*s/l))
    print("  d=%d" % d, *["%.3f" % z for z in row])

print("E. bias cancellation: kappa_i = V/(tau^2/2)-1 for Omega^2 = 1+a sin(2t+x)cos(3x), a=.4 and a=.4+eps.")
print("   sup |kappa_1-kappa_2|/(eps r^2), 80 pairs with bounded boost")
def two(a4, a):
    F = lambda U, V: 1+a*np.sin(U+V+(V-U)/2)*np.cos(1.5*(V-U))
    u0, v0, u1, v1 = a4; U = u0+(u1-u0)*sg; V = v0+(v1-v0)*sg
    vl = (u1-u0)*(v1-v0)/8*np.einsum('i,j,ij', wg, wg, F(U[:, None], V[None]))
    def neg(cf):
        df = 1+cf@dB
        return 10. if df.min() <= 0 else -.5*np.sum(wg*np.sqrt(F(U, v0+(v1-v0)*(sg+cf@BB))*df))
    t = np.sqrt((u1-u0)*(v1-v0))*-minimize(neg, np.zeros(10), method='BFGS', options=dict(gtol=1e-11)).fun
    return vl/(t*t/2)-1
for eps in (.1, .01):
    row = []
    for r in (.4, .2, .1):
        b = 0
        for _ in range(80):
            u, v = rng.uniform(-1, 1, 2); du, dv = r*rng.uniform(.5, 1.5, 2); a4 = (u, v, u+du, v+dv)
            b = max(b, abs(two(a4, .4)-two(a4, .4+eps))/eps/r**2)
        row.append(b)
    print("  eps=%.2f  r=.4,.2,.1:" % eps, *["%.3f" % z for z in row])
