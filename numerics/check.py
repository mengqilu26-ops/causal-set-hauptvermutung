"""Numerical sanity checks for the proof (2D curved test metric, not a proof).

g = Omega(t,x)^2 (-dt^2 + dx^2),  Omega^2 = 1 + 0.4 sin(2t + x) cos(3x)
(no symmetry, non-constant curvature).
A. Diamond volume law (G2): sup |V/(tau^2/2) - 1| / r^2 stays bounded, also for
   nearly null pairs (tau << r), where naive estimates fail.
B. Uniform faithfulness: smallest Lambda with |N - rho V| <= sqrt(Lambda rho V) + Lambda
   over sampled intervals of a Poisson sprinkling, compared with log(rho).
"""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(1)
W = lambda t, x: 1 + 0.4*np.sin(2*t + x)*np.cos(3*x)          # Omega^2
xg, wg = np.polynomial.legendre.leggauss(40)

def vol(p, q):
    """Volume of J(p,q): integral of Omega^2 dt dx = Omega^2 du dv / 2."""
    u0, v0, u1, v1 = p[0]-p[1], p[0]+p[1], q[0]-q[1], q[0]+q[1]
    U = u0 + (u1-u0)*(xg+1)/2; V = v0 + (v1-v0)*(xg+1)/2
    UU, VV = np.meshgrid(U, V, indexing='ij')
    return (u1-u0)*(v1-v0)/8 * np.einsum('i,j,ij', wg, wg, W((UU+VV)/2, (VV-UU)/2))

def tau(p, q, n=8):
    """Longest curve. In null coordinates write v as a function of u, both rescaled to
    [0,1]; length = sqrt(du dv) * int sqrt(W f') ds, f = s + s(1-s)*polynomial."""
    u0, v0, u1, v1 = p[0]-p[1], p[0]+p[1], q[0]-q[1], q[0]+q[1]
    s = (xg+1)/2; k = np.arange(n)
    B = np.array([s*(1-s)*s**j for j in k])
    dB = np.array([(j+1)*s**j - (j+2)*s**(j+1) for j in k])
    def neg(c):
        f = s + c@B; df = 1 + c@dB
        if df.min() <= 0: return 10.
        U = u0+(u1-u0)*s; V = v0+(v1-v0)*f
        return -0.5*np.sum(wg*np.sqrt(W((U+V)/2, (V-U)/2)*df))
    r = minimize(neg, np.zeros(n), method='BFGS', options=dict(gtol=1e-10))
    return np.sqrt((u1-u0)*(v1-v0))*-r.fun

print("A. sup over 60 random pairs of |V/(tau^2/2)-1|/r^2")
print("   r \\ tau/r ", *["%8.3g" % b for b in (1, .3, .1, .03, .01)])
for r in (.4, .2, .1, .05):
    row = []
    for b in (1, .3, .1, .03, .01):
        m = 0
        for _ in range(60):
            p = rng.uniform(-1, 1, 2); q = p + r*np.array([1, rng.choice([-1, 1])*np.sqrt(1-b*b)])
            m = max(m, abs(vol(p, q)/(tau(p, q)**2/2)-1)/r**2)
        row.append(m)
    print("   %5.2f      " % r, *["%8.4f" % z for z in row])

print("B. faithfulness of sprinklings into the diamond J((-1,0),(1,0))")
P, Q = np.array([-1., 0]), np.array([1., 0])
for rho in (300, 1000, 3000, 10000, 30000):
    out = []
    for _ in range(5):
        k = rng.poisson(1.4*rho*4)
        t, x = rng.uniform(-1, 1, (2, k))
        ok = (rng.uniform(0, 1.4, k) < W(t, x)) & (abs(t)+abs(x) <= 1)
        t, x = t[ok], x[ok]; L = 0
        # half the pairs uniform, half close together or nearly null
        for i in range(4000):
            uv = np.sort(rng.uniform(-1, 1, (2, 2)), axis=1)
            if i % 2:
                e = 10**rng.uniform(-3, 0, 2)
                uv[:, 1] = np.minimum(1, uv[:, 0] + e*(1-uv[:, 0]))
            (ua, ub), (va, vb) = uv
            p, q = ((ua+va)/2, (va-ua)/2), ((ub+vb)/2, (vb-ub)/2)
            N = np.sum((t-x >= ua) & (t-x <= ub) & (t+x >= va) & (t+x <= vb))
            m = rho*vol(p, q); D = abs(N-m)
            # solve sqrt(L m)+L = D
            L = max(L, ((-np.sqrt(m)+np.sqrt(m+4*D))/2)**2)
        out.append(L)
    print("   rho=%6d  Lambda needed (max of 5 runs) %.2f   log rho %.2f" % (rho, max(out), np.log(rho)))
