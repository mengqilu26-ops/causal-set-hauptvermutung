"""Geodesics, proper times and the ctypes wrapper. All geodesics below are unit speed, so proper time = parameter."""
import ctypes, numpy as np, os
from numpy.ctypeslib import ndpointer as nd
L = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sprinkle.so'))
D, I, U, Lg = ctypes.c_double, ctypes.c_int, ctypes.c_uint64, ctypes.c_long
A = nd(np.float64, flags='C'); AI = nd(np.int32, flags='C'); AF = nd(np.float32, flags='C')
L.chain.restype = D; L.chain.argtypes = [I, I, D, D, I, A, I, AI, U, A]
L.sprinkle.restype = Lg; L.sprinkle.argtypes = [I, I, D, A, A, D, U, A, Lg, D]
L.dp.restype = None; L.dp.argtypes = [I, I, D, Lg, A, D, I, AI, I, A, AF]
L.chain_in.restype = D; L.chain_in.argtypes = [I, I, D, D, Lg, A, I, A, U]
L.leq.argtypes = [I, I, D, A, A]
CD = {3: np.pi/12, 4: np.pi/24}
R = 0.5                                   # curvature radius; all regions have duration D = 1 = 2R
GEO = {                                   # name: (id, d)
 'flat3': (0, 3), 'dS3': (1, 3), 'RxS2': (2, 3), 'bumpy3': (4, 3),
 'flat4': (0, 4), 'dS4': (1, 4), 'R11xS2': (2, 4), 'planewave4': (3, 4), 'bumpy4': (4, 4)}

def Lam(rho): return 1.5*np.log(rho)
def scale(rho, d): return (6*Lam(rho)/(CD[d]*rho))**(1/d)

def ds_embed(p, d):                       # (eta,x) -> embedding X0..Xd, radius R
    p = np.atleast_2d(p); eta, x = -p[:, 0], p[:, 1:d]
    s = R*R/eta; Xi = R*x/eta[:, None]    # s = X0+Xd ; X0-Xd = (|Xi|^2-R^2)/s
    m = (np.sum(Xi**2, 1)-R*R)/s
    return np.column_stack([(s+m)/2, Xi, (s-m)/2])
def ds_unembed(X, d):
    s = X[:, 0]+X[:, -1]; out = np.zeros((len(X), 5)); out[:, 0] = -R*R/s; out[:, 1:d] = R*X[:, 1:d]/s[:, None]; return out

def om2(x, d): return 1+0.4*np.sin(2*x[0]+x[1]+x[2])*np.cos(3*x[1]-2*x[2]+(x[3] if d == 4 else 0))

def random_geodesic(name, rng, gmax=2.5):
    """Callable gamma(sigma array) -> points, starting direction random with boost up to gmax."""
    gid, d = GEO[name]; g = rng.uniform(1, gmax); b = np.sqrt(g*g-1)
    n = rng.normal(size=d-1); n /= np.linalg.norm(n); x0 = rng.uniform(-.5, .5, d-1)
    if gid == 0:
        a = np.r_[0, x0]; v = np.r_[g, b*n]
        def f(s): s = np.atleast_1d(s); o = np.zeros((len(s), 5)); o[:, :d] = a+s[:, None]*v; return o
    elif gid == 1:
        X0 = np.r_[np.zeros(d), R]; V = np.r_[g, b*n, 0]
        def f(s): s = np.atleast_1d(s)[:, None]/R; return ds_unembed(X0*np.cosh(s)+R*V*np.sinh(s), d)
    elif gid == 2:
        b1, bz = (b, 0) if d == 3 else (b*np.hypot(n[0], n[1]), b*n[2])
        if b1 > 2.4*R: return random_geodesic(name, rng, gmax)   # stay maximizing: angle < 2.4 < pi
        Q = np.linalg.qr(rng.normal(size=(3, 3)))[0]
        def f(s):
            s = np.atleast_1d(s); th = b1*s/R; o = np.zeros((len(s), 5)); o[:, 0] = g*s; o[:, 4] = bz*s
            o[:, 1:4] = np.cos(th)[:, None]*Q[0]+np.sin(th)[:, None]*Q[1]; return o
    elif gid == 3:
        up = rng.uniform(.4, 1.1); x, y = rng.uniform(-.4, .4, 2); vx, vy = rng.uniform(-.6, .6, 2)/up
        def f(s):
            s = np.atleast_1d(s); u = up*s; k = u/R; o = np.zeros((len(s), 5)); o[:, 0] = u
            X = x*np.cos(k)+vx*R*np.sin(k); Y = y*np.cosh(k)+vy*R*np.sinh(k); o[:, 2] = X; o[:, 3] = Y
            m = u > 1e-12
            Ac = ((x*x+X**2)*np.cos(k)-2*x*X)[m]/(R*np.sin(k[m]))+((y*y+Y**2)*np.cosh(k)-2*y*Y)[m]/(R*np.sinh(k[m]))
            o[m, 1] = (s[m]**2/u[m]+Ac)/2; return o
    else:
        from scipy.integrate import solve_ivp
        eta = np.diag([-1.]+[1]*(d-1)); a = np.r_[rng.uniform(-1, 1), x0]; v = np.r_[g, b*n]/np.sqrt(om2(a, d))
        def rhs(s, w):
            x, v = w[:d], w[d:]; A1 = 2*x[0]+x[1]+x[2]; B1 = 3*x[1]-2*x[2]+(x[3] if d == 4 else 0)
            dA = np.array([2, 1, 1, 0.])[:d]; dB = np.array([0, 3, -2, 1.])[:d]
            G = 0.4*(np.cos(A1)*np.cos(B1)*dA-np.sin(A1)*np.sin(B1)*dB)/(2*om2(x, d))      # d ln Omega
            return np.r_[v, -2*(G@v)*v+(v@eta@v)*(eta@G)]
        sol = solve_ivp(rhs, (-.01, 1.01), np.r_[a, v], method='DOP853', rtol=1e-12, atol=1e-13, dense_output=True).sol
        def f(s): s = np.atleast_1d(s); o = np.zeros((len(s), 5)); o[:, :d] = sol(s)[:d].T; return o
    return f

def tau(name, p, Q):
    """Exact Lorentzian distance from p to the rows of Q (not for bumpy)."""
    gid, d = GEO[name]; Q = np.atleast_2d(Q)
    if gid == 0: s = (Q[:, 0]-p[0])**2-np.sum((Q[:, 1:d]-p[1:d])**2, 1); return np.where(Q[:, 0] >= p[0], np.sqrt(np.maximum(s, 0)), 0)
    if gid == 1:
        s = (Q[:, 0]-p[0])**2-np.sum((Q[:, 1:d]-p[1:d])**2, 1); z = np.maximum(s, 0)/(4*Q[:, 0]*p[0])
        return np.where(Q[:, 0] >= p[0], 2*R*np.arcsinh(np.sqrt(z)), 0)
    if gid == 2:
        th = 2*R*np.arcsin(np.minimum(1, np.linalg.norm(Q[:, 1:4]-p[1:4], axis=1)/2))
        s = (Q[:, 0]-p[0])**2-(Q[:, 4]-p[4])**2-th**2; return np.where(Q[:, 0] >= p[0], np.sqrt(np.maximum(s, 0)), 0)
    if gid == 3:
        u = Q[:, 0]-p[0]; k = np.where(u > 0, u, 1)/R; x, y, X, Y = p[2], p[3], Q[:, 2], Q[:, 3]
        Ac = ((x*x+X**2)*np.cos(k)-2*x*X)/(R*np.sin(k))+((y*y+Y**2)*np.cosh(k)-2*y*Y)/(R*np.sinh(k))
        return np.where(u > 0, np.sqrt(np.maximum(u*(2*(Q[:, 1]-p[1])-Ac), 0)), 0)

def diam_thm3(f, s, l0):
    n = int(1/l0); l = 1/n; k = np.arange(n)*l
    t = np.column_stack([k, k+s, k+l-s, k+l]).ravel()
    return f(t), np.arange(2*n, dtype=np.int32), n
def diam_thm7(f, s, l0):
    n = max(1, int(1/l0)); k = np.arange(1, n)/n
    t = np.r_[0, 0, np.column_stack([k-s, k+s]).ravel(), 1, 1]
    i = np.arange(n); return f(t), np.column_stack([i, i+1]).astype(np.int32).ravel(), n
def run_chain(name, rho, dia, st, seed):
    gid, d = GEO[name]; w = np.zeros(len(st)//2)
    return L.chain(gid, d, R, rho, len(dia)//2, np.ascontiguousarray(dia), len(st)//2, np.ascontiguousarray(st), seed, w)
