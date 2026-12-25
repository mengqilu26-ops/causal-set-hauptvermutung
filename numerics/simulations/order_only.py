"""Order-and-number-only reconstruction (no coordinates used by the estimator).
Region J(p,q) of proper time 1, sprinkled with mean N elements; 16 sources (bottom element + 15 random in the
lower half), all targets. Step scale ell = a*sqrt((log rho/rho)^(1/d)). usage: order_only.py geometry N seed"""
import sys, zlib, time, numpy as np
from geo import *
name, N, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); gid, d = GEO[name]
seed = zlib.crc32(f'B|{name}|{N}|{k}'.encode()); rng = np.random.default_rng(seed)
p = np.zeros(5); q = np.zeros(5)
if gid == 1: p[0] = -R*np.exp(1); q[0] = -R*np.exp(-1)          # comoving, proper time 1 = 2R
elif gid == 2: p[0] = -.5; q[0] = .5; p[1] = q[1] = 1
elif gid == 3: q[:2] = 1/np.sqrt(2)                                  # u=v: at rest
else: p[0] = -.5; q[0] = .5
buf = np.zeros((int(1.2*N)+2000, 5))
def spr(rho, sd): return L.sprinkle(gid, d, R, p, q, rho, sd, buf, len(buf), 0.3 if gid == 3 else -1)
V = CD[d]
if gid: # volume of the curved diamond, measured once with 10 pilot sprinklings of N points
    pil = [spr(N/CD[d]*.8, 7000+j) for j in range(10)]; V = np.mean(pil)/(N/CD[d]*.8)
rho = N/V; n = spr(rho, seed); X = buf[:n].copy()
tm = X[:, 0]+(X[:, 1] if gid == 3 else 0); X = X[np.argsort(tm)]; X = np.vstack([p, X, q]); n = len(X)
low = np.flatnonzero((np.arange(n) > 0) & (np.arange(n) < n//2)); src = np.r_[0, np.sort(rng.choice(low, 15, False))].astype(np.int32)
as_ = np.array([.5, .75, 1.]); x = (np.log(rho)/rho)**(1/d); ell = as_*np.sqrt(x)
T = np.zeros((16, 3, n), np.float32); t0 = time.time(); L.dp(gid, d, R, n, np.ascontiguousarray(X), rho, 16, src, 3, ell, T); t0 = time.time()-t0
tr = np.array([tau(name, X[i], X) for i in src])
for e in range(3):
    E = T[:, e]-tr; ok = np.isfinite(E); mac = ok & (tr >= .5)
    print(f'{name},{d},{N},{rho:.6g},{x:.6g},{k},{seed},{n},{as_[e]},{ok.sum()},{np.abs(E[ok]).max():.5f},{np.sqrt((E[ok]**2).mean()):.5f},'
          f'{mac.sum()},{np.abs(E[mac]).max():.5f},{np.sqrt((E[mac]**2).mean()):.5f},{E[mac].mean():.5f},{E[ok].max():.5f},{E[ok].min():.5f},{t0:.1f}', flush=True)
