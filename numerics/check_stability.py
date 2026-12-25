"""Sanity checks for stability.tex (inputs and examples, not the theorems as a whole)."""
import numpy as np
rng = np.random.default_rng(1)

# --- 1. Null layer: volume of {q in J+(0), V(0,q) <= v, height <= 1} ~ v^(2/d) (times log for d=2)
print("1. null layer: volume / predicted scale (should stay bounded)")
c = {2: 1/2, 3: np.pi/12, 4: np.pi/24}
for d in (2, 3, 4):
    N = 4_000_000
    t = rng.random(N)
    x = rng.random((N, d-1))*2-1
    r2 = (x**2).sum(1)
    tau2 = t*t-r2
    ok = tau2 >= 0
    V = c[d]*np.where(ok, tau2, 0)**(d/2)
    row = []
    for v in (1e-2, 1e-3, 1e-4):
        vol = (ok & (V <= v)).mean()*2**(d-1)
        row.append(vol/(v**(2/d)*(1+np.log(1/v) if d == 2 else 1)))
    print(f"   d={d}:", " ".join(f"{a:.3f}" for a in row))

# --- d=2, metric -(1+w psi(x))^2 dt^2 + dx^2 up to a conformal factor making volume = dt dx.
# Order is exact: p<=q iff t_q - t_p >= |S(x_q)-S(x_p)|, S' = 1/(1+w psi).
grid = np.linspace(-1, 1, 4001)
psi = np.where(abs(grid) < .8, np.exp(1-1/np.maximum(1-(grid/.8)**2, 1e-12)), 0)
def S(x, w):
    f = 1/(1+w*psi)
    F = np.concatenate([[0], np.cumsum((f[1:]+f[:-1])/2*np.diff(grid))])
    return np.interp(x, grid, F)
def order(t, x, w):
    s = S(x, w)
    return (t[None]-t[:, None]) >= abs(s[None]-s[:, None])      # [i,j] : i<=j

n = 3000
t, x = rng.random(n)*2-1, rng.random(n)*2-1
O0 = order(t, x, 0)

print("2. cone perturbation w: max and mean share of wrong relations per element, over w")
for w in (.02, .05, .1, .2):
    D = O0 ^ order(t, x, w)
    deg = (D.sum(0)+D.sum(1))/n
    print(f"   w={w}: max/w={deg.max()/w:.3f}  mean/w={deg.mean()/w:.3f}")

print("3. Lemma 1, deterministic part: |N1-N2| <= Delta(c)+Delta(c'), all pairs, arbitrary second embedding")
for name, (t2, x2, w) in {"w=0.1": (t, x, .1), "points moved by 0.05": (t+.05*rng.normal(size=n), np.clip(x+.05*rng.normal(size=n), -1, 1), 0),
                          "300 elements relocated": (np.where(np.arange(n) < 300, rng.random(n)*2-1, t), x, 0)}.items():
    O2 = order(t2, x2, w)
    D = O0 ^ O2
    deg = (D | D.T).sum(1)
    A, B = O0.astype(np.float32), O2.astype(np.float32)
    N1, N2 = (A@A)*A, (B@B)*B
    slack = deg[:, None]+deg[None]-abs(N1-N2)
    print(f"   {name}: smallest slack {slack.min():.0f} (must be >= 0), max |N1-N2|/n = {abs(N1-N2).max()/n:.3f}, max degree/n = {deg.max()/n:.3f}")

print("4. random flips: disagreements of candidate w with the noisy relation, minus those of the truth w=0")
off = ~np.eye(n, dtype=bool)
for p in (.1, .3, .45, .5):
    R = O0 ^ ((rng.random((n, n)) < p) & off)
    base = (R ^ O0).sum()
    ws = (-.1, -.03, -.01, -.003, .003, .01, .03, .1)
    print(f"   p={p}: "+" ".join(f"w={w}:{int((R ^ order(t, x, w)).sum()-base):+d}" for w in ws))
