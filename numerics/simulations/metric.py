"""Theorem 8: recover the inverse metric at c* from volume times to d(d+1)/2 elements, in ONE stored sprinkling.
Coordinates are the first d proper times; the eikonal equations g^-1(dP_b,dP_b)=-1 are solved for the d(d+1)/2 components.
usage: metric.py geometry N seed"""
import sys, zlib, time, numpy as np
from geo import *
name, N, k = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); gid, d = GEO[name]
seed = zlib.crc32(f'C|{name}|{N:g}|{k}'.encode()); rng = np.random.default_rng(seed)
if d == 3: vel = np.array([[0, 0]]+[[.6*np.cos(a), .6*np.sin(a)] for a in 2*np.pi*np.array([0, 2, 1, 3, 4])/5])
else: e = np.eye(3); vel = .6*np.array([0*e[0], e[0], e[1], e[2], -e[0], -e[1], -e[2], (e[0]+e[1])/2**.5, (e[1]+e[2])/2**.5, (e[2]+e[0])/2**.5])
om = np.column_stack([np.ones(len(vel)), vel]); om /= np.sqrt(1-np.sum(vel**2, 1))[:, None]      # unit timelike
eta = np.diag([-1.]+[1]*(d-1)); r2, r3 = .5, .05
def exp0(v):                              # exponential map at c* (orthonormal frame components)
    v = np.atleast_2d(v); o = np.zeros((len(v), 5))
    if gid == 0: o[:, :d] = v
    elif gid == 1:
        q = -np.einsum('ij,jk,ik->i', v, eta, v); t = np.sqrt(np.abs(q))/R; X0 = np.r_[np.zeros(d), R]
        c = np.where(q > 0, np.cosh(t), np.cos(t)); s = np.where(t > 1e-12, np.where(q > 0, np.sinh(t), np.sin(t))/np.where(t > 0, t, 1), 1)
        o = ds_unembed(X0*c[:, None]+s[:, None]*np.column_stack([v, np.zeros(len(v))]), d)
    else:
        r = np.hypot(v[:, 1], v[:, 2])/R; s = np.where(r > 1e-12, np.sin(r)/np.where(r > 0, r, 1), 1)/R
        o[:, 0] = v[:, 0]; o[:, 1] = np.cos(r); o[:, 2] = s*v[:, 1]; o[:, 3] = s*v[:, 2]
        if d == 4: o[:, 4] = v[:, 3]
    return o
def geod(p, q, t):                        # unit-parameter points on the geodesic p->q
    t = np.atleast_1d(t)[:, None]
    if gid == 0: return p+t*(q-p)
    if gid == 1:
        X, Y = ds_embed(p, d), ds_embed(q, d); T = tau(name, p, q)[0]/R; return ds_unembed((X*np.sinh((1-t)*T)+Y*np.sinh(t*T))/np.sinh(T), d)
    th = 2*np.arcsin(np.linalg.norm(q[1:4]-p[1:4])/2); o = p+t*(q-p)
    if th > 1e-9: o[:, 1:4] = (np.sin((1-t)*th)*p[1:4]+np.sin(t*th)*q[1:4])/np.sin(th)
    return o
e0 = np.eye(d)[0]; Pp, Qq = exp0(-1.02*e0)[0], exp0(.12*e0)[0]; land = exp0(-r2*om); cs = exp0(np.zeros(d))[0]
def spr(rho, sd, cap):
    b = np.zeros((int(cap), 5)); n = L.sprinkle(gid, d, R, Pp.copy(), Qq.copy(), rho, sd, b, len(b), -1); return b[:n]
V = CD[d]*1.14**d
if gid: V = np.mean([len(spr(2e5/V, 900+j, 1e6)) for j in range(10)])/(2e5/V)
rho = N/V; X = np.ascontiguousarray(spr(rho, seed, 1.02*N+5000)); n = len(X); s = scale(rho, d); t0 = time.time()
M = 60 if d == 3 else 100
y = rng.normal(size=(M, d)); y *= (r3*rng.uniform(size=M)**(1/d)/np.linalg.norm(y, axis=1))[:, None]; C = np.vstack([cs, exp0(y)])
# replace by the nearest actual elements; landmarks likewise (random element of a small diamond around the target)
def snap(p):
    c = (6*Lam(rho)/(CD[d]*rho))**(1/d)
    if gid == 2: D = np.sum((X-p)**2*[1, R*R, R*R, R*R, 1], 1)
    else: D = np.sum((X-p)**2, 1)
    return X[np.argmin(D)].copy()
sub = X[tau(name, exp0(-.35*e0)[0], X) > 0]; Xall = X; X = sub
C = np.array([snap(c) for c in C]); X = Xall; land = np.array([snap(a) for a in land])
nb = len(land); T = np.zeros((M+1, nb)); E = np.zeros_like(T); l0 = s**(.5 if d == 4 else 3/7); steps = 0
for b in range(nb):
    E[:, b] = tau(name, land[b], C); assert E[:, b].min() > .1
    Y = np.ascontiguousarray(X[tau(name, land[b], X) > 0])          # only the future of the landmark matters
    for i in range(M+1):
        m = max(1, int(E[i, b]/l0)) if E[i, b] >= 4*s else 1; j = np.arange(1, m)/m; h = s/E[i, b]
        t = np.r_[0, 0, np.column_stack([j-h, j+h]).ravel(), 1, 1]; D = np.ascontiguousarray(geod(land[b], C[i], t)); D[0] = D[1] = land[b]; D[-1] = D[-2] = C[i]
        T[i, b] = L.chain_in(gid, d, R, rho, len(Y), Y, len(D)//2, D, seed+b*1000+i); steps += m
def metric(P):
    P = P-P[0]; iu = np.triu_indices(d); A = np.column_stack([np.ones(M+1), P[:, :d], P[:, :d][:, iu[0]]*P[:, :d][:, iu[1]]])
    co = np.linalg.lstsq(A, P[:, d:], rcond=None)[0][1:d+1].T; Lb = np.vstack([np.eye(d), co])      # dP_b in the basis dP_1..dP_d
    S = np.array([[v[i]*v[j]*(1 if i == j else 2) for i, j in zip(*iu)] for v in Lb]); g = np.linalg.solve(S, -np.ones(nb))
    G = np.zeros((d, d)); G[iu] = g; return np.triu(G)+np.triu(G, 1).T
# exact inverse metric in these coordinates at c*'s element: inner products of the unit gradients
def grads():
    U = np.zeros((nb, d+2)); 
    for b in range(nb):
        g = geod(land[b], C[0], np.array([1-1e-4, 1.])); 
        if gid == 0: u = g[1, :d]-g[0, :d]; U[b, :d] = u/np.sqrt(-(u@eta@u)); 
        elif gid == 1:
            A = ds_embed(g, d); th = E[0, b]*1e-4/R; u = (A[1]*np.cosh(th)-A[0])/np.sinh(th)/R; U[b, :d+1] = u
        else:
            th = 2*np.arcsin(np.linalg.norm(C[0][1:4]-land[b][1:4])/2); p, q = land[b][1:4], C[0][1:4]
            w = (q*np.cos(th)-p)/np.sin(th)*th*R; dt = C[0][0]-land[b][0]; dz = C[0][4]-land[b][4]; U[b, 0] = dt/E[0, b]; U[b, 1:4] = w/E[0, b]; U[b, 4] = dz/E[0, b]
    H = np.eye(d+2); H[0, 0] = -1; return U@H@U.T
Gt = grads()[:d, :d]; Ge, Gx = metric(T), metric(E); nr = np.linalg.norm
dt = T-E
print(f'{name},{d},{n},{rho:.6g},{s:.6g},{k},{seed},{steps/(nb*(M+1)):.2f},{np.sqrt((dt**2).mean()):.6f},{np.abs(dt).max():.6f},{nr(Ge-Gt)/nr(Gt):.6f},{nr(Gx-Gt)/nr(Gt):.6f},{time.time()-t0:.1f}', flush=True)
