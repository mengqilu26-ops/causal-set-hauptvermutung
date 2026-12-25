"""Known-embedding chains exactly as in the proofs. T uses only counts; target proper time is 1 (= D).
usage: chains.py geometry rho nruns [first run]"""
import sys, zlib, numpy as np
from geo import *
name, rho, nr = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); k0 = int(sys.argv[4]) if len(sys.argv) > 4 else 0; gid, d = GEO[name]
s = scale(rho, d); out = []
for k in range(k0, k0+nr):
    seed = zlib.crc32(f'{name}|{rho:g}|{k}'.encode()); f = random_geodesic(name, np.random.default_rng(seed))
    a, i, n3 = diam_thm3(f, s, s**.5); t3 = run_chain(name, rho, a, i, seed+1)
    a, i, n7 = diam_thm7(f, s, s**(.5 if d == 4 else 3/7)); t7 = run_chain(name, rho, a, i, seed+2)
    out.append(f'{name},{d},{rho:g},{s:.6g},{k},{seed},{n3},{t3:.9f},{n7},{t7:.9f}')
print('\n'.join(out), flush=True)
