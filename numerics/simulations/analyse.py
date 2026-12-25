"""Fits and figure from data/*.csv. Writes results.txt (stdout), errors.png.
Exponents: least squares of log(error) on log(scale), 95% intervals from resampling runs."""
import os, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
H = os.path.dirname(os.path.abspath(__file__)); rng = np.random.default_rng(0)
rd = lambda f: [l.strip().split(',') for l in open(os.path.join(H, 'data', f)) if l.strip() and not l.startswith('geometry')]
sl = lambda x, y: np.polyfit(np.log(x), np.log(y), 1)[0]
A = rd('chains.csv'); B = rd('order_only.csv'); C = rd('metric.csv')
fig, ax = plt.subplots(2, 2, figsize=(10, 8.2), facecolor='#fcfcfb'); col = ('#257de0', '#f47230', '#00b894', '#f2a600')
def boot(D, x, stat, n=400): return np.percentile([sl(x, [stat(d[rng.integers(0, len(d), len(d))]) for d in D]) for _ in range(n)], [2.5, 97.5])
rms = lambda e: np.sqrt(np.mean(e**2))
print('CHAINS. rms |T - tau| (tau = D = 1); exponent in s; largest single error / bound 13 sqrt(s)')
for g in dict.fromkeys(a[0] for a in A):
    Z = [a for a in A if a[0] == g]; d = int(Z[0][1]); rs = sorted({float(a[2]) for a in Z}); s = np.array([next(float(a[3]) for a in Z if float(a[2]) == r) for r in rs])
    print(f'\n{g}  runs per density', [sum(float(a[2]) == r for a in Z) for r in rs], ' rho', ['%g' % r for r in rs], '\n  s        ', *['%.4f' % v for v in s])
    big = s <= 1/16
    for c, name, claim in ((7, 'Theorem 3', .5), (9, 'Theorem 7', 1 if d == 4 else 6/7)):
        D = [np.array([float(a[c])-1 for a in Z if float(a[2]) == r]) for r in rs]; assert all((e > -1.5).all() for e in D)
        e = [rms(q) for q in D]; print(f'  {name}', *['%.4f' % v for v in e], ' exponent %.2f [%.2f, %.2f], claimed >= %.2f' % (sl(s, e), *boot(D, s, rms), claim),
              '| s<=1/16 only: %.2f' % sl(s[big], np.array(e)[big]), '| max error/bound %.3f' % max(np.abs(q).max()/(13*v**.5) for q, v in zip(D, s)), '| empty diamonds', sum((q < -1).sum() for q in D))
        if c == 9:
            n = np.array([next(int(a[8]) for a in Z if float(a[2]) == r) for r in rs]); q = (s*n)**2; full = q+(s*n)**(d/2)+(0 if 'flat' in g else 1)/n**2
            print('    steps n', *n, '| error/(s/l)^2, l=1/n:', *['%.2f' % v for v in e/q], '| error/(proof estimate):', *['%.3f' % v for v in e/full])
        ax[0, d-3].plot(s, e, '-o', color=col[c == 9], lw=1.2, ms=4, alpha=.8)
print('\nORDER AND COUNTS ONLY. a = 1. exponents in x = (log rho/rho)^(1/d); claimed for the sup over all pairs: >= 0.5 (Theorem 3), 6/7 in 3D and 1 in 4D (Theorem 7)')
for al in ('0.5', '0.75', '1.0'):
    print('\n step constant a =', al)
    for g in dict.fromkeys(a[0] for a in B):
        Z = [a for a in B if a[0] == g and a[8] == al]; d = int(Z[0][1]); N = sorted({int(a[2]) for a in Z}); x = np.array([np.mean([float(a[4]) for a in Z if int(a[2]) == n]) for n in N])
        o = []
        for c, nm in ((10, 'sup all pairs'), (13, 'sup tau>=1/2'), (14, 'rms tau>=1/2')):
            D = [np.array([float(a[c]) for a in Z if int(a[2]) == n]) for n in N]; e = [q.mean() for q in D]
            o.append(f'{nm}: '+' '.join('%.3f' % v for v in e)+' exp %.2f [%.2f,%.2f]' % (sl(x, e), *boot(D, x, np.mean)))
            if al == '1.0' and c != 14: ax[1, d-3].plot(x, e, '-o', color=col[2] if c == 10 else col[3], lw=1.2, ms=4, alpha=.8)
        print('  %-11s' % g, ' | '.join(o), '| seeds', [len(q) for q in D] if al == '1.0' else '')
print('\nMETRIC RECOVERY. columns: elements, runs, mean s, mean steps per chain, rms tau error, mean relative metric error, same with exact tau (polynomial-fit floor)')
for g in dict.fromkeys(a[0] for a in sorted(C, key=lambda a: (a[1], a[0]))):
    for lo, hi in ((9e4, 2e5), (9e5, 2e6), (9e6, 2e7)):
        Z = np.array([[float(v) for v in a[2:]] for a in C if a[0] == g and lo < float(a[2]) < hi])
        if len(Z): m = Z.mean(0); print('  %-7s %9d %d  %.4f %.2f  %.5f  %.4f  %.4f' % (g, m[0], len(Z), m[2], m[5], m[6], m[8], m[9]))
ink = '#52514e'
def ref(a, x0, x1, y1, p, t):
    x = np.array([x0, x1]); a.plot(x, y1*(x/x1)**p, '--', color='#898781', lw=1.2); a.text(x1, y1*1.06, t, color=ink, fontsize=8.5, ha='right', va='bottom')
for j, d in enumerate((3, 4)):
    a = ax[0, j]; r = a.get_xlim(); xs = np.concatenate([l.get_xdata() for l in a.lines]); lo, hi = xs.min(), xs.max()
    ref(a, lo, hi, .34 if d == 3 else .36, .5, 'slope 1/2 (Theorem 3)'); ref(a, lo, hi, .05 if d == 3 else .07, 1 if d == 4 else 6/7, 'slope %s (Theorem 7)' % ('1' if d == 4 else '6/7'))
    a.set_title(f'{d}D: chains built as in the proofs', loc='left', fontsize=11); a.set_xlabel('discreteness scale s (denser sprinklings to the left)'); a.set_ylabel('rms error in proper time (true value 1)')
    a.plot([], [], '-o', color=col[0], ms=4, label='Theorem 3 chain'); a.plot([], [], '-o', color=col[1], ms=4, label='Theorem 7 chain')
    b = ax[1, j]; xs = np.concatenate([l.get_xdata() for l in b.lines]); lo, hi = xs.min(), xs.max()
    ref(b, lo, hi, .3 if d == 3 else .4, .5, 'slope 1/2 (Theorem 3)'); ref(b, lo, hi, .2 if d == 3 else .3, 1 if d == 4 else 6/7, 'slope %s (Theorem 7)' % ('1' if d == 4 else '6/7'))
    b.set_title(f'{d}D: order and counts only', loc='left', fontsize=11); b.set_xlabel(r'$(\log\rho/\rho)^{1/d}$ (denser sprinklings to the left)'); b.set_ylabel('largest error over pairs')
    b.plot([], [], '-o', color=col[2], ms=4, label='all pairs'); b.plot([], [], '-o', color=col[3], ms=4, label='pairs with proper time at least 1/2')
from matplotlib.ticker import FuncFormatter, LogLocator, NullFormatter
for a in ax.ravel():
    a.set_xscale('log'); a.set_yscale('log'); a.set_facecolor('#fcfcfb'); a.legend(frameon=False, fontsize=8.5, loc='lower right'); a.grid(color='#e1e0d9', lw=.6); a.set_axisbelow(True)
    for z in (a.xaxis, a.yaxis): z.set_major_locator(LogLocator(subs=(1, 2, 5))); z.set_major_formatter(FuncFormatter(lambda v, _: '%g' % v)); z.set_minor_formatter(NullFormatter())
    for k in ('top', 'right'): a.spines[k].set_visible(False)
fig.text(.01, .005, 'One line per spacetime: 4 in 3D and 5 in 4D (top), 3 in 3D and 4 in 4D (bottom).', fontsize=8.5, color=ink)
fig.tight_layout(rect=(0, .02, 1, 1)); fig.savefig(os.path.join(H, 'errors.png'), dpi=150)
