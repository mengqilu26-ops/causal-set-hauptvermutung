Sanity checks of inputs and examples of the paper (numpy, scipy). They do not test the theorems as a whole.

- `check_boost.py` (about 10 s): the diamond volume estimate in d = 3 and 4, for conformally flat metrics and boosts up to gamma = 333. The relative error divided by r^2 stays below 0.15 at every boost; divided by tau^2 it grows like gamma^2, as the proof predicts. Only conformally flat metrics are tested.
- `check_products_4d.py` (about 1 s): the same estimate on R x R x S^2 (d = 4), which is not conformally flat; error/r^2 stays below 0.034 up to gamma = 100.
- `check.py` (about 30 s): the same estimate in d = 2 (max 0.082), and the Lambda needed for faithfulness of sprinklings, about 8 at rho = 300 and 15 at rho = 30000. Intervals are sampled, so this is a lower estimate.
- `check_weyl.py`: the same estimate for d = 4 plane waves, which have Weyl curvature. The relative deviation is quadratic in (frequency x duration), and quartic in vacuum.
- `check_counterexamples.py`: the wave lemma, the lower bound for distances, the faithful lattice, and the hidden circle and thin cylinder examples.
- `check_exponent.py` (about 45 s): an independent lower-bound example with two bounded derivatives in d = 2, 3, 4, and the cancellation of curvature terms between two nearby metrics.
- `check_2d.py` (about 1 s): the volume estimate in d = 2 up to rapidity factor 1000. The error divided by tau^2 stays below 0.06, and the sqrt(u) loss in the shifting lemma is seen to be sharp.
- `check_coarse.py` (about 10 s): ingredients of the rough-geometry theorem in d = 2.
- `check_lattice.py` with `count.c`, and `check_process.py`: exact point counts for the lattices in d = 3, 4, and the number variance of the random lattice process.
- `check_stability.py`: ingredients of the theorems on imperfect order.
- `check_statistics.py` (argument `stress`, `noise`, `chi2` or `wave`): single steps of the statistical theorems (Theorems 28 and 29).
- `check_quasicrystal.py` (arguments: duration, rapidity, samples): counts for the cut-and-project set in d = 3 at growing boosts.
- `check_analytic.py`: linear programming test of the extrapolation lemma behind Theorem 32.

`frames/`: the hidden wave of Theorem 33. `check_hidden_wave.py` (12 s), `check_waves_sprinkling.py` (28 s), and `check_review.py`, written separately by a reviewer. Outputs beside them.

`theorem-9/check_theorem9.py` (36 s): two conformal metrics sharing one causal set, d = 2, 3, 4. The C^0 metric error stays below 4.5 (Lambda/rho)^(1/2). The light cones of the two metrics agree, so it tests only the volume part.

`approximation/`: the rank test and the full test of `notes/approximation.tex` on flat sprinklings and on product orders. They do not test the theorems.

`energy/check_energy.py` (needs sympy): curvature formulas and signs in `notes/energy.tex`.

`conformal/check_conformal.py`: order mismatch in Theorem Q1 and one algebraic step of Theorem 38. It does not test Theorem 38 itself.

`proper-times/check_proper_times.py` (8 s, needs sympy): the example of Theorem 39 in d = 2, 3, 4. It does not test Theorem 40.

`null-energy/check_null_energy.py` (5 s, needs sympy): the beam of Theorem 41 for d = 5, and one volume growth. It does not test Theorem 42.

`lean-recheck/`: numerical tests of the hypotheses used in Lean, for curved metrics without symmetry (see `lean/RECHECK.md`).
