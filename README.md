# A finite-density version of the causal set Hauptvermutung

**Start with `paper/paper.pdf`**: the single manuscript meant for a specialist, with complete proofs of the main theorem and the counterexample. Everything else is its supplement.

`hauptvermutung.pdf` (source: `hauptvermutung.tex`) is the extended version, with stable theorem numbers. All theorem numbers below refer to it. **Working draft, version 3, not peer reviewed.**

If one finite causal set embeds faithfully (order exact, interval counts = density x volume up to Poisson-size errors, Lambda ~ log rho) in two compact regions of bounded geometry at the same density rho, then, with s ~ (Lambda/rho)^(1/d) the discreteness length up to a logarithm:

1. the dimensions agree once one region is long compared with s (Proposition 10);
2. Lorentzian distances agree up to O(s^(1/2)) with explicit constants (Theorem 3), and up to C tau (s/tau)^(2d/(d+4)) for every pair, nearly null or not (Theorem 7);
3. away from the boundary a diffeomorphism onto its image makes the metric tensors agree up to O((Lambda/rho)^(1/2-delta)) in every C^m and every dimension, and matches the two embeddings up to O((Lambda/rho)^(1/2)) (Theorem 9). The exponent 1/2 is optimal (Proposition 21);
4. Poisson sprinklings are faithful with probability tending to 1 (Theorem 4);
5. in the limit of infinite density, order and counts fix the interior of any compact causally convex region, its dimension, and the ratio of the densities (Theorem 12). Equal sprinkling probabilities for all finite orders imply isometry (Corollary 13, Bombelli's conjecture for compact regions; for d >= 3 this seems to follow already from Braun's theorem);
6. for complete non-compact spacetimes, uniqueness holds as rho -> infinity if the embeddings do not drift apart (Theorem 22) and fails otherwise, also for closed space and infinite time (Theorem 23).

The rate in item 3 also holds up to the boundary if the boundary is regular (Theorem 24, full proof in `notes/metric-rate.tex`).

Rough spacetimes: if two arbitrarily rough spaces have smooth approximations and share a faithful causal set, the approximations agree at the same rate (Theorem 25, full proof in `notes/coarse.tex`). The rough spaces themselves are not determined.

Imperfect order: the metrics still agree if a small share of the relations is wrong, or if relations are flipped at random with probability below 1/2 (Theorems 26 and 27, full proofs in `notes/stability.tex`).

Statistics: if the random orders sprinkled from two regions are not almost perfectly distinguishable, the metrics agree up to rho^(-1/2+delta) (Theorem 28). The delta in Theorem 9 cannot be dropped (Theorem 29, if the class allows short waves). Proofs in `notes/statistics.tex`.

For uniformly analytic metrics the exact loss is a power of a logarithm: the C^m error is (Lambda/rho)^(1/2) times (log)^(m+d/2), and no better function works (Theorem 32, `notes/analytic.tex`).

Infinite spacetimes at fixed density: one global map with the same error at every point, if the local rest frames are comparable (Theorem 30). They are comparable in three cases, for example for spatially compact spacetimes of infinite duration (Theorem 31). Proofs in `notes/fixed-density.tex`.

That condition cannot be dropped: in every dimension one infinite causal set passes the local counting tests both in flat space and in a fixed curved spacetime, whose curvature is hidden by a huge boost between the frames (Theorem 33, `notes/frames-counterexample.tex`). Theorem 34 lists what suffices instead (`notes/frames-proof.tex`).

Bounded curvature only: the exact C^0 rate is (Lambda/rho)^(2/(d+4)) (Theorem 35). Theorem 36 says when a rough space or a causal set has a smooth approximation at all. Both in `notes/approximation.tex`.

Energy conditions do not repair the infinite case completely: two spacetimes with the null energy condition can share a causal set and differ in curvature, though not in distances (Theorem 37, `notes/energy.tex`).

If one partner is Minkowski space (or de Sitter, anti-de Sitter, a Friedmann model) and one small seed region matches, the other is nearly conformally flat everywhere, at any boost (Theorem 38, `notes/conformal.tex`; no rate).

Without comparable frames even proper times are not determined: they can differ by any factor (Theorem 39). Volumes of regions thick in both frames do agree (Theorem 40). Both in `notes/proper-times.tex`.

Null energy on both sides does not force equal light cones on bounded regions, in dimension 5 or more (Theorem 41). For random sprinklings of all of Minkowski space, with a fixed identification and finitely many order errors per element, the light cones agree exactly (Theorem 42). Both in `notes/null-energy.tex`.

Not proved: closeness of distances for infinite spacetimes that both satisfy the null energy condition and are not conformal; two vacuum spacetimes; the same rate up to irregular boundaries, or explicit constants beyond Theorem 3. At fixed density, uniqueness (up to isometry or bounded error in proper time) fails for complete spacetimes in d = 2, 3, 4, by special lattices (`notes/lattice.tex`). See the last section.

`notes/` holds companion notes: `metric-rate.tex` (proof of Theorem 24) and `second-proof.tex` (an independent second proof of the interior rate, which Theorems 24 and 25 use), `coarse.tex` (proof of Theorem 25), `stability.tex` (Theorems 26 and 27), `lattice.tex` (lattices that are faithful in every causal diamond, and a random lattice process with much smaller number variance than a sprinkling), `statistics.tex` (Theorems 28 and 29), `fixed-density.tex` (Theorems 30 and 31), `frames-counterexample.tex` and `frames-proof.tex` (Theorems 33 and 34, reviewed in `frames-review.md`), and `independent-proof.md` (a third proof of Theorem 9, from Theorem 3 only; `independent-proof-findings.md` reports the check).

`numerics/` holds sanity checks of inputs and examples, not of the theorems as a whole. `numerics/simulations/` holds sprinklings in 3 and 4 dimensions: they agree with Theorems 3 and 7 over the range tested, and are too coarse to confirm the metric theorems (see `SUMMARY.md` there).

`lean/` holds a Lean 4 check of Theorem 3 and Proposition 10, conditional on the geometric hypotheses (above all (G2)). `lean/volume/` is a separate check of the estimate behind (G2) (Proposition 14) for a metric given in normal coordinates; that such coordinates exist uniformly, and that causal curves stay in them, is assumed. Neither is a check of the whole paper; see `lean/README.md`.
