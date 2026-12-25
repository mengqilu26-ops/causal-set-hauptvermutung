# Simulating the finite-density Hauptvermutung in 3 and 4 dimensions

Tests of `hauptvermutung.tex`. The runs were designed on version 2. Checked against version 3: Theorem 3 (general bound) and the 3D and 4D exponents of
Theorem 7 (6/7 and 1) are unchanged, but version 3 claims Theorem 7 for *all* pairs. The chain tested for Theorem 7 is the one in the version 2 proof.
Theorem 8 (metric) is now superseded by Theorem 9, whose faster rate was not tested separately.
Full tables: `results.txt`. Figure: `errors.png`. Raw data, one row per run with its seed: `data/`.

## Result

1. **Theorem 3 holds in every run, with a lot of room.** The proof's chain gives an error falling as s^0.50 to s^0.51 in 3D and
   s^0.46 to s^0.47 in 4D (s^0.48 to s^0.49 for s <= 1/16, where the proof's step condition holds). The largest single error is 0.10 of the
   bound 13 sqrt(Ds/r0 * H), taken with H/r0 = 1. In these data a constant near 1.4 would have been enough.
2. **Theorem 7 is consistent with the data.** Fitted exponents are 0.92 to 1.08 in 3D (claimed 6/7). In 4D they are 0.80 to 0.94, *below*
   the claimed 1. The shortfall is explained by rounding the number of steps n to an integer: the error divided by (s n)^2, the
   proof's displacement term s^2/l^2, stays between 0.29 and 0.64 over a factor 12 in s, with no growth in the density.
   So a direct 4D fit does not show exponent 1 by itself; the match is with the proof's error formula.
3. **From order and counts alone, the error falls about as Theorem 7 says, for all pairs.** The largest error over all sampled pairs falls as
   ((log rho)/rho)^(p/d) with p = 0.96 to 1.08 in 3D (claimed at least 6/7) and 0.93 to 1.00 in 4D (claimed at least 1), so 4D sits at or slightly below the
   claim over this short range. The worst pairs are related pairs with no element between them (checked in 3 runs of 16,384), so this mostly measures the
   largest empty diamond, not the long-distance behaviour.
4. **Theorem 8 is not confirmed.** The recovered metric is off by 0.5 to 9% on average, and by 18% in the worst case (4D de Sitter, 10^7 elements), and the error
   does not fall steadily. The densities are too low: s = 0.02 to 0.2, while the coordinate patch has radius 0.05.

The square root in Theorem 3 comes from the gaps left between steps (about 2s per step), not from a limit on what the causal set determines. This agrees with
Theorem 7, which removes it.

## What was run

Proper time D = 1; curvature radius 0.5, so the regions are strongly curved (two curvature radii long).

| Region | d | Kind |
|---|---|---|
| flat3, flat4 | 3, 4 | Minkowski |
| dS3, dS4 | 3, 4 | de Sitter |
| RxS2 | 3 | static, round sphere |
| R11xS2 | 4 | 2D Minkowski x sphere, not conformally flat |
| planewave4 | 4 | vacuum gravitational plane wave, not conformally flat |
| bumpy3, bumpy4 | 3, 4 | conformally flat, no symmetry |

- **Chains (`chains.py`)**: Lambda = 1.5 log rho, s = (6 Lambda / c_d rho)^(1/d), step length s^(1/2) (3/7 in 3D for Theorem 7). Random geodesics of
  proper time 1, boosts up to 2.5. 3D: rho = 3e6 to 1e10, 40 runs each. 4D: rho = 3e7 to 1e11, 40 runs each, and 1e12, 12 runs each.
  2,460 runs. Only the small diamonds a chain uses are sprinkled; since a Poisson process is independent on disjoint sets, this
  has the same law as a full sprinkling. No small diamond came out empty.
- **Order and counts only (`order_only.py`)**: whole diamond sprinkled, 2,048 to 65,536 elements; 8 runs per size, 4 at 32,768, 2 at 65,536. Estimate = longest
  chain whose steps have volume time in [l, 2l), l = a ((log rho)/rho)^(1/2d), a = 0.5, 0.75, 1. 16 starting elements (the bottom one and 15 random
  ones in the lower half), all later elements as ends. The bumpy regions are not included. The figure and p above use a = 1; the all-pairs exponents stay in the same range for the other a.
- **Metric (`metric.py`)**: one stored sprinkling of 1e5, 1e6 (4 runs) or 1e7 (2 runs) elements, 6 or 10 landmark elements, 61 or 101 nearby elements.
- **Seeds**: CRC32 of a label with the geometry, size and run number, listed in every data row.
- **Checks (`validate.py`)**: geodesics have the right proper time to 3e-15, and small-diamond volumes in de Sitter match the known curvature
  expansion (-0.40 and -0.67 times l^2 predicted; -0.38 to -0.39 and -0.62 to -0.66 measured).

## What this cannot show

- **No pair of different spacetimes sharing one causal set was built.** The tests measure how well the counts fix proper time in one spacetime. For the
  order-only estimate, |tau_1 - tau_2| is at most the sum of the two errors, but only for a second embedding in which the estimate is equally good.
- The theorems are statements about *every* faithful embedding; samples can contradict them but not prove them. Nothing did.
- The chain test uses the known geodesic to choose elements, as the proof does, and reports typical (rms) errors over random choices, not the worst choice.
- (log rho/rho)^(1/2d) changes slowly. In the order-only test it changes only by a factor of about 1.6 to 1.8, so those exponents carry uncertainty from
  drift as well as noise, especially for long pairs, where the fits range from 0.62 to 1.33 depending on region and a.
- The bound of Theorem 3 is smaller than the total duration, so says something, only from rho of about 3e9 in 3D, and nowhere in 4D up to 1e12
  (it is 1.06 there). So **the constant 13 is tested by scaling, hardly by a binding inequality**.
- Metric runs excluded: 4D de Sitter at 1e5 (3 of 4) and 1e6 (4 of 4) stopped because the nearest elements to the chosen landmarks were too coarse.

## Rerun

`sh build.sh`, then for example `python3 chains.py dS4 1e10 40`, `python3 order_only.py flat3 32768 0`, `python3 metric.py flat4 1e6 0`; `python3 analyse.py`
rebuilds the tables and figure from `data/`. Most plane-wave rows came from an earlier, slower sampler with the same law,
so the same seed gives different draws there. The other rows spot-checked reproduce exactly.
