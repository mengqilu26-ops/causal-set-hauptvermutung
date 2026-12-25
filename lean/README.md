# Lean check of parts of "A finite-density Hauptvermutung for compact regions"

Matches version 3 of the paper (25 December 2026). Checked with Lean 4.37.1 and Mathlib v4.37.1.
Everything here compiles without `sorry`. The audit in `CausalSet/Audit.lean` lists only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**In short:** the arguments that go from order and interval counts to proper times (Theorem 3) and
to the dimension (Proposition 10) are machine-checked. The Lorentzian geometry they rest on is assumed.
This is not a machine-checked proof of the whole paper.

## Machine-checked

| Paper (version 3) | Lean | Notes |
|---|---|---|
| Theorem 3, all of its proof in Section 2 | `hauptvermutung` (`Main.lean`) | Same statement and constant 13, given the assumptions below |
| Proposition 10, one long pair forces equal dimensions | `dimension_eq` (`Dimension.lean`) | Both directions, with the explicit constant `dimConst d₁ d₂` (very large, not optimized) |
| Last step of the proof of Theorem 4 | `poisson_arith` (`Extras.lean`) | Only the arithmetic from the Poisson bounds to the faithfulness inequality, with Λ = 2x + 2C |
| (not in the paper) | `flatRegion` (`Extras.lean`) | A flat 2D diamond satisfies every assumption in `Region`, so they are consistent. Its area is entered as a formula, not derived from Lebesgue measure |

## Assumed, not checked

These are the fields of the structure `Region` in `Region.lean`:

1. (G1) and (G2) of Definition 1, with H ≥ r₀ > 0, K ≥ 0, K r₀² ≤ 1/2, d ≥ 2, c_d > 0.
2. τ ≥ 0, τ = 0 for unrelated points, volumes are nonnegative, and t does not decrease along the causal order.
3. The reverse triangle inequality for τ.
4. Between points with τ > 0 there is a maximizing curve inside the region, parametrized by proper time.

Points 2 to 4 are standard for globally hyperbolic spacetimes and causally convex regions. (G2) is
the paper's own claim (Proposition 14). Its core is now checked separately in `volume/`, in normal coordinates, but that package is not linked to `Region`. The embeddings are assumed
faithful, as in Definition 2.

## Not covered at all

- The passage from a compact region to normal coordinates in Proposition 14 (uniform coordinates, causal curves stay in them, heights, null pairs). The estimate in those coordinates is checked in `volume/`, see `volume/README.md`.
- Theorem 4 (sprinklings are faithful), apart from the last step above: the net argument, the shifted volumes and the Poisson tail bound. Corollary 5 depends on it.
- All other results, in particular Theorem 9 (closeness of the metrics) and the counterexample, Theorem 33.

## Remarks for the paper

- No error was found in the proof of Theorem 3 or of Proposition 10.
- Both results need only Λ > 0. The condition Λ ≥ 1 is not used.
- Proposition 10 can be stated with an explicit constant. The Lean proof uses ⌊8H/r₀⌋ + 1 steps instead of ⌈8H/r₀⌉, which changes nothing of substance.

## Rebuilding

    lake exe cache get
    lake build

The build prints the axiom audit. (It was built here against a local source build of the same Mathlib
version, because the cache site was blocked, so the `cache get` line is untested.)
