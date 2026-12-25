# Recheck of the Lean proof (25 December 2026)

Checked: `hauptvermutung-swarm/lean-combined/`, the same Lean files as `causal-set-hauptvermutung/lean/`.
The original files and the paper were not changed. All checks were done by AI. No human has reviewed them.

## Result

The Lean proof is correct as stated. I found no error in the mathematics.

I found one mismatch between the paper and what Lean had checked. It is fixed by a short new Lean file (point 1 below).
The assumptions now have a curved example: de Sitter space satisfies all of them, proved in Lean.

The proof still rests on one assumed fact: normal coordinates of uniform size exist and vary continuously.
I believe it is standard and correctly stated (last section), but it is not proved in Lean.

## What was checked

| Check | Result |
|---|---|
| Build from source, Mathlib v4.37.1 included, no downloaded binaries of Mathlib | passes, no errors |
| Search for `sorry`, added axioms, `native_decide`, `unsafe` and similar | none used |
| Axioms behind all 696 declarations | only `propext`, `Classical.choice`, `Quot.sound` |
| Lean's own kernel replay (`leanchecker`), all 21 modules apart from the audit files | passes |
| Independent checker written in Rust (nanoda), 10 main results and all they use (46,476 declarations) | passes |
| Same checks on the new files (272 declarations; 49,299 with all they use) | pass |

## Findings

**1. The introduction claims slightly more than Lean had checked.**
After Theorem 1.8 the paper says "Both statements have been checked in Lean". For manifolds, the second statement was
checked only with `D = H/κ` and with the `r₀` and `K` that come from the charts. The paper allows any `D`, `r₀` and `K`.
The general form was checked only for an abstract region, where the reverse triangle inequality and maximizers are assumed.
`Recheck/Controlled.lean` proves Theorem 1.8 in the paper's form (`controlled_of_compactRegion`, `theorem_1_8`).
*Effect on the paper:* none on the mathematics. If this file is added to the Lean package, the sentence is true.
Otherwise it should be weakened.

**2. A restriction on `r₀` is not mentioned.**
Lean proves (G2) for `8 r₀ ≤ κρ`, `kρ² ≤ 1` and `46·4^d·k·r₀² ≤ κ²` (that is, `K r₀² ≤ 1/2`).
The paper's Lean paragraph and the "Formal check" paragraph of the supplement do not mention the first two conditions.
*Effect:* wording only.

**3. "Compiled … not a second time" is out of date.** The files have now been compiled a second time from source.

**4. Two limits worth knowing (not errors).**
The distance bound says something only for very dense causal sets. For flat space with `r₀ = H`, `κ = 1`, the bound is
smaller than `H` only when `ρH^d/Λ` exceeds about 3·10⁵ (d = 2), 1·10⁸ (d = 3) or 4·10¹⁰ (d = 4).
The constant in the dimension statement is about 2·10¹⁵ for d = 2 and 4·10²⁹ for d = 4, so there the density needed is
far beyond anything usable. Neither contradicts the paper.

## Do the definitions mean what the paper means?

Yes, for causal order, Lorentzian distance, volume, faithful embedding, (G1), (G2), `c_d` (1/2, π/12, π/24 for d = 2, 3, 4),
`s` and the constant 13. This was checked by reading, by one AI reviewer that had not seen my conclusions, and by me.

## Are the assumptions consistent and not empty?

`Recheck/DeSitter.lean` proves that the causal diamond of any height `T > 0` in de Sitter space, in any dimension `d ≥ 2`,
satisfies every assumption (`dsRegion`), with `k = 1`, `ρ = 1/4`, `κ = 1/4`. The metric is `-dt² + e^{2t}|dx|²`.
The file proves constant curvature 1 (`riem_dS`), that it is not flat (`dS_curved`), and applies the main theorem to a
causal set embedded in de Sitter space and in flat space (`dS_vs_flat`). Before, the only example in Lean was flat space.

No assumption contains the conclusion. The assumptions are about the metric near one point, compactness and convexity.
None mentions causal sets, counting or two spacetimes.

Numerical tests on curved metrics without symmetry (scripts in `numerics/`):

- Every coordinate assumption was compared with geodesics, parallel frames and curvature computed directly from the metric,
  for one metric each in d = 2, 3, 4, with a boosted frame, and in d = 2, 3 also with one at rest. All agree to better than 10⁻⁹.
  Flipping a sign gives errors of 10⁻² or more, so the test can detect a wrong convention.
- For 245 random 2D metrics plus a search for the worst case, (G2) used at most 0.011 % of the allowed error, the
  volume estimate behind it at most 3 %, and the coordinate estimate at most 84 %. None failed.
- For one 2D diamond, the bounds stay uniform up to the boundary and the coordinates vary continuously with the point.

## The assumed fact

At each point of `X` there are normal coordinates on a ball of one size `ρ`, with a frame parallel along rays, a curvature
bound `k`, and time rate at least `κ`, and they depend continuously on the point.

For a smooth metric and compact `X` this follows from standard facts: the geodesic equation has solutions depending smoothly
on the starting data, the exponential map is a local diffeomorphism, and a compact set gives uniform sizes.
Only the time direction of the frame must be chosen continuously. The spatial axes may be chosen locally, and Lean allows this.
I read each field of `NormalChart` and `CompactRegion` against these facts and found no wrong sign and nothing too strong.
Proving it in Lean would need geodesics and the exponential map on manifolds, which I did not attempt.

## Not covered

- Everything in the paper except Theorem 1.8 and the dimension statement. In particular the main theorem (metrics) is not formalized.
- Three of the four AI reviewers were cut off by a usage limit. I ran and finished their scripts, but their questions did not get
  a second independent reading.

## Building

Keep this folder next to `lean-combined/` and run `lake build` here. The first run downloads Mathlib.
`checks/` holds the two axiom audits, to run with `lake env lean`.
I built it with a local copy of Mathlib v4.37.1. The lakefile here points to `../lean-combined` instead, and I have not
run that exact setup.
