# Lean proof of Theorem 3 for compact regions of a spacetime

25 December 2026. Lean 4.37.1, Mathlib v4.37.1, about 5,400 lines, no `sorry`. A clean `lake build` passes, and the audit files list only
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**In short:** the explicit bound with constant 13 is now machine-checked for compact, causally convex regions of a Lorentzian manifold.
(G2), the reverse triangle inequality and the existence of longest curves are no longer hypotheses. (G1) only fixes the constant H.
Apart from data and choices of scale, what is still assumed is that **normal coordinates of uniform size exist and depend continuously on the point**.

`CausalSet` goes from order and counts to distances and dimension, `CausalVolume` proves the volume estimate in normal coordinates, and `CausalRegion` links them for regions of a manifold.

## Main statements (`CausalRegion/Main.lean`)

| Lean | Statement |
|---|---|
| `hauptvermutung_compact` | Let X₁, X₂ be regions as below, of the same dimension d, with common H and r₀. If a finite causal set C has (ρ,Λ)-faithful embeddings f₁, f₂ in both, then for all x, y in C: **\|τ₁(f₁x,f₁y) − τ₂(f₂x,f₂y)\| ≤ 13 √((H/r₀)·(H/κ)·s)**, with s = (6Λ/(c_d ρ))^{1/d} and κ the smaller of κ₁, κ₂. This is Theorem 3 with D = H/κ |
| `dimension_eq_compact` | One long pair forces equal dimensions (Proposition 10), for two such regions |
| `CompactRegion.region` | Such a region satisfies every field of `CausalSet.Region`, with **K = 23·4^d·k/κ²** in (G2). For another bound D, apply `CausalSet.hauptvermutung` to it directly |
| `flatRegion` (`Flat.lean`) | A flat causal diamond of any height in any dimension d ≥ 2 satisfies all the hypotheses, so they are consistent |

τ is defined as the supremum of the lengths of future causal curves in M, ≤ by the existence of such a curve, and the volume as the measure of J(p,q) in M.

## Added after the recheck (`Recheck/`)

| Lean | Statement |
|---|---|
| `controlled_of_compactRegion`, `theorem_1_8` (`Controlled.lean`) | Theorem 1.8 of the paper in its own form, for any H, r₀, K, D |
| `dsRegion` (`DeSitter.lean`) | Causal diamonds of any height in de Sitter space, d ≥ 2, satisfy every hypothesis, so there is a curved example |

`RECHECK.md` is the report of a second AI reviewer, who rebuilt everything from source and ran an independent proof checker.
There the `Recheck` files were a separate package. Here they are a library in this one, and this exact layout has not been built.

## Exactly what the combined theorem assumes

**The spacetime** (`Spacetime`, `Spacetime.lean`): a Hausdorff manifold M modelled on a d-dimensional space, a field g of bilinear forms, a differentiable
function t, and a measure. Smoothness and Lorentzian signature are not separate assumptions. They enter through the coordinates below.

**The region X** (`CompactRegion`, `Compact.lean`):

1. X is compact, and J(p,q) ⊂ X for p, q in X. Global hyperbolicity of M is not assumed.
2. |t(q) − t(p)| ≤ H on X, and d ≥ 2.
3. **Normal coordinates** (`NormalChart`, `Chart.lean`) at every p in X, on a ball of the same radius ρ, with the same k and κ:
   - exp is differentiable with differentiable inverse on the ball, and its image is open.
   - In these coordinates g has a torsion-free, metric, differentiable connection, rays from the origin are geodesics, and there is a C¹ radially parallel orthonormal frame (`NormalCoords`).
   - The curvature operator is bounded by k in that frame (`CurvBound`), with kρ² ≤ 1.
   - dt(v) ≥ κ·v⁰ for future causal v, where v⁰ is the time component in the frame and κ > 0. So t must have timelike gradient.
   - The measure is √|det g| dz in the coordinates.
4. **Continuity in p** (`exp_cont`): near each p the spatial frames can be rotated so that exp_x(z) is jointly continuous in (x, z).
5. The scale r₀ satisfies 0 < r₀ ≤ H, 8r₀ ≤ κρ and 46·4^d·k·r₀² ≤ κ². Such an r₀ always exists when H > 0.

**The embeddings** are (ρ,Λ)-faithful (Definition 2), with Λ ≥ 1. Here ρ is the density, not the radius in item 3.

Items 3 and 4 are standard consequences of smoothness and compactness: smooth dependence of geodesics on initial data, and the inverse function theorem.
They were not formalised. Mathlib has the Levi-Civita connection, but a text search of its geometry files found no geodesics or exponential map to build on.

## What is proved from this

| Fact | Lean |
|---|---|
| Causal curves from p to q stay in the coordinate ball when t(q) − t(p) ≤ r₀ | `NormalChart.localize` |
| w⁰ ≤ (5/3)(t(q) − t(p))/κ | `NormalChart.height_le` |
| A diamond with null endpoint has volume zero, so (G2) holds for every pair p ≤ q | `null_volume`, `G2_fut` |
| J(p,q) in M is the image of the diamond in coordinates; (G2) in M | `diamond_eq`, `G2_manifold`, `CompactRegion.G2` |
| A limit of causal curves is bounded below in length by a causal curve | `CompactRegion.limit_cost` |
| J(p,q) is closed, and τ is attained | `isClosed_diamond`, `dist_attained` |
| Reverse triangle inequality; longest curves parametrised by proper time | `rev_triangle`, `maximizer` |

`limit_cost` replaces the usual limit curve theorem. It cuts the curves into pieces of height at most r₀, takes limits of the cut points by compactness, and joins them by geodesics.

## Limits

- Not covered: Theorem 4 (sprinklings are faithful) except its last arithmetic step, the convergence of metrics, and all later theorems.
- c_d is defined as the volume of the flat diamond of proper time 1. Its closed form is not derived.
- The hypotheses were written by an AI and no person has reviewed them. A human check should start with `Spacetime`, `NormalChart` and `CompactRegion`, plus `NormalCoords` and `CurvBound` in `CausalVolume/Metric.lean`.

## Rebuilding

    lake exe cache get
    lake build

The `cache get` line is untested, because the cache site is blocked here. The build used a local source build of the same Mathlib version, and the `lakefile.toml` here differs from the tested one only in where it finds Mathlib.
