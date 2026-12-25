# Lean check of Proposition 14, the volume estimate (G2)

25 December 2026. Lean 4.37.1, Mathlib v4.37.1. About 2,600 lines, no `sorry`. A clean `lake build` passes, and
`CausalVolume/Audit.lean` lists only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**In short:** in normal coordinates at `p`, the whole estimate is machine-checked, with explicit constants, in every
dimension d ≥ 1 and for pairs arbitrarily close to null. The input is a Lorentzian metric with a curvature bound.
What stays assumed is the standard passage from a spacetime to such coordinates, listed below.
No error was found in the five-step proof in `foundations.md` (the notes of the check of the foundations; the same steps are in the proof of Proposition 14).

## Main statements (`Main.lean`, `Length.lean`)

`g` is a metric on the coordinate ball |z| < ρ, `e` the time direction at the origin, `w` a future timelike endpoint,
h = w⁰ = ⟨e, w⟩ its height and τ = √(−g₀(w,w)). `k` bounds the curvature operator on simple bivectors x∧y, in the frame
that is parallel along rays from the origin. Assume **kρ² ≤ 1 and 4h < ρ**. V is ∫ √|det g| over J(0,w).

| Lean | Statement |
|---|---|
| `proposition14_explicit` | With ε = 8kh²: (1−ε)^{d/2} ((1−ε)/(1+ε))^{(d−1)/2} ≤ V/(c_d τ^d) ≤ (1+ε)^{d/2} ((1+ε)/(1−ε))^{(d−1)/2}. These are the constants in the paper |
| `proposition14` | **\|V − c_d τ^d\| ≤ K h² c_d τ^d with K = 8·4^d·k** |
| `properTime` | τ is the greatest length of a causal curve from 0 to w in the coordinate ball, so it is the Lorentzian distance there |

c_d is defined as the volume of the flat diamond of proper time 1. Its closed form is not derived.
J(0,w) consists of the points on future causal curves from 0 to w in the ball. Curves are continuous, with a right
derivative everywhere and bounded speed. This covers all piecewise C¹ curves, including those that run along light cones.

## How the five steps are covered

| Step in `foundations.md` | Lean |
|---|---|
| 1. A boost with factor γ has norm ≤ 2γ on bivectors, so curvature grows like 4γ²k and not γ⁴ | `lor_area_le`, `isJacobi_boost` |
| 2. Jacobi equation, \|J(1) − u\| ≤ (a/5)\|u\| for a ≤ 1 (the report has 0.176a) | `jacobi_est` |
| 3. The metric is within ε = a/2 of Minkowski in the boosted frame | `near_quad'` |
| 4. J(0,w) stays in the boosted ball and lies between two double cones | `confine`, `diamond_subset`, `subset_diamond` |
| 5. Volumes of the cones and of √\|det g\| | `volume_dcone`, `det_near`, `volume_bounds` |

Also proved, not assumed (`Metric.lean`, `Curvature.lean`): the radially parallel frame is orthonormal (`g_eq`), the metric is
given by Jacobi fields of the Riemann tensor computed from the Christoffel symbols (`jacobi_of_metric`), and the Gauss
lemma (`isJacobi_gauss`).

**A simplification for the paper.** The continuity argument in step 4 can be run along one causal curve c, in the rest
frame of c(s), with s as the parameter. It then needs neither global hyperbolicity nor closedness of J, and the bracketed
closure claim at the end of the paper's proof can be dropped. Curves that start along the light cone are pushed slightly to the future first.

## Assumed, not checked

The structure `NormalCoords` says: `Γ` is torsion free, compatible with `g` and differentiable; rays from the origin are geodesics; `D` is the
coframe of a radially parallel frame, equal to the identity at the origin; `D` is C¹. `CurvBound` is the curvature bound.
To get (G2) for a compact region X of a spacetime one still needs these standard facts:

1. **Coordinates exist.** Around each p in X there are normal coordinates and a parallel frame as above, with ρ and k uniform over X.
2. **Nothing escapes.** Every causal curve in M from p to q stays in the coordinate ball when q is close to p. Then J and τ in the ball are those of M. (The paper gets this from the time function t.)
3. **Heights.** w⁰ ≤ C (t(q) − t(p)). This turns K h² into the K r² of (G2), with K multiplied by C².
4. **Null pairs.** For p ≤ q with τ(p,q) = 0 both sides of (G2) vanish. The Lean statements are for timelike w only.

## Limits

- The case d = 2 with τ in place of the height (F6) is not formalised.
- `flat_normalCoords` and `flat_curvBound` show that the hypotheses are consistent, for flat space. No curved example was checked in Lean.
- The files are not linked to `Region` in `../`. Facts 1 to 4 are exactly what is missing between `proposition14` and its field `G2`.
- The explicit version in the paper allows a = 16kh² ≤ 1. Here kρ² ≤ 1 and 4h < ρ force a < 1 when k > 0.

## Rebuilding

    lake exe cache get
    lake build

The `cache get` line is untested, because the cache site is blocked here. The build was made against a local source build of the same Mathlib version.
