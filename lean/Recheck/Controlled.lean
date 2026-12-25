import CausalRegion.Main

/-!
# Theorem 1.8 of the paper for arbitrary `K`, `r₀`, `D`

`CausalRegion.hauptvermutung_compact` fixes `K`, `r₀` and `D` through the charts. The paper states the bound
for every "controlled" region: any `H ≥ r₀ > 0`, `K ≥ 0` with `K r₀² ≤ 1/2` for which (G1) and (G2) hold,
and any bound `D` on proper times. Here the charts (`CompactRegion`, at some scale of its own) only provide
the causality theory; (G1), (G2) with the paper's constants are hypotheses, as in the paper.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume CausalRegion

namespace Recheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]

/-- "Controlled by `H, r₀, K`", as in the paper, equation (2). -/
structure Controlled (S : Spacetime E M) (e : E) (X : Set M) (H r₀ K : ℝ) : Prop where
  r₀_pos : 0 < r₀
  r₀_le_H : r₀ ≤ H
  K_nonneg : 0 ≤ K
  K_small : K * r₀ ^ 2 ≤ 1 / 2
  G1 : ∀ p ∈ X, ∀ q ∈ X, |S.t q - S.t p| ≤ H
  G2 : ∀ p ∈ X, ∀ q ∈ X, S.le p q → S.t q - S.t p ≤ r₀ →
    |(S.vol (S.diamond p q)).toReal - flatConst e * S.dist p q ^ finrank ℝ E| ≤
      K * (S.t q - S.t p) ^ 2 * (flatConst e * S.dist p q ^ finrank ℝ E)

/-- First sentence of Theorem 1.8: a region with uniform normal coordinates is controlled. -/
theorem controlled_of_compactRegion [T2Space M] {S : Spacetime E M} {b : OrthonormalBasis ι ℝ E} {e : E}
    {X : Set M} {ρ k κ H r₀ : ℝ} (R : CompactRegion S b e X ρ k κ H r₀) :
    Controlled S e X H r₀ (curvConst E k κ) where
  r₀_pos := R.r₀_pos
  r₀_le_H := R.r₀_le_H
  K_nonneg := R.curvConst_nonneg
  K_small := R.curvConst_small
  G1 := R.height
  G2 p hp q hq h ht := R.G2 ⟨p, hp⟩ ⟨q, hq⟩ h ht

noncomputable def toRegion [T2Space M] {S : Spacetime E M} {b : OrthonormalBasis ι ℝ E} {e : E}
    {X : Set M} {ρ k κ H' r' H r₀ K : ℝ} (R : CompactRegion S b e X ρ k κ H' r')
    (h : Controlled S e X H r₀ K) :
    CausalSet.Region (Points S X) (finrank ℝ E) (flatConst e) H r₀ K where
  τ p q := S.dist p.1 q.1
  V p q := (S.vol (S.diamond p.1 q.1)).toReal
  t p := S.t p.1
  two_le_d := R.two_le_dim
  c_pos := flatConst_pos R.norm_e
  r₀_pos := h.r₀_pos
  r₀_le_H := h.r₀_le_H
  K_nonneg := h.K_nonneg
  K_small := h.K_small
  τ_nonneg _ _ := CompactRegion.dist_nonneg _ _
  τ_eq_zero _ _ h := CompactRegion.dist_eq_zero h
  V_nonneg _ _ := ENNReal.toReal_nonneg
  t_mono _ _ h := Spacetime.t_mono h
  rev_triangle _ _ _ h h' := R.rev_triangle h h'
  G1 p q := h.G1 _ p.2 _ q.2
  G2 p q h1 h2 := h.G2 _ p.2 _ q.2 h1 h2
  maximizer _ _ h hT := R.maximizer h hT

end

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁] [MeasurableSpace M₁] [T2Space M₁]
  [TopologicalSpace M₂] [ChartedSpace E M₂] [MeasurableSpace M₂] [T2Space M₂]
  {S₁ : Spacetime E M₁} {S₂ : Spacetime E M₂} {X₁ : Set M₁} {X₂ : Set M₂}
  {b₁ b₂ : OrthonormalBasis ι ℝ E} {e : E} {ρ₁ ρ₂ k₁ k₂ κ₁ κ₂ H₁ H₂ r₁ r₂ : ℝ}
  {C : Type*} [Fintype C] [PartialOrder C]

/-- **Second sentence of Theorem 1.8**, with the paper's own `H, r₀, K, D`. -/
theorem theorem_1_8 (R₁ : CompactRegion S₁ b₁ e X₁ ρ₁ k₁ κ₁ H₁ r₁)
    (R₂ : CompactRegion S₂ b₂ e X₂ ρ₂ k₂ κ₂ H₂ r₂) {H r₀ K D : ℝ}
    (hc₁ : Controlled S₁ e X₁ H r₀ K) (hc₂ : Controlled S₂ e X₂ H r₀ K)
    (hD₁ : ∀ p ∈ X₁, ∀ q ∈ X₁, S₁.dist p q ≤ D) (hD₂ : ∀ p ∈ X₂, ∀ q ∈ X₂, S₂.dist p q ≤ D)
    {f₁ : C → Points S₁ X₁} {f₂ : C → Points S₂ X₂} {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 1 ≤ Λ)
    (h₁ : CausalSet.Faithful (intervalVol S₁ X₁) ρ Λ f₁)
    (h₂ : CausalSet.Faithful (intervalVol S₂ X₂) ρ Λ f₂) (x y : C) :
    |S₁.dist (f₁ x).1 (f₁ y).1 - S₂.dist (f₂ x).1 (f₂ y).1| ≤
      13 * √(H / r₀ * D * CausalSet.sLen (finrank ℝ E) (flatConst e) ρ Λ) :=
  CausalSet.hauptvermutung (toRegion R₁ hc₁) (toRegion R₂ hc₂) hρ hΛ h₁ h₂
    (fun p q => hD₁ _ p.2 _ q.2) (fun p q => hD₂ _ p.2 _ q.2) x y

end Recheck
