import CausalRegion.Compact
import CausalSet.Dimension

/-!
# Theorem 3 for compact regions of Lorentzian manifolds

`CompactRegion.region` proves every field of `CausalSet.Region` for a `CompactRegion`. The theorems about
causal sets then apply to compact regions, with the constant `K = 23 · 4^d k / κ²` in (G2).
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume

namespace CausalRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the points of `X`, ordered by causal curves -/
def Points (_S : Spacetime E M) (X : Set M) : Type _ := X

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
instance (S : Spacetime E M) (X : Set M) : Preorder (Points S X) where
  le p q := S.le p.1 q.1
  le_refl p := Spacetime.le_refl p.1
  le_trans _ _ _ h h' := Spacetime.le_trans h h'

/-- the constant in (G2) -/
noncomputable def curvConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k κ : ℝ) : ℝ :=
  23 * 4 ^ finrank ℝ E * k / κ ^ 2

namespace CompactRegion

variable {S : Spacetime E M} {b : OrthonormalBasis ι ℝ E} {e : E} {X : Set M} {ρ k κ H r₀ : ℝ}
  [T2Space M] (R : CompactRegion S b e X ρ k κ H r₀)
include R

/-- **(G2)** for the region -/
theorem G2 (p q : X) (h : S.le (p : M) q) (ht : S.t q - S.t p ≤ r₀) :
    |(S.vol (S.diamond (p : M) q)).toReal - flatConst e * S.dist (p : M) q ^ finrank ℝ E| ≤
      curvConst E k κ * (S.t q - S.t p) ^ 2 * (flatConst e * S.dist (p : M) q ^ finrank ℝ E) := by
  have Φ := R.chart p
  have hκ := R.κ_pos
  have hsm := R.r₀_small
  obtain ⟨w, hw, w2, w3, w4, w5, w6⟩ := Φ.cost_coord R.norm_e R.k_nonneg R.k_small hκ R.ρ_pos
    (R.dist_attained h).weaken (by linarith)
  have hwρ : ‖w‖ < ρ := by linarith [R.ρ_pos]
  have hray := Φ.ray_cost hκ hwρ w2
  rw [hw] at hray
  have hd : S.dist (p : M) q = √(-mink e w w) := le_antisymm w6 (R.le_dist hray.weaken)
  have hG := Φ.G2_manifold R.norm_e R.k_nonneg R.k_small hκ R.ρ_pos w2 w5 (by rw [hw]; linarith)
    (by rw [hw]; exact R.isClosed_diamond p q)
  rw [hw, ← hd] at hG
  refine hG.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (flatConst_pos R.norm_e).le (pow_nonneg (dist_nonneg _ _) _)))
  have h1 : ⟪e, w⟫ ^ 2 ≤ (5 / 3 * ((S.t q - S.t p) / κ)) ^ 2 := pow_le_pow_left₀ w2.2 w3 2
  have h2 : 0 ≤ 4 ^ finrank ℝ E * k := mul_nonneg (by positivity) R.k_nonneg
  have h3 : 0 ≤ (S.t q - S.t p) ^ 2 / κ ^ 2 := by positivity
  calc 8 * 4 ^ finrank ℝ E * k * ⟪e, w⟫ ^ 2 = 8 * (4 ^ finrank ℝ E * k) * ⟪e, w⟫ ^ 2 := by ring
    _ ≤ 8 * (4 ^ finrank ℝ E * k) * (5 / 3 * ((S.t q - S.t p) / κ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 200 / 9 * ((4 ^ finrank ℝ E * k) * ((S.t q - S.t p) ^ 2 / κ ^ 2)) := by ring
    _ ≤ 23 * ((4 ^ finrank ℝ E * k) * ((S.t q - S.t p) ^ 2 / κ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg h2 h3)
    _ = _ := by unfold curvConst; ring

omit [T2Space M] in
theorem curvConst_nonneg : 0 ≤ curvConst E k κ :=
  div_nonneg (mul_nonneg (by positivity) R.k_nonneg) (sq_nonneg _)

omit [T2Space M] in
theorem curvConst_small : curvConst E k κ * r₀ ^ 2 ≤ 1 / 2 := by
  have h := R.r₀_curv
  have hκ := R.κ_pos
  unfold curvConst
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **A compact region satisfies every hypothesis of Theorem 3**, with any constant `K` in (G2) that is
at least `curvConst E k κ`. -/
noncomputable def region {K : ℝ} (hK : curvConst E k κ ≤ K) (hKr : K * r₀ ^ 2 ≤ 1 / 2) :
    CausalSet.Region (Points S X) (finrank ℝ E) (flatConst e) H r₀ K where
  τ p q := S.dist p.1 q.1
  V p q := (S.vol (S.diamond p.1 q.1)).toReal
  t p := S.t p.1
  two_le_d := R.two_le_dim
  c_pos := flatConst_pos R.norm_e
  r₀_pos := R.r₀_pos
  r₀_le_H := R.r₀_le_H
  K_nonneg := R.curvConst_nonneg.trans hK
  K_small := hKr
  τ_nonneg _ _ := dist_nonneg _ _
  τ_eq_zero _ _ h := dist_eq_zero h
  V_nonneg _ _ := ENNReal.toReal_nonneg
  t_mono _ _ h := Spacetime.t_mono h
  rev_triangle _ _ _ h h' := R.rev_triangle h h'
  G1 p q := R.height _ p.2 _ q.2
  G2 p q h ht := (R.G2 p q h ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
    (mul_nonneg (flatConst_pos R.norm_e).le (pow_nonneg (dist_nonneg _ _) _)))
  maximizer _ _ h hT := R.maximizer h hT

/-- distances in the region are at most `H / κ` -/
theorem dist_le (p q : X) : S.dist (p : M) q ≤ H / κ := by
  by_cases h : S.le (p : M) q
  · exact (R.cost_le p.2 q.2 (R.dist_attained h).weaken).2.trans
      (div_le_div_of_nonneg_right (abs_le.1 (R.height _ p.2 _ q.2)).2 R.κ_pos.le)
  · rw [dist_eq_zero h]
    exact div_nonneg (R.r₀_pos.le.trans R.r₀_le_H) R.κ_pos.le

end CompactRegion

/-- the volume of the causal interval between two points of the region -/
noncomputable def intervalVol (S : Spacetime E M) (X : Set M) (p q : Points S X) : ℝ :=
  (S.vol (S.diamond p.1 q.1)).toReal

section
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [MeasurableSpace M₁] [T2Space M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [MeasurableSpace M₂] [T2Space M₂]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {S₁ : Spacetime E₁ M₁} {S₂ : Spacetime E₂ M₂} {X₁ : Set M₁} {X₂ : Set M₂}
  {b₁ : OrthonormalBasis ι₁ ℝ E₁} {b₂ : OrthonormalBasis ι₂ ℝ E₂} {e₁ : E₁} {e₂ : E₂}
  {ρ₁ ρ₂ k₁ k₂ κ₁ κ₂ H r₀ : ℝ} {C : Type*} [Fintype C] [PartialOrder C]

omit [T2Space M₁] [T2Space M₂] in
/-- both regions satisfy (G2) with the larger constant -/
theorem max_small (R₁ : CompactRegion S₁ b₁ e₁ X₁ ρ₁ k₁ κ₁ H r₀)
    (R₂ : CompactRegion S₂ b₂ e₂ X₂ ρ₂ k₂ κ₂ H r₀) :
    max (curvConst E₁ k₁ κ₁) (curvConst E₂ k₂ κ₂) * r₀ ^ 2 ≤ 1 / 2 := by
  rcases max_choice (curvConst E₁ k₁ κ₁) (curvConst E₂ k₂ κ₂) with h | h <;> rw [h]
  exacts [R₁.curvConst_small, R₂.curvConst_small]

/-- **The dimension is determined** by one long pair. The regions may have different dimensions. -/
theorem dimension_eq_compact (R₁ : CompactRegion S₁ b₁ e₁ X₁ ρ₁ k₁ κ₁ H r₀)
    (R₂ : CompactRegion S₂ b₂ e₂ X₂ ρ₂ k₂ κ₂ H r₀)
    {f₁ : C → Points S₁ X₁} {f₂ : C → Points S₂ X₂} {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 1 ≤ Λ)
    (h₁ : CausalSet.Faithful (intervalVol S₁ X₁) ρ Λ f₁)
    (h₂ : CausalSet.Faithful (intervalVol S₂ X₂) ρ Λ f₂) (x y : C)
    (hl : CausalSet.dimConst (finrank ℝ E₁) (finrank ℝ E₂) * (H / r₀) *
        CausalSet.sLen (finrank ℝ E₁) (flatConst e₁) ρ Λ ≤ S₁.dist (f₁ x).1 (f₁ y).1 ∨
      CausalSet.dimConst (finrank ℝ E₁) (finrank ℝ E₂) * (H / r₀) *
        CausalSet.sLen (finrank ℝ E₂) (flatConst e₂) ρ Λ ≤ S₂.dist (f₂ x).1 (f₂ y).1) :
    finrank ℝ E₁ = finrank ℝ E₂ :=
  CausalSet.dimension_eq (R₁.region (le_max_left _ _) (max_small R₁ R₂))
    (R₂.region (le_max_right _ _) (max_small R₁ R₂)) hρ hΛ h₁ h₂ x y hl

end

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁] [MeasurableSpace M₁] [T2Space M₁]
  [TopologicalSpace M₂] [ChartedSpace E M₂] [MeasurableSpace M₂] [T2Space M₂]
  {S₁ : Spacetime E M₁} {S₂ : Spacetime E M₂} {X₁ : Set M₁} {X₂ : Set M₂}
  {b₁ b₂ : OrthonormalBasis ι ℝ E} {e : E} {ρ₁ ρ₂ k₁ k₂ κ₁ κ₂ H r₀ : ℝ}
  {C : Type*} [Fintype C] [PartialOrder C]

/-- **Theorem 3 for compact regions.** If one finite causal set `C` embeds `(ρ, Λ)`-faithfully in two
compact causally convex regions, the Lorentzian distances of any two elements agree up to
`13 √((H/r₀) (H/κ) s)`, where `s = (6Λ/(c_d ρ))^{1/d}` and `κ` is the
smaller of `κ₁`, `κ₂`. -/
theorem hauptvermutung_compact (R₁ : CompactRegion S₁ b₁ e X₁ ρ₁ k₁ κ₁ H r₀)
    (R₂ : CompactRegion S₂ b₂ e X₂ ρ₂ k₂ κ₂ H r₀) {f₁ : C → Points S₁ X₁} {f₂ : C → Points S₂ X₂}
    {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 1 ≤ Λ)
    (h₁ : CausalSet.Faithful (intervalVol S₁ X₁) ρ Λ f₁)
    (h₂ : CausalSet.Faithful (intervalVol S₂ X₂) ρ Λ f₂) (x y : C) :
    |S₁.dist (f₁ x).1 (f₁ y).1 - S₂.dist (f₂ x).1 (f₂ y).1| ≤
      13 * √(H / r₀ * (H / min κ₁ κ₂) * CausalSet.sLen (finrank ℝ E) (flatConst e) ρ Λ) := by
  have hH : 0 ≤ H := R₁.r₀_pos.le.trans R₁.r₀_le_H
  have hκ : 0 < min κ₁ κ₂ := lt_min R₁.κ_pos R₂.κ_pos
  exact CausalSet.hauptvermutung (R₁.region (le_max_left _ _) (max_small R₁ R₂))
    (R₂.region (le_max_right _ _) (max_small R₁ R₂)) hρ hΛ h₁ h₂
    (fun p q => (R₁.dist_le p q).trans (div_le_div_of_nonneg_left hH hκ (min_le_left _ _)))
    (fun p q => (R₂.dist_le p q).trans (div_le_div_of_nonneg_left hH hκ (min_le_right _ _))) x y

end CausalRegion
