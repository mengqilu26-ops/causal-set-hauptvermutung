import CausalVolume.Sandwich

/-!
# From a curvature bound to the chart estimates (steps 1 to 3)

`D z u` is the value at `1` of the Jacobi field `J'' = -R(J, z) z`, `J 0 = 0`, `J' 0 = u`, written in the
frame that is parallel along the ray through `z`. `q s` stands for `R(J, z) z` at the point `s z`. The
only fact about curvature that is used is the bound on (simple) bivectors.
-/

open scoped RealInnerProductSpace
open Set

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `D z u = J 1` for a Jacobi field along the ray through `z`, with curvature bounded by `k`. -/
def IsJacobi (e : E) (k : ℝ) (z u v : E) : Prop :=
  ∃ J J' q : ℝ → E,
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt J (J' s) (Icc 0 1) s) ∧
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt J' (-q s) (Icc 0 1) s) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∀ x, |mink e (q s) x| ≤ k * area (J s) z * area z x) ∧
    J 0 = 0 ∧ J' 0 = u ∧ J 1 = v

theorem exists_refl {e : E} (he : ‖e‖ = 1) (x : E) :
    ∃ y, ‖y‖ = ‖x‖ ∧ ∀ u, mink e u y = ⟪u, x⟫ := by
  refine ⟨x - (2 * ⟪e, x⟫) • e, ?_, fun u => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, he, real_inner_comm e x]
    ring
  · simp only [mink, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e u]
    ring

theorem isJacobi_near {e : E} (he : ‖e‖ = 1) {k : ℝ} (hk : 0 ≤ k) {z u v : E}
    (h : IsJacobi e k z u v) (hz : k * ‖z‖ ^ 2 ≤ 1) : ‖v - u‖ ≤ k * ‖z‖ ^ 2 / 5 * ‖u‖ := by
  obtain ⟨J, J', q, h1, h2, h3, h4, rfl, rfl⟩ := h
  refine jacobi_est (by positivity) hz h1 h2 (fun s hs => ?_) h4
  rw [norm_neg]
  obtain ⟨y, hy, hy2⟩ := exists_refl he (q s)
  have h5 := (le_abs_self _).trans (h3 s hs y)
  rw [hy2, real_inner_self_eq_norm_sq] at h5
  have h6 : k * area (J s) z * area z y ≤ k * (‖J s‖ * ‖z‖) * (‖z‖ * ‖q s‖) := by
    rw [← hy]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (area_le _ _) hk) (area_le _ _)
      (Real.sqrt_nonneg _) (by positivity)
  rcases (norm_nonneg (q s)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc _ = ‖q s‖ ^ 2 := by ring
      _ ≤ _ := h5.trans h6
      _ = _ := by ring

/-- **Step 1 for Jacobi fields.** In a frame boosted by `γ` the curvature bound is `4γ²k`. -/
theorem isJacobi_boost {e f : E} (he : ‖e‖ = 1) (hf : UnitFut e f) {k : ℝ} (hk : 0 ≤ k) {z u v : E}
    (h : IsJacobi e k z u v) :
    IsJacobi e (4 * ⟪e, f⟫ ^ 2 * k) (lor e f z) (lor e f u) (lor e f v) := by
  obtain ⟨J, J', q, h1, h2, h3, h4, rfl, rfl⟩ := h
  have hγ := hf.2
  refine ⟨fun s => lor e f (J s), fun s => lor e f (J' s), fun s => lor e f (q s),
    fun s hs => (lor e f).hasFDerivAt.comp_hasDerivWithinAt s (h1 s hs), fun s hs => ?_,
    fun s hs x => ?_, by simp [h4], rfl, rfl⟩
  · have := (lor e f).hasFDerivAt.comp_hasDerivWithinAt s (h2 s hs)
    exact this.congr_deriv (map_neg _ _)
  · dsimp only
    rw [lor_mink_left he hf]
    refine (h3 s hs _).trans ?_
    have e1 : area (J s) z ≤ 2 * ⟪e, f⟫ * area (lor e f (J s)) (lor e f z) := by
      have := lor_area_le he hf (lor e f (J s)) (lor e f z)
      rwa [lor_lor he hf, lor_lor he hf] at this
    have e2 : area z (lor e f x) ≤ 2 * ⟪e, f⟫ * area (lor e f z) x := by
      have := lor_area_le he hf (lor e f z) x
      rwa [lor_lor he hf] at this
    calc _ ≤ k * (2 * ⟪e, f⟫ * area (lor e f (J s)) (lor e f z)) *
          (2 * ⟪e, f⟫ * area (lor e f z) x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 hk) e2 (Real.sqrt_nonneg _)
            (mul_nonneg hk (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
      _ = _ := by ring

/-- **Gauss lemma.** -/
theorem isJacobi_gauss {e : E} {k : ℝ} {z u v : E} (h : IsJacobi e k z u v) :
    mink e z v = mink e z u := by
  obtain ⟨J, J', q, h1, h2, h3, h4, rfl, rfl⟩ := h
  have hq : ∀ s ∈ Icc (0:ℝ) 1, mink e z (q s) = 0 := fun s hs => by
    have := h3 s hs z
    rw [area_self, mul_zero] at this
    rw [mink_comm]; exact abs_nonpos_iff.1 this
  have hd : ∀ {c : ℝ → E} {v : E} {s : ℝ} {S : Set ℝ}, HasDerivWithinAt c v S s →
      HasDerivWithinAt (fun r => mink e z (c r)) (mink e z v) S s := by
    intro c v s S hc
    exact (HasDerivWithinAt.inner_const z hc).sub
      ((HasDerivWithinAt.inner_const e hc).const_mul (2 * ⟪e, z⟫))
  have hJ' : ∀ s ∈ Icc (0:ℝ) 1, mink e z (J' s) = mink e z (J' 0) := by
    refine constant_of_has_deriv_right_zero
      (fun s hs => (hd (h2 s hs)).continuousWithinAt) (fun s hs => ?_)
    have hs' := Ico_subset_Icc_self hs
    have := toIci hs (hd (h2 s hs'))
    rwa [mink_neg_right, hq s hs', neg_zero] at this
  have hJ : ∀ s ∈ Icc (0:ℝ) 1, mink e z (J s) - s * mink e z (J' 0) =
      mink e z (J 0) - 0 * mink e z (J' 0) := by
    refine constant_of_has_deriv_right_zero (f := fun s => mink e z (J s) - s * mink e z (J' 0))
      (fun s hs => (hd (h1 s hs)).continuousWithinAt.sub (by fun_prop)) (fun s hs => ?_)
    have hs' := Ico_subset_Icc_self hs
    have := (toIci hs (hd (h1 s hs'))).sub
      ((hasDerivWithinAt_id s (Ici s)).mul_const (mink e z (J' 0)))
    rwa [hJ' s hs', one_mul, sub_self] at this
  have := hJ 1 (by simp)
  rw [h4] at this
  have h0 : mink e z 0 = 0 := by simp [mink]
  rw [h0] at this
  linarith

/-- The Jacobi description of the coframe gives all estimates needed for the volume bound. -/
theorem chart_of_jacobi {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (hk : 0 ≤ k)
    (hs : k * ρ ^ 2 ≤ 1) (h : ∀ z, ‖z‖ < ρ → ∀ u, IsJacobi e k z u (D z u)) : Chart e D ρ k where
  k_nonneg := hk
  small := hs
  near z hz u := by
    have h1 : k * ‖z‖ ^ 2 ≤ 1 := le_trans (by gcongr) hs
    refine (isJacobi_near he hk (h z hz u) h1).trans ?_
    have := norm_nonneg u
    nlinarith
  boost f hf z hz h1 u := by
    have h2 := isJacobi_boost he hf hk (h z hz (lor e f u))
    rw [lor_lor he hf] at h2
    exact isJacobi_near he (by have := hf.2; positivity) h2 h1
  gauss z hz u := isJacobi_gauss (h z hz u)

end CausalVolume
