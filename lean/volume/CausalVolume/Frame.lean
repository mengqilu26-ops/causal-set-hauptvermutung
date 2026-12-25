import CausalVolume.Jacobi

/-!
# A metric close to Minkowski in one frame (steps 3 and 4, local part)

`D` is the coframe of the metric at a point: `g(u, v) = mink e (D u) (D v)`. If `|D u - u| ≤ (a/5) |u|`
with `a ≤ 1`, then `g` is within `ε = a/2` of `mink`, and causal vectors have slope at most
`slope ε = √((1+ε)/(1-ε))`.
-/

open scoped RealInnerProductSpace
open Set

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- largest slope of a causal vector -/
noncomputable def slope (ε : ℝ) : ℝ := √((1 + ε) / (1 - ε))

theorem slope_sq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : slope ε ^ 2 = (1 + ε) / (1 - ε) :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

theorem one_le_slope {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : 1 ≤ slope ε := by
  apply Real.one_le_sqrt.2
  rw [le_div_iff₀ (by linarith)]; linarith

theorem slope_sq_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : slope ε ^ 2 ≤ 3 := by
  rw [slope_sq h0 h1, div_le_iff₀ (by linarith)]; linarith

/-- **Step 3.** The metric is close to the Minkowski form. -/
theorem near_quad {e : E} (he : ‖e‖ = 1) {δ : ℝ} {u v : E} (h : ‖v - u‖ ≤ δ * ‖u‖) :
    |mink e v v - mink e u u| ≤ δ * (2 + δ) * ‖u‖ ^ 2 := by
  have h1 : mink e v v - mink e u u = mink e (v - u) (v + u) := by
    simp only [mink_sub_left, mink_add_right, mink_comm e u v]; ring
  have h2 : ‖v + u‖ ≤ (2 + δ) * ‖u‖ := by
    have : v + u = (v - u) + (2:ℝ) • u := by module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]; norm_num; linarith
  rw [h1]
  refine (abs_mink_le he _ _).trans ?_
  calc _ ≤ (δ * ‖u‖) * ((2 + δ) * ‖u‖) :=
        mul_le_mul h h2 (norm_nonneg _) ((norm_nonneg _).trans h)
    _ = _ := by ring

theorem near_quad' {e : E} (he : ‖e‖ = 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {u v : E}
    (h : ‖v - u‖ ≤ a / 5 * ‖u‖) : |mink e v v - mink e u u| ≤ a / 2 * ‖u‖ ^ 2 := by
  refine (near_quad he h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith

theorem slope_upper {e : E} (he : ‖e‖ = 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {u v : E}
    (h : ‖v - u‖ ≤ a / 5 * ‖u‖) (hv : Fut e v) : ‖sp e u‖ ≤ slope (a / 2) * ⟪e, u⟫ := by
  have hq := (abs_le.1 (near_quad' he ha0 ha1 h)).1
  have hS := norm_sp_sq he u
  have hm := norm_sq_eq_mink e u
  have ht : 0 ≤ ⟪e, u⟫ := by
    by_contra hneg
    push Not at hneg
    have h1 : ⟪e, v⟫ ≤ 1 / 5 * ‖u‖ := by
      have h2 := real_inner_le_norm e (v - u)
      rw [inner_sub_right, he] at h2
      nlinarith [norm_nonneg u]
    have h3 : ‖v‖ ^ 2 ≤ 2 * ⟪e, v⟫ ^ 2 := by rw [norm_sq_eq_mink e v]; linarith [hv.1]
    have h4 : 4 / 5 * ‖u‖ ≤ ‖v‖ := by
      have h5 : ‖u‖ ≤ ‖v‖ + ‖v - u‖ := by
        have := norm_sub_le v (v - u); rwa [sub_sub_cancel] at this
      nlinarith [norm_nonneg u]
    have h6 : (4 / 5 * ‖u‖) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have h7 : ⟪e, v⟫ ^ 2 ≤ (1 / 5 * ‖u‖) ^ 2 := pow_le_pow_left₀ hv.2 h1 2
    have h8 : ‖u‖ ^ 2 ≤ 0 := by nlinarith
    have h9 : u = 0 := by
      have : ‖u‖ ^ 2 = 0 := le_antisymm h8 (sq_nonneg _)
      simpa using this
    simp [h9] at hneg
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (show 0 ≤ slope (a / 2) from Real.sqrt_nonneg _) ht) |>.2
  rw [mul_pow, slope_sq (by linarith) (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [hv.1]

theorem slope_lower {e : E} (he : ‖e‖ = 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {u v : E}
    (h : ‖v - u‖ ≤ a / 5 * ‖u‖) (hu : slope (a / 2) * ‖sp e u‖ ≤ ⟪e, u⟫) : Fut e v := by
  have hq := (abs_le.1 (near_quad' he ha0 ha1 h)).2
  have hS := norm_sp_sq he u
  have hm := norm_sq_eq_mink e u
  have hs1 := one_le_slope (ε := a / 2) (by linarith) (by linarith)
  have ht : 0 ≤ ⟪e, u⟫ := le_trans (by positivity) hu
  have h1 : (slope (a / 2) * ‖sp e u‖) ^ 2 ≤ ⟪e, u⟫ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow, slope_sq (by linarith) (by linarith), div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)] at h1
  have h2 : ‖sp e u‖ ≤ ⟪e, u⟫ := by nlinarith [norm_nonneg (sp e u)]
  refine ⟨by nlinarith, ?_⟩
  have h3 := (abs_le.1 (abs_real_inner_le_norm e (v - u))).1
  rw [inner_sub_right, he, one_mul] at h3
  have h4 : ‖u‖ ≤ 2 * ⟪e, u⟫ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [norm_nonneg (sp e u)]
  nlinarith [norm_nonneg u]

/-! ## Causal curves -/

/-- A future directed causal curve on `[a, b]` for the metric with coframe `D`: continuous, with a
right derivative `c' s` at every `s < b`, which is future causal. Every piecewise `C¹` causal
curve is of this kind. -/
structure CausalCurve (e : E) (D : E → E →L[ℝ] E) (c c' : ℝ → E) (a b : ℝ) : Prop where
  cont : ContinuousOn c (Icc a b)
  deriv : ∀ s ∈ Ico a b, HasDerivWithinAt c (c' s) (Ici s) s
  fut : ∀ s ∈ Ico a b, Fut e (D (c s) (c' s))

theorem CausalCurve.mono {e : E} {D : E → E →L[ℝ] E} {c c' : ℝ → E} {a b a' b' : ℝ}
    (h : CausalCurve e D c c' a b) (h1 : a ≤ a') (h2 : b' ≤ b) : CausalCurve e D c c' a' b' :=
  ⟨h.cont.mono (Icc_subset_Icc h1 h2),
    fun s hs => h.deriv s ⟨h1.trans hs.1, hs.2.trans_le h2⟩,
    fun s hs => h.fut s ⟨h1.trans hs.1, hs.2.trans_le h2⟩⟩

theorem HasDerivWithinAt.inner_const {c : ℝ → E} {v : E} {s : ℝ} {S : Set ℝ} (e : E)
    (h : HasDerivWithinAt c v S s) : HasDerivWithinAt (fun r => ⟪e, c r⟫) ⟪e, v⟫ S s := by
  exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivWithinAt s h

theorem HasDerivWithinAt.sp {c : ℝ → E} {v : E} {s : ℝ} {S : Set ℝ} (e : E)
    (h : HasDerivWithinAt c v S s) :
    HasDerivWithinAt (fun r => CausalVolume.sp e (c r)) (CausalVolume.sp e v) S s :=
  h.sub ((HasDerivWithinAt.inner_const e h).smul_const e)

/-- Cone bound for a curve whose velocities have slope at most `m`. -/
theorem cone_bound {e : E} {c c' : ℝ → E} {a b m : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (hd : ∀ s ∈ Ico a b, HasDerivWithinAt c (c' s) (Ici s) s)
    (hm : ∀ s ∈ Ico a b, ‖sp e (c' s)‖ ≤ m * ⟪e, c' s⟫) :
    ‖sp e (c b - c a)‖ ≤ m * ⟪e, c b - c a⟫ := by
  have hi : ContinuousOn (fun s => ⟪e, c s⟫) (Icc a b) := continuousOn_const.inner hc
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => sp e (c s) - sp e (c a)) (f' := fun s => sp e (c' s))
    (B := fun s => m * (⟪e, c s⟫ - ⟪e, c a⟫)) (B' := fun s => m * ⟪e, c' s⟫) (a := a) (b := b)
    ((hc.sub (hi.smul continuousOn_const)).sub continuousOn_const)
    (fun s hs => (HasDerivWithinAt.sp e (hd s hs)).sub_const _) (by simp)
    (continuousOn_const.mul (hi.sub continuousOn_const))
    (fun s hs => ((HasDerivWithinAt.inner_const e (hd s hs)).sub_const _).const_mul m) hm
    (right_mem_Icc.2 hab)
  rwa [sp_sub, inner_sub_right]

/-- the double cone of slope `m` over the segment from `0` to `τ e` -/
def dcone (e : E) (m τ : ℝ) : Set E := {z | ‖sp e z‖ ≤ m * ⟪e, z⟫ ∧ ‖sp e z‖ ≤ m * (τ - ⟪e, z⟫)}

theorem dcone_norm_le {e : E} (he : ‖e‖ = 1) {m τ : ℝ} (hm0 : 0 < m) (hm : m ^ 2 ≤ 3) {z : E}
    (hz : z ∈ dcone e m τ) : ‖z‖ ≤ τ := by
  obtain ⟨h1, h2⟩ := hz
  have h0 := norm_nonneg (sp e z)
  have ht : 0 ≤ ⟪e, z⟫ := by by_contra h; push Not at h; nlinarith
  have ht2 : 0 ≤ τ - ⟪e, z⟫ := by by_contra h; push Not at h; nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  have hS := norm_sp_sq he z
  have h3 : ‖sp e z‖ ^ 2 ≤ (m * ⟪e, z⟫) * (m * (τ - ⟪e, z⟫)) := by
    rw [sq]; exact mul_le_mul h1 h2 h0 (by positivity)
  have h4 : 0 ≤ ⟪e, z⟫ * (τ - ⟪e, z⟫) := mul_nonneg ht ht2
  have h5 : ‖sp e z‖ ^ 2 ≤ m ^ 2 * ⟪e, z⟫ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 h1 2
  have h6 : ‖sp e z‖ ^ 2 ≤ m ^ 2 * (τ - ⟪e, z⟫) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 h2 2
  rcases le_total ⟪e, z⟫ (τ - ⟪e, z⟫) with h | h <;>
    nlinarith [sq_nonneg ⟪e, z⟫, sq_nonneg (τ - ⟪e, z⟫)]

/-- **Step 4 in one frame.** A causal curve from `0` to `τ e` along which the metric is close to
Minkowski lies in the double cone. -/
theorem frame_cone {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {c c' : ℝ → E} {s₁ a τ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : CausalCurve e D c c' 0 s₁) (h0 : c 0 = 0)
    (h1 : c s₁ = τ • e) (hn : ∀ s ∈ Icc 0 s₁, ∀ u, ‖D (c s) u - u‖ ≤ a / 5 * ‖u‖) :
    ∀ r ∈ Icc 0 s₁, c r ∈ dcone e (slope (a / 2)) τ := by
  intro r hr
  have hm : ∀ s ∈ Ico 0 s₁, ‖sp e (c' s)‖ ≤ slope (a / 2) * ⟪e, c' s⟫ := fun s hs =>
    slope_upper he ha0 ha1 (hn s (Ico_subset_Icc_self hs) _) (hc.fut s hs)
  have hA := hc.mono le_rfl hr.2
  have hB := hc.mono hr.1 le_rfl
  have e1 := cone_bound (e := e) hr.1 hA.cont hA.deriv fun s hs => hm s ⟨hs.1, hs.2.trans_le hr.2⟩
  have e2 := cone_bound (e := e) hr.2 hB.cont hB.deriv fun s hs => hm s ⟨hr.1.trans hs.1, hs.2⟩
  rw [h0, sub_zero] at e1
  rw [h1, sp_sub, sp_smul, sp_self he, smul_zero, zero_sub, norm_neg, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he] at e2
  exact ⟨e1, by simpa using e2⟩

end CausalVolume
