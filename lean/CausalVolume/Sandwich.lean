import CausalVolume.Confine
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The diamond lies between two double cones (step 4, conclusion)

`Diamond e D ρ w` is the set of points on future causal curves from `0` to `w` in the ball of
radius `ρ`. Curves that start along the light cone are treated by a small perturbation.
-/

open scoped RealInnerProductSpace Topology
open Set Filter

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The causal diamond `J(0, w)` in normal coordinates: all points on future directed causal curves
from `0` to `w` that stay in the coordinate ball. Curves are continuous and right differentiable,
which covers all piecewise `C¹` curves. -/
def Diamond (e : E) (D : E → E →L[ℝ] E) (ρ : ℝ) (w : E) : Set E :=
  {x | ∃ c c' : ℝ → E, CausalCurve e D c c' 0 1 ∧
    c 0 = 0 ∧ c 1 = w ∧ (∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) ∧ ∃ r ∈ Icc (0:ℝ) 1, c r = x}

theorem norm_sp_le {e : E} (he : ‖e‖ = 1) (u : E) : ‖sp e u‖ ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sp_sq he]; nlinarith [sq_nonneg ⟪e, u⟫]

theorem futS_of_near {e y : E} (he : ‖e‖ = 1) {β : ℝ} (h : ‖y - β • e‖ < β / 2) : FutS e y := by
  rw [futS_iff he]
  have h1 : sp e y = sp e (y - β • e) := by
    rw [sp_sub, sp_smul, sp_self he, smul_zero, sub_zero]
  have h2 := (abs_le.1 (abs_real_inner_le_norm e (y - β • e))).1
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at h2
  have h3 := norm_sp_le he (y - β • e)
  rw [h1]; linarith

theorem Chart.at_zero {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    (hρ : 0 < ρ) (u : E) : D 0 u = u := by
  have hee : UnitFut e e := ⟨by rw [mink_e_left he, real_inner_self_eq_norm_sq, he]; norm_num,
    by rw [real_inner_self_eq_norm_sq, he]; norm_num⟩
  have := C.boost e hee 0 (by simpa using hρ) (by simp) (lor e e u)
  simp only [map_zero, norm_zero, lor_lor he hee] at this
  have h1 : ‖lor e e (D 0 u) - lor e e u‖ ≤ 0 := by simpa using this
  have h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have h3 := congrArg (lor e e) h2
  rwa [lor_lor he hee, lor_lor he hee] at h3

/-- In the original frame a causal curve from `0` has norm at most twice its time coordinate. -/
theorem norm_le_time {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1) (h0 : c 0 = 0)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖c s‖ ≤ 2 * ⟪e, c 1⟫ := by
  have hA := hc.mono le_rfl hs.2
  have h1 := cone_bound (e := e) (m := slope (1 / 2)) hs.1 hA.cont hA.deriv fun x hx =>
    slope_upper he zero_le_one le_rfl
      (C.near _ (hb x ⟨hx.1, hx.2.le.trans hs.2⟩) _) (hA.fut x hx)
  rw [h0, sub_zero] at h1
  have h2 := time_mono he C hc hb le_rfl hs.1 hs.2
  have h3 := time_mono he C hc hb hs.1 hs.2 le_rfl
  rw [h0, inner_zero_right] at h2
  have h4 : ‖sp e (c s)‖ ^ 2 ≤ slope (1 / 2) ^ 2 * ⟪e, c s⟫ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 := slope_sq_le (ε := 1 / 2) (by norm_num) le_rfl
  rw [norm_sp_sq he] at h4
  have h6 : ‖c s‖ ≤ 2 * ⟪e, c s⟫ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg ⟪e, c s⟫]
  linarith

/-- A causal velocity is controlled by its time component. -/
theorem norm_le_two_time {e : E} (he : ‖e‖ = 1) {u v : E} (h : ‖v - u‖ ≤ 1 / 5 * ‖u‖)
    (hv : Fut e v) : 0 ≤ ⟪e, u⟫ ∧ ‖u‖ ≤ 2 * ⟪e, u⟫ := by
  have h1 := slope_upper he zero_le_one le_rfl h hv
  have h5 := slope_sq_le (ε := 1 / 2) (by norm_num) le_rfl
  have h6 : 1 ≤ slope (1 / 2) := one_le_slope (by norm_num) le_rfl
  have h7 := norm_nonneg (sp e u)
  have h8 : 0 ≤ ⟪e, u⟫ := by
    by_contra hn
    push Not at hn
    nlinarith
  refine ⟨h8, ?_⟩
  have h4 : ‖sp e u‖ ^ 2 ≤ slope (1 / 2) ^ 2 * ⟪e, u⟫ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_sp_sq he] at h4
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg ⟪e, u⟫]

/-- the profile of the perturbation of the curve `c` -/
noncomputable def bump (e : E) (c : ℝ → E) (A s : ℝ) : ℝ := Real.exp (A * (⟪e, c s⟫ + s)) - 1

theorem bump_mem {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1) (h0 : c 0 = 0)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) {A : ℝ} (hA0 : 0 < A) :
    ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ bump e c A s ∧ bump e c A s ≤ bump e c A 1 := by
  intro s hs
  have h1 := time_mono he C hc hb le_rfl hs.1 hs.2
  have h2 := time_mono he C hc hb hs.1 hs.2 le_rfl
  rw [h0, inner_zero_right] at h1
  constructor
  · simp only [bump]
    linarith [Real.one_le_exp (mul_nonneg hA0.le (add_nonneg h1 hs.1))]
  · simp only [bump]
    have : A * (⟪e, c s⟫ + s) ≤ A * (⟪e, c 1⟫ + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 hs.2) hA0.le
    linarith [Real.exp_le_exp.2 this]

theorem bump_zero {e : E} {c : ℝ → E} (h0 : c 0 = 0) (A : ℝ) : bump e c A 0 = 0 := by
  simp [bump, h0]

/-- Pushing a causal curve slightly to the future makes it timelike. -/
theorem perturb {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1)
    (h0 : c 0 = 0) (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) (hwρ : 4 * ⟪e, c 1⟫ < ρ) (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → 2 * ⟪e, c 1⟫ + δ * bump e c A 1 ≤ ρ / 2 →
      ∃ c'' : ℝ → E, CausalCurve e D (fun s => c s + (δ * bump e c A s) • e) c'' 0 1 ∧
        FutS e (c'' 0) ∧ ∀ s ∈ Icc (0:ℝ) 1, ‖c s + (δ * bump e c A s) • e‖ < ρ := by
  set L := max Λ 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  have hΛL : Λ ≤ L := le_max_left _ _
  set A := 8 * (L + 1) with hA
  have hA0 : 0 < A := by positivity
  -- the perturbed curves
  set h : ℝ → ℝ := bump e c A with hh
  have hhd : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt h
      (A * (⟪e, c' s⟫ + 1) * Real.exp (A * (⟪e, c s⟫ + s))) (Ici s) s := by
    intro s hs
    have := (((HasDerivWithinAt.inner_const e (hc.deriv s hs)).add
      (hasDerivWithinAt_id s (Ici s))).const_mul A).exp.sub_const 1
    exact this.congr_deriv (mul_comm _ _)
  have hhc : ContinuousOn h (Icc 0 1) := by
    have hi : ContinuousOn (fun s => ⟪e, c s⟫) (Icc 0 1) := continuousOn_const.inner hc.cont
    exact (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hi.add continuousOn_id))).sub continuousOn_const
  have hh0 : h 0 = 0 := bump_zero h0 A
  have hhm : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ h s ∧ h s ≤ h 1 := bump_mem he C hc h0 hb hA0
  have hcn : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ ≤ 2 * ⟪e, c 1⟫ := fun s hs => norm_le_time he C hc h0 hb hs
  refine ⟨A, hA0, ?_⟩
  · intro δ hδ hδ1
    have hnc : ∀ s ∈ Icc (0:ℝ) 1, ‖c s + (δ * h s) • e‖ ≤ ρ / 2 := by
      intro s hs
      refine (norm_add_le _ _).trans (le_trans (add_le_add (hcn s hs) ?_) hδ1)
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδ.le (hhm s hs).1)]
      exact mul_le_mul_of_nonneg_left (hhm s hs).2 hδ.le
    have hfut : ∀ s ∈ Ico (0:ℝ) 1, FutS e (D (c s + (δ * h s) • e)
        (c' s + (δ * (A * (⟪e, c' s⟫ + 1) * Real.exp (A * (⟪e, c s⟫ + s)))) • e)) := by
      intro s hs
      have hs' := Ico_subset_Icc_self hs
      set z := c s + (δ * h s) • e with hz
      obtain ⟨hθ, hcθ⟩ := norm_le_two_time he (C.near _ (hb s hs') (c' s)) (hc.fut s hs)
      set θ := ⟪e, c' s⟫ with hθd
      set X := Real.exp (A * (⟪e, c s⟫ + s)) with hX
      have hX0 : 0 < X := Real.exp_pos _
      set β := δ * (A * (θ + 1) * X) with hβ
      have hβ0 : 0 < β := by positivity
      have hsplit : D z (c' s + β • e) = D (c s) (c' s) + ((D z - D (c s)) (c' s) + D z (β • e)) := by
        rw [map_add, sub_apply]; abel
      rw [hsplit]
      refine (hc.fut s hs).add_futS he (futS_of_near he (β := β) ?_)
      have h1 : ‖D z (β • e) - β • e‖ ≤ 1 / 5 * β := by
        have := C.near z (by linarith [hnc s hs']) (β • e)
        rwa [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hβ0] at this
      have h2 : ‖(D z - D (c s)) (c' s)‖ ≤ β / 4 := by
        have h3 := hΛ z (c s) (hnc s hs') (by linarith [hcn s hs'])
        have h4 : ‖z - c s‖ = δ * h s := by
          rw [hz, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hδ.le (hhm s hs').1)]
        rw [h4] at h3
        have h5 : 0 ≤ δ * h s := mul_nonneg hδ.le (hhm s hs').1
        have h6 : δ * h s ≤ δ * X :=
          mul_le_mul_of_nonneg_left (by simp only [hh, bump]; linarith) hδ.le
        calc _ ≤ ‖D z - D (c s)‖ * ‖c' s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (L * (δ * X)) * (2 * θ) := by
              refine mul_le_mul (h3.trans ?_) hcθ (norm_nonneg _) (by positivity)
              exact mul_le_mul hΛL h6 h5 hL0
          _ ≤ (L + 1) * (δ * X) * (2 * (θ + 1)) := by
              have : 0 ≤ δ * X := by positivity
              gcongr <;> linarith
          _ = β / 4 := by rw [hβ, hA]; ring
      calc ‖(D z - D (c s)) (c' s) + D z (β • e) - β • e‖
          = ‖(D z - D (c s)) (c' s) + (D z (β • e) - β • e)‖ := by rw [add_sub_assoc]
        _ ≤ β / 4 + 1 / 5 * β := (norm_add_le _ _).trans (add_le_add h2 h1)
        _ < β / 2 := by linarith
    have hcc : CausalCurve e D (fun s => c s + (δ * h s) • e)
        (fun s => c' s + (δ * (A * (⟪e, c' s⟫ + 1) * Real.exp (A * (⟪e, c s⟫ + s)))) • e) 0 1 := by
      refine ⟨hc.cont.add ((continuousOn_const.mul hhc).smul continuousOn_const), fun s hs => ?_,
        fun s hs => (hfut s hs).fut⟩
      exact (hc.deriv s hs).add (((hhd s hs).const_mul δ).smul_const e)
    have hv : FutS e (c' 0 + (δ * (A * (⟪e, c' 0⟫ + 1) * Real.exp (A * (⟪e, c 0⟫ + 0)))) • e) := by
      have := hfut 0 (by simp)
      rwa [h0, hh0, mul_zero, zero_smul, add_zero, C.at_zero he hρ, ← h0] at this
    exact ⟨_, hcc, hv, fun s hs => (hnc s hs).trans_lt (by linarith)⟩

/-- **Step 4.** Every causal curve from `0` to a timelike `w` lies in the boosted ball of `w`,
including curves that start or run along light cones. -/
theorem confine {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1)
    (h0 : c 0 = 0) (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) (hw : FutS e (c 1))
    (hwρ : 4 * ⟪e, c 1⟫ < ρ) : ∀ r ∈ Icc (0:ℝ) 1, relsq e (c 1) (c r) ≤ 1 := by
  have hρ : 0 < ρ := by linarith [hw.2]
  obtain ⟨A, hA0, hper⟩ := perturb he C hΛ hc h0 hb hwρ hρ
  set h : ℝ → ℝ := bump e c A with hh
  have hh0 : h 0 = 0 := bump_zero h0 A
  have hhm : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ h s ∧ h s ≤ h 1 := bump_mem he C hc h0 hb hA0
  have key : ∀ δ : ℝ, 0 < δ → 2 * ⟪e, c 1⟫ + δ * h 1 ≤ ρ / 2 → 4 * (⟪e, c 1⟫ + δ * h 1) ≤ ρ →
      ∀ r ∈ Icc (0:ℝ) 1, relsq e (c 1 + (δ * h 1) • e) (c r + (δ * h r) • e) ≤ 1 := by
    intro δ hδ hδ1 hδ2
    obtain ⟨c'', hcc, hv, hnc⟩ := hper δ hδ hδ1
    refine (confine_timelike he C hcc (by simp [h0, hh0]) hnc hv ?_).2
    simpa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he] using hδ2
  intro r hr
  have hcont : ContinuousAt (fun δ : ℝ => relsq e (c 1 + (δ * h 1) • e) (c r + (δ * h r) • e)) 0 := by
    have hm : ∀ {u v : ℝ → E}, Continuous u → Continuous v → Continuous fun x => mink e (u x) (v x) :=
      fun hu hv => (continuous_mink e).comp (hu.prodMk hv)
    have h1 : Continuous fun δ : ℝ => c 1 + (δ * h 1) • e := by fun_prop
    have h2 : Continuous fun δ : ℝ => c r + (δ * h r) • e := by fun_prop
    have h3 : mink e (c 1 + (0 * h 1) • e) (c 1 + (0 * h 1) • e) ≠ 0 := by simpa using hw.1.ne
    unfold relsq
    exact ((hm h2 h2).continuousAt.div (hm h1 h1).neg.continuousAt (neg_ne_zero.2 h3)).add
      ((continuous_const.mul ((hm h1 h2).pow 2)).continuousAt.div
        ((hm h1 h1).pow 2).continuousAt (pow_ne_zero 2 h3))
  have hlim : Tendsto (fun δ : ℝ => relsq e (c 1 + (δ * h 1) • e) (c r + (δ * h r) • e))
      (𝓝[>] 0) (𝓝 (relsq e (c 1) (c r))) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  refine le_of_tendsto hlim ?_
  have hh1 := (hhm 1 (by simp)).1
  have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 2 * ⟪e, c 1⟫ + δ * h 1 < ρ / 2 := by
    have : Continuous fun δ : ℝ => 2 * ⟪e, c 1⟫ + δ * h 1 := by fun_prop
    exact nhdsWithin_le_nhds ((this.tendsto 0).eventually_lt_const (by simp only [zero_mul]; linarith))
  have e2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 4 * (⟪e, c 1⟫ + δ * h 1) < ρ := by
    have : Continuous fun δ : ℝ => 4 * (⟪e, c 1⟫ + δ * h 1) := by fun_prop
    exact nhdsWithin_le_nhds ((this.tendsto 0).eventually_lt_const (by simp only [zero_mul]; linarith))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with δ h1 h2 h3
  exact key δ h3 h1.le h2.le r hr

/-- **The outer cone.** -/
theorem diamond_subset {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    {f : E} (hf : UnitFut e f) {T : ℝ} (hT : 0 < T) (hw : 4 * ⟪e, T • f⟫ < ρ) {x : E}
    (hx : x ∈ Diamond e D ρ (T • f)) :
    lor e f x ∈ dcone e (slope (8 * k * ⟪e, T • f⟫ ^ 2)) T := by
  obtain ⟨c, c', hc, h0, h1, hb, r, hr, rfl⟩ := hx
  have hrel := confine he C hΛ hc h0 hb (by rw [h1]; exact hf.futS.smul hT) (by rw [h1]; exact hw)
  have := improve he C hc h0 hb hf hT h1 (by rw [h1]; exact hw.le) (fun r hr => ?_) r hr
  · rwa [h1] at this
  · have h2 := hrel r hr
    rw [h1, relsq_eq he hf hT, div_le_one (by positivity)] at h2
    exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

/-! ### The inner cone -/

theorem dcone_convex {e : E} (m τ : ℝ) : Convex ℝ (dcone e m τ) := by
  intro x hx y hy a b ha hb hab
  have h1 : ‖sp e (a • x + b • y)‖ ≤ a * ‖sp e x‖ + b * ‖sp e y‖ := by
    rw [sp_add, sp_smul, sp_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
  have h2 : ⟪e, a • x + b • y⟫ = a * ⟪e, x⟫ + b * ⟪e, y⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  constructor
  · rw [h2]
    linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · rw [h2]
    have h3 : m * (τ - (a * ⟪e, x⟫ + b * ⟪e, y⟫)) =
        a * (m * (τ - ⟪e, x⟫)) + b * (m * (τ - ⟪e, y⟫)) := by
      have : τ = a * τ + b * τ := by rw [← add_mul, hab, one_mul]
      linear_combination m * this
    rw [h3]
    linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]

/-- the broken line `0 → x → w` -/
noncomputable def broken (x w : E) (s : ℝ) : E :=
  if s ≤ 1 / 2 then (2 * s) • x else x + (2 * s - 1) • (w - x)

theorem broken_cont (x w : E) : Continuous (broken x w) := by
  unfold broken
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  rintro s rfl
  norm_num

theorem broken_deriv (x w : E) (s : ℝ) : HasDerivWithinAt (broken x w)
    (if s < 1 / 2 then (2:ℝ) • x else (2:ℝ) • (w - x)) (Ici s) s := by
  split_ifs with h
  · have h1 : HasDerivAt (fun s : ℝ => (2 * s) • x) ((2:ℝ) • x) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).smul_const x
    refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Iio_mem_nhds h] with r hr
    have : r ≤ 1 / 2 := le_of_lt hr
    simp only [broken, ite_eq_left this]
  · push Not at h
    have h1 : HasDerivAt (fun s : ℝ => x + (2 * s - 1) • (w - x)) ((2:ℝ) • (w - x)) s := by
      simpa using ((((hasDerivAt_id s).const_mul 2).sub_const 1).smul_const (w - x)).const_add x
    have hval : ∀ r, 1 / 2 ≤ r → broken x w r = x + (2 * r - 1) • (w - x) := by
      intro r hr
      rcases hr.eq_or_lt with h2 | h2
      · rw [← h2]; norm_num [broken]
      · simp only [broken, ite_eq_right (not_le.2 h2)]
    exact h1.hasDerivWithinAt.congr (fun r hr => hval r (h.trans hr)) (hval s h)

/-- **The inner cone.** -/
theorem subset_diamond {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {f : E} (hf : UnitFut e f) {T : ℝ} (hT : 0 < T) (hw : 4 * ⟪e, T • f⟫ < ρ) {x : E}
    (hx : lor e f x ∈ dcone e (slope (8 * k * ⟪e, T • f⟫ ^ 2))⁻¹ T) :
    x ∈ Diamond e D ρ (T • f) := by
  have hγ := hf.2
  have hk := C.k_nonneg
  have hwt : ⟪e, T • f⟫ = T * ⟪e, f⟫ := real_inner_smul_right _ _ _
  have hw0 : 0 < ⟪e, T • f⟫ := by rw [hwt]; positivity
  set a := 16 * k * ⟪e, T • f⟫ ^ 2 with ha
  have haε : 8 * k * ⟪e, T • f⟫ ^ 2 = a / 2 := by rw [ha]; ring
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    have h1 : (4 * ⟪e, T • f⟫) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hw.le 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hk, C.small]
  rw [haε] at hx
  set m := slope (a / 2) with hm
  have hm1 : 1 ≤ m := one_le_slope (by linarith) (by linarith)
  have hm0 : 0 < m := by linarith
  have hmi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hcv := dcone_convex (e := e) m⁻¹ T
  have h0c : (0:E) ∈ dcone e m⁻¹ T := by
    simp only [dcone, mem_ofPred_eq, sp, inner_zero_right, zero_smul, sub_zero, norm_zero]
    exact ⟨by simp, by positivity⟩
  have hTc : T • e ∈ dcone e m⁻¹ T := by
    simp only [dcone, mem_ofPred_eq, sp_smul, sp_self he, smul_zero, norm_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    exact ⟨by positivity, by simp⟩
  set y := lor e f x with hy
  have hlw : lor e f (T • f) = T • e := by rw [map_smul, lor_f he hf]
  have hyc : ∀ s ∈ Icc (0:ℝ) 1, broken y (T • e) s ∈ dcone e m⁻¹ T := by
    intro s hs
    unfold broken
    split_ifs with h
    · have := hcv h0c hx (a := 1 - 2 * s) (b := 2 * s) (by linarith) (by linarith [hs.1]) (by ring)
      simpa using this
    · push Not at h
      have := hcv hx hTc (a := 1 - (2 * s - 1)) (b := 2 * s - 1) (by linarith [hs.2]) (by linarith)
        (by ring)
      convert this using 1
      module
  have hlb : ∀ s, lor e f (broken x (T • f) s) = broken y (T • e) s := by
    intro s
    unfold broken
    split_ifs
    · rw [map_smul]
    · rw [map_add, map_smul, map_sub, hlw]
  have hyn : ∀ s ∈ Icc (0:ℝ) 1, ‖lor e f (broken x (T • f) s)‖ ≤ T := fun s hs => by
    rw [hlb]
    refine dcone_norm_le he (inv_pos.2 hm0) ?_ (hyc s hs)
    nlinarith [inv_pos.2 hm0]
  have hbn : ∀ s ∈ Icc (0:ℝ) 1, ‖broken x (T • f) s‖ < ρ := by
    intro s hs
    have h1 := lor_norm_le he hf (lor e f (broken x (T • f) s))
    rw [lor_lor he hf] at h1
    have h2 : 2 * ⟪e, f⟫ * ‖lor e f (broken x (T • f) s)‖ ≤ 2 * ⟪e, f⟫ * T :=
      mul_le_mul_of_nonneg_left (hyn s hs) (by positivity)
    rw [hwt] at hw hw0
    linarith
  -- a vector of small slope in the rest frame is causal along the line
  have hcaus : ∀ s ∈ Icc (0:ℝ) 1, ∀ u, m * ‖sp e (lor e f u)‖ ≤ ⟪e, lor e f u⟫ →
      Fut e (D (broken x (T • f) s) u) := by
    intro s hs u hu
    have h1 : 4 * ⟪e, f⟫ ^ 2 * k * ‖lor e f (broken x (T • f) s)‖ ^ 2 ≤ a := by
      have : ‖lor e f (broken x (T • f) s)‖ ^ 2 ≤ T ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hyn s hs) 2
      calc _ ≤ 4 * ⟪e, f⟫ ^ 2 * k * T ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ a := by rw [ha, hwt]; nlinarith [mul_nonneg hk (sq_nonneg (T * ⟪e, f⟫))]
    have h2 := C.boost f hf _ (hbn s hs) (h1.trans ha1) (lor e f u)
    rw [lor_lor he hf] at h2
    refine (lor_fut_iff he hf).1 (slope_lower he ha0 ha1 (h2.trans ?_) hu)
    gcongr
  have hx1 : m * ‖sp e (lor e f x)‖ ≤ ⟪e, lor e f x⟫ := by
    have := mul_le_mul_of_nonneg_left hx.1 hm0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at this
  have hx2 : m * ‖sp e (lor e f (T • f - x))‖ ≤ ⟪e, lor e f (T • f - x)⟫ := by
    have := mul_le_mul_of_nonneg_left hx.2 hm0.le
    rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at this
    rw [map_sub, hlw, sp_sub, sp_smul, sp_self he, smul_zero, zero_sub, norm_neg, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    simpa using this
  have hfs : ∀ {u : E}, Fut e u → Fut e ((2:ℝ) • u) := fun h => by
    refine ⟨?_, ?_⟩
    · rw [mink_smul_left, mink_smul_right]; linarith [h.1]
    · rw [real_inner_smul_right]; linarith [h.2]
  refine ⟨broken x (T • f), fun s => if s < 1 / 2 then (2:ℝ) • x else (2:ℝ) • (T • f - x),
    ⟨(broken_cont _ _).continuousOn, fun s _ => broken_deriv _ _ s, fun s hs => ?_⟩,
    by simp [broken], ?_, hbn,
    1 / 2, by constructor <;> norm_num, by simp [broken]⟩
  · have hs' := Ico_subset_Icc_self hs
    split_ifs
    · rw [map_smul]; exact hfs (hcaus s hs' _ hx1)
    · rw [map_smul]; exact hfs (hcaus s hs' _ hx2)
  · norm_num [broken]

end CausalVolume
