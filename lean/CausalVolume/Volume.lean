import CausalVolume.Curvature
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of the diamond (step 5)
-/

open scoped RealInnerProductSpace ENNReal
open Set MeasureTheory Module

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- the unit double cone, i.e. the flat diamond of proper time `1` -/
def unitDiamond (e : E) : Set E := dcone e 1 1

/-- volume element of the metric with coframe `D z` -/
noncomputable def dens (D : E → E →L[ℝ] E) (z : E) : ℝ := |LinearMap.det (D z : E →ₗ[ℝ] E)|

/-- volume of the causal diamond `J(0, w)` -/
noncomputable def diamondVol (e : E) (D : E → E →L[ℝ] E) (ρ : ℝ) (w : E) : ℝ≥0∞ :=
  ∫⁻ z in Diamond e D ρ w, ENNReal.ofReal (dens D z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_dcone (e : E) (m τ : ℝ) : IsClosed (dcone e m τ) := by
  have h1 : Continuous (sp e) := by unfold sp; fun_prop
  have h2 : Continuous fun z => ‖sp e z‖ := h1.norm
  have h3 : Continuous fun z : E => ⟪e, z⟫ := by fun_prop
  change IsClosed ({z | ‖sp e z‖ ≤ m * ⟪e, z⟫} ∩ {z | ‖sp e z‖ ≤ m * (τ - ⟪e, z⟫)})
  exact (isClosed_le h2 (continuous_const.mul h3)).inter
    (isClosed_le h2 (continuous_const.mul (continuous_const.sub h3)))

/-- `u ↦ T (m u + (1 - m) ⟪e,u⟫ e)`, which maps the unit double cone to the one of slope `m` -/
noncomputable def cscale (e : E) (m T : ℝ) : E →ₗ[ℝ] E :=
  (T * m) • LinearMap.transvection (innerSL ℝ e).toLinearMap ((m⁻¹ - 1) • e)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cscale_apply (e : E) {m : ℝ} (hm : m ≠ 0) (T : ℝ) (u : E) :
    cscale e m T u = T • (m • u + ((1 - m) * ⟪e, u⟫) • e) := by
  simp only [cscale, LinearMap.smul_apply, LinearMap.transvection.apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_add, smul_smul]
  congr 2
  field_simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem det_cscale {e : E} (he : ‖e‖ = 1) {m : ℝ} (hm : m ≠ 0) (T : ℝ) {n : ℕ}
    (hn : finrank ℝ E = n + 1) : LinearMap.det (cscale e m T) = T ^ (n + 1) * m ^ n := by
  rw [cscale, LinearMap.det_smul, LinearMap.transvection.det, hn]
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  field_simp
  ring

theorem volume_dcone {e : E} (he : ‖e‖ = 1) {m T : ℝ} (hm : 0 < m) (hT : 0 < T) {n : ℕ}
    (hn : finrank ℝ E = n + 1) :
    volume (dcone e m T) = ENNReal.ofReal (T ^ (n + 1) * m ^ n) * volume (unitDiamond e) := by
  have hdet := det_cscale he hm.ne' T hn
  have hpos : 0 < T ^ (n + 1) * m ^ n := by positivity
  have hpre : cscale e m T ⁻¹' dcone e m T = unitDiamond e := by
    ext u
    have h1 : ⟪e, cscale e m T u⟫ = T * ⟪e, u⟫ := by
      rw [cscale_apply e hm.ne']
      simp only [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, he]
      ring
    have h2 : ‖sp e (cscale e m T u)‖ = T * (m * ‖sp e u‖) := by
      rw [cscale_apply e hm.ne', sp_smul, sp_add, sp_smul, sp_smul, sp_self he, smul_zero, add_zero,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT, abs_of_pos hm]
    simp only [mem_preimage, dcone, unitDiamond, mem_ofPred_eq, h1, h2]
    have h3 : m * (T * ⟪e, u⟫) = T * (m * ⟪e, u⟫) := by ring
    have h4 : m * (T - T * ⟪e, u⟫) = T * (m * (1 - ⟪e, u⟫)) := by ring
    rw [h3, h4, mul_le_mul_iff_right₀ hT, mul_le_mul_iff_right₀ hT, mul_le_mul_iff_right₀ hm,
      mul_le_mul_iff_right₀ hm, one_mul, one_mul]
  have h := Measure.addHaar_preimage_linearMap (volume : Measure E) (f := cscale e m T)
    (by rw [hdet]; exact hpos.ne') (dcone e m T)
  rw [hpre, hdet, abs_of_pos (inv_pos.2 hpos)] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one,
    one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem det_lor {e f : E} (he : ‖e‖ = 1) (hf : UnitFut e f) :
    LinearMap.det (lor e f : E →ₗ[ℝ] E) * LinearMap.det (lor e f : E →ₗ[ℝ] E) = 1 := by
  rw [← LinearMap.det_comp]
  have : (lor e f : E →ₗ[ℝ] E) ∘ₗ (lor e f : E →ₗ[ℝ] E) = LinearMap.id := by
    ext x; exact lor_lor he hf x
  rw [this, LinearMap.det_id]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_det_lor {e f : E} (he : ‖e‖ = 1) (hf : UnitFut e f) :
    |LinearMap.det (lor e f : E →ₗ[ℝ] E)| = 1 := by
  have h := det_lor he hf
  have h2 : |LinearMap.det (lor e f : E →ₗ[ℝ] E)| * |LinearMap.det (lor e f : E →ₗ[ℝ] E)| = 1 := by
    rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg (LinearMap.det (lor e f : E →ₗ[ℝ] E))]

/-- Lorentz maps preserve volume. -/
theorem volume_lor_preimage {e f : E} (he : ‖e‖ = 1) (hf : UnitFut e f) (S : Set E) :
    volume (lor e f ⁻¹' S) = volume S := by
  have h := Measure.addHaar_preimage_linearMap (volume : Measure E) (f := (lor e f : E →ₗ[ℝ] E))
    (left_ne_zero_of_mul_eq_one (det_lor he hf)) S
  rw [abs_inv, abs_det_lor he hf, inv_one, ENNReal.ofReal_one, one_mul] at h
  exact h

/-- Determinant of a map close to the identity. -/
theorem det_near {A : E →L[ℝ] E} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (h : ∀ u, ‖A u - u‖ ≤ δ * ‖u‖) :
    (1 - δ) ^ finrank ℝ E ≤ |LinearMap.det (A : E →ₗ[ℝ] E)| ∧
      |LinearMap.det (A : E →ₗ[ℝ] E)| ≤ (1 + δ) ^ finrank ℝ E := by
  have hup : ∀ u, ‖A u‖ ≤ (1 + δ) * ‖u‖ := fun u => by
    have := norm_add_le (A u - u) u
    rw [sub_add_cancel] at this
    linarith [h u]
  have hlo : ∀ u, (1 - δ) * ‖u‖ ≤ ‖A u‖ := fun u => by
    have := norm_sub_le (A u) (A u - u)
    rw [sub_sub_cancel] at this
    linarith [h u]
  have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h2 := hlo u
    have h3 : A u = 0 := hu
    rw [h3, norm_zero] at h2
    have := norm_nonneg u
    exact norm_eq_zero.1 (by nlinarith)
  have hsurj := LinearMap.surjective_of_injective hinj
  have hb0 : volume (Metric.ball (0:E) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hbt : volume (Metric.ball (0:E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have him := Measure.addHaar_image_continuousLinearMap (volume : Measure E) A (Metric.ball 0 1)
  constructor
  · have hsub : Metric.ball (0:E) (1 - δ) ⊆ A '' Metric.ball 0 1 := by
      intro w hw
      obtain ⟨u, hu⟩ := hsurj w
      have hu' : A u = w := hu
      refine ⟨u, ?_, hu'⟩
      rw [mem_ball_zero_iff] at hw ⊢
      have := hlo u
      rw [hu'] at this
      by_contra hge
      push Not at hge
      nlinarith
    have h2 := measure_mono (μ := (volume : Measure E)) hsub
    rw [him, Measure.addHaar_ball_of_pos _ _ (by linarith : (0:ℝ) < 1 - δ)] at h2
    have h3 := (ENNReal.mul_le_mul_iff_left hb0 hbt).1 h2
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h3
  · have hsub : A '' Metric.ball 0 1 ⊆ Metric.ball (0:E) (1 + δ) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff] at hu ⊢
      have := hup u
      nlinarith
    have h2 := measure_mono (μ := (volume : Measure E)) hsub
    rw [him, Measure.addHaar_ball_of_pos _ _ (by linarith : (0:ℝ) < 1 + δ)] at h2
    have h3 := (ENNReal.mul_le_mul_iff_left hb0 hbt).1 h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- The volume element is close to `1` in the boosted ball. -/
theorem dens_near {e f : E} (he : ‖e‖ = 1) (hf : UnitFut e f) {D : E → E →L[ℝ] E} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {z : E}
    (h : ∀ u, ‖lor e f (D z (lor e f u)) - u‖ ≤ a / 5 * ‖u‖) :
    √(1 - a / 2) ^ finrank ℝ E ≤ dens D z ∧ dens D z ≤ √(1 + a / 2) ^ finrank ℝ E := by
  have h1 := det_near (A := (lor e f).comp ((D z).comp (lor e f))) (δ := a / 5) (by positivity)
    (by linarith) h
  have h2 : LinearMap.det (((lor e f).comp ((D z).comp (lor e f)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.det (D z : E →ₗ[ℝ] E) := by
    have h3 : (((lor e f).comp ((D z).comp (lor e f)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (lor e f : E →ₗ[ℝ] E) ∘ₗ (D z : E →ₗ[ℝ] E) ∘ₗ (lor e f : E →ₗ[ℝ] E) := rfl
    rw [h3, LinearMap.det_comp, LinearMap.det_comp]
    linear_combination (LinearMap.det (D z : E →ₗ[ℝ] E)) * det_lor he hf
  rw [h2] at h1
  constructor
  · refine le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _) h1.1
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  · refine le_trans h1.2 (pow_le_pow_left₀ (by linarith) ?_ _)
    exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- **Step 5.** The two-sided volume bound, with `ε = 8 k (w⁰)²`. -/
theorem volume_bounds {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    {f : E} (hf : UnitFut e f) {T : ℝ} (hT : 0 < T) (hw : 4 * ⟪e, T • f⟫ < ρ) {n : ℕ}
    (hn : finrank ℝ E = n + 1) {ε : ℝ} (hε : ε = 8 * k * ⟪e, T • f⟫ ^ 2) :
    ENNReal.ofReal (√(1 - ε) ^ (n + 1) * (T ^ (n + 1) * (slope ε)⁻¹ ^ n)) * volume (unitDiamond e)
      ≤ diamondVol e D ρ (T • f) ∧
    diamondVol e D ρ (T • f) ≤
      ENNReal.ofReal (√(1 + ε) ^ (n + 1) * (T ^ (n + 1) * slope ε ^ n)) *
        volume (unitDiamond e) := by
  have hγ := hf.2
  have hk := C.k_nonneg
  have hwt : ⟪e, T • f⟫ = T * ⟪e, f⟫ := real_inner_smul_right _ _ _
  have hw0 : 0 < ⟪e, T • f⟫ := by rw [hwt]; positivity
  set a := 16 * k * ⟪e, T • f⟫ ^ 2 with ha
  have haε : ε = a / 2 := by rw [hε, ha]; ring
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    have h1 : (4 * ⟪e, T • f⟫) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hw.le 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hk, C.small]
  have hm1 : 1 ≤ slope ε := one_le_slope (by linarith) (by linarith)
  have hm0 : 0 < slope ε := by linarith
  have hm3 : slope ε ^ 2 ≤ 3 := slope_sq_le (by linarith) (by linarith)
  have hmi3 : (slope ε)⁻¹ ^ 2 ≤ 3 := by
    have := inv_le_one_of_one_le₀ hm1
    nlinarith [inv_pos.2 hm0]
  -- the volume element on a double cone
  have hdens : ∀ m, 0 < m → m ^ 2 ≤ 3 → ∀ z ∈ lor e f ⁻¹' dcone e m T,
      √(1 - ε) ^ (n + 1) ≤ dens D z ∧ dens D z ≤ √(1 + ε) ^ (n + 1) := by
    intro m hm hm2 z hz
    have h1 : ‖lor e f z‖ ≤ T := dcone_norm_le he hm hm2 hz
    have h2 : ‖z‖ < ρ := by
      have h3 := lor_norm_le he hf (lor e f z)
      rw [lor_lor he hf] at h3
      have h4 : 2 * ⟪e, f⟫ * ‖lor e f z‖ ≤ 2 * ⟪e, f⟫ * T :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [hwt] at hw hw0
      linarith
    have h5 : 4 * ⟪e, f⟫ ^ 2 * k * ‖lor e f z‖ ^ 2 ≤ a := by
      have : ‖lor e f z‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc _ ≤ 4 * ⟪e, f⟫ ^ 2 * k * T ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ a := by rw [ha, hwt]; nlinarith [mul_nonneg hk (sq_nonneg (T * ⟪e, f⟫))]
    have := dens_near he hf (D := D) ha0 ha1 (z := z) fun u =>
      (C.boost f hf z h2 (h5.trans ha1) u).trans (by gcongr)
    rwa [hn, ← haε] at this
  have hmeas : ∀ m, MeasurableSet (lor e f ⁻¹' dcone e m T) := fun m =>
    ((isClosed_dcone e m T).preimage (lor e f).continuous).measurableSet
  have hvol : ∀ m, 0 < m → volume (lor e f ⁻¹' dcone e m T) =
      ENNReal.ofReal (T ^ (n + 1) * m ^ n) * volume (unitDiamond e) := fun m hm => by
    rw [volume_lor_preimage he hf, volume_dcone he hm hT hn]
  constructor
  · have hsub : lor e f ⁻¹' dcone e (slope ε)⁻¹ T ⊆ Diamond e D ρ (T • f) := fun x hx =>
      subset_diamond he C hf hT hw (by rw [← hε]; exact hx)
    calc _ = ENNReal.ofReal (√(1 - ε) ^ (n + 1)) * volume (lor e f ⁻¹' dcone e (slope ε)⁻¹ T) := by
          rw [hvol _ (inv_pos.2 hm0), ENNReal.ofReal_mul (p := √(1 - ε) ^ (n + 1)) (by positivity),
            mul_assoc]
      _ = ∫⁻ _ in lor e f ⁻¹' dcone e (slope ε)⁻¹ T, ENNReal.ofReal (√(1 - ε) ^ (n + 1)) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in lor e f ⁻¹' dcone e (slope ε)⁻¹ T, ENNReal.ofReal (dens D z) :=
          setLIntegral_mono' (hmeas _) fun z hz =>
            ENNReal.ofReal_le_ofReal (hdens _ (inv_pos.2 hm0) hmi3 z hz).1
      _ ≤ _ := lintegral_mono_set hsub
  · have hsub : Diamond e D ρ (T • f) ⊆ lor e f ⁻¹' dcone e (slope ε) T := fun x hx => by
      have := diamond_subset he C hΛ hf hT hw hx
      rwa [← hε] at this
    calc _ ≤ ∫⁻ z in lor e f ⁻¹' dcone e (slope ε) T, ENNReal.ofReal (dens D z) :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ _ in lor e f ⁻¹' dcone e (slope ε) T, ENNReal.ofReal (√(1 + ε) ^ (n + 1)) :=
          setLIntegral_mono' (hmeas _) fun z hz =>
            ENNReal.ofReal_le_ofReal (hdens _ hm0 hm3 z hz).2
      _ = ENNReal.ofReal (√(1 + ε) ^ (n + 1)) * volume (lor e f ⁻¹' dcone e (slope ε) T) :=
          setLIntegral_const _ _
      _ = _ := by rw [hvol _ hm0, ENNReal.ofReal_mul (p := √(1 + ε) ^ (n + 1)) (by positivity),
        mul_assoc]

/-! ### Real-valued form and (G2) -/

/-- the constant `c_d`: the volume of the flat diamond of proper time `1` -/
noncomputable def flatConst (e : E) : ℝ := (volume (unitDiamond e)).toReal

theorem volume_unitDiamond_ne_top {e : E} (he : ‖e‖ = 1) : volume (unitDiamond e) ≠ ∞ := by
  have : unitDiamond e ⊆ Metric.closedBall 0 1 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    exact dcone_norm_le he one_pos (by norm_num) hz
  exact ((measure_mono this).trans_lt measure_closedBall_lt_top).ne

theorem flatConst_pos {e : E} (he : ‖e‖ = 1) : 0 < flatConst e := by
  refine ENNReal.toReal_pos ?_ (volume_unitDiamond_ne_top he)
  have hsub : Metric.ball ((1 / 2 : ℝ) • e) (1 / 4) ⊆ unitDiamond e := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    have h1 : sp e z = sp e (z - (1 / 2 : ℝ) • e) := by
      rw [sp_sub, sp_smul, sp_self he, smul_zero, sub_zero]
    have h2 := abs_le.1 (abs_real_inner_le_norm e (z - (1 / 2 : ℝ) • e))
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at h2
    have h3 := norm_sp_le he (z - (1 / 2 : ℝ) • e)
    rw [← h1] at h3
    constructor <;> linarith [h2.1, h2.2]
  exact ((Metric.measure_ball_pos _ _ (by norm_num)).trans_le (measure_mono hsub)).ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem one_add_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (N : ℕ) :
    (1 + x) ^ N ≤ 1 + x * (2 ^ N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : (1:ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x),
      mul_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem factor_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (n : ℕ) :
    1 - 4 ^ (n + 1) * ε ≤ √(1 - ε) ^ (n + 1) * (slope ε)⁻¹ ^ n ∧
      √(1 + ε) ^ (n + 1) * slope ε ^ n ≤ 1 + 4 ^ (n + 1) * ε := by
  have hm1 := one_le_slope h0 h1
  have hs := slope_sq h0 h1
  have h2 : slope ε ≤ 1 + 2 * ε := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h3 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg h0 (sub_nonneg.2 h3)]
  have e1 : (4:ℝ) ^ (n + 1) = 2 * 2 ^ (2 * n + 1) := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  constructor
  · have h3 : 1 - 2 * ε ≤ √(1 - ε) := Real.le_sqrt_of_sq_le (by nlinarith)
    have h4 : 1 - 2 * ε ≤ (slope ε)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
    have h5 := one_add_mul_le_pow (a := -(2 * ε)) (by linarith) (2 * n + 1)
    have h6 : (1 - 2 * ε) ^ (2 * n + 1) ≤ √(1 - ε) ^ (n + 1) * (slope ε)⁻¹ ^ n := by
      have h0' : 0 ≤ 1 - 2 * ε := by linarith
      calc _ = (1 - 2 * ε) ^ (n + 1) * (1 - 2 * ε) ^ n := by rw [← pow_add]; congr 1; ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ h0' h3 _) (pow_le_pow_left₀ h0' h4 _)
          (pow_nonneg h0' _) (by positivity)
    have h7 : (2 * n + 1 : ℝ) ≤ 2 ^ (2 * n + 1) := by
      have := (Nat.lt_two_pow_self (n := 2 * n + 1)).le
      exact_mod_cast this
    rw [e1]
    push_cast at h5
    rw [← sub_eq_add_neg] at h5
    nlinarith [mul_le_mul_of_nonneg_right h7 h0]
  · have h3 : √(1 + ε) ≤ 1 + 2 * ε := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h6 : √(1 + ε) ^ (n + 1) * slope ε ^ n ≤ (1 + 2 * ε) ^ (2 * n + 1) := by
      calc _ ≤ (1 + 2 * ε) ^ (n + 1) * (1 + 2 * ε) ^ n :=
            mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 _)
              (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _) (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; ring
    have h7 := one_add_pow_le (x := 2 * ε) (by linarith) (by linarith) (2 * n + 1)
    rw [e1]
    nlinarith

/-- **(G2) in normal coordinates.** `w` is the endpoint, `⟪e, w⟫` its height, `√(-mink e w w)` the
proper time. The constant is `K = 8 · 4^d · k`. -/
theorem G2_of_chart {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    {w : E} (hw : FutS e w) (hwρ : 4 * ⟪e, w⟫ < ρ) :
    diamondVol e D ρ w ≠ ∞ ∧
    |(diamondVol e D ρ w).toReal - flatConst e * √(-mink e w w) ^ finrank ℝ E| ≤
      8 * 4 ^ finrank ℝ E * k * ⟪e, w⟫ ^ 2 * (flatConst e * √(-mink e w w) ^ finrank ℝ E) := by
  obtain ⟨f, T, hf, hT, rfl, hT2⟩ := hw.exists_unit
  have hτ : √(-mink e (T • f) (T • f)) = T := by rw [← hT2, Real.sqrt_sq hT.le]
  have hne : Nontrivial E := ⟨e, 0, fun h => by simp [h] at he⟩
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = n + 1 := ⟨finrank ℝ E - 1, by have := finrank_pos (R := ℝ) (M := E); omega⟩
  have hk := C.k_nonneg
  have hw0 := hw.2
  set ε := 8 * k * ⟪e, T • f⟫ ^ 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    have h1 : (4 * ⟪e, T • f⟫) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hwρ.le 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hk, C.small]
  obtain ⟨hl, hu⟩ := volume_bounds he C hΛ hf hT hwρ hn hε
  obtain ⟨fl, fu⟩ := factor_bounds hε0 hε1 n
  have hct := volume_unitDiamond_ne_top (e := e) he
  have hcp := flatConst_pos he
  have hfin : diamondVol e D ρ (T • f) ≠ ∞ :=
    (hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hct.lt_top)).ne
  refine ⟨hfin, ?_⟩
  have hs0 : 0 ≤ slope ε := Real.sqrt_nonneg _
  have hl' := ENNReal.toReal_mono hfin hl
  have hu' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hct) hu
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hl' hu'
  rw [hτ, hn]
  change _ * flatConst e ≤ _ at hl'
  change _ ≤ _ * flatConst e at hu'
  have hP : 0 ≤ flatConst e * T ^ (n + 1) := by positivity
  have hl2 := mul_le_mul_of_nonneg_right fl hP
  have hu2 := mul_le_mul_of_nonneg_right fu hP
  have hKe : 8 * 4 ^ (n + 1) * k * ⟪e, T • f⟫ ^ 2 = 4 ^ (n + 1) * ε := by rw [hε]; ring
  rw [hKe, abs_le]
  constructor <;> nlinarith

end CausalVolume
