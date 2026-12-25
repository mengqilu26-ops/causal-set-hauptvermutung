import CausalVolume.Frame
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Causal curves stay in the boosted ball (step 4, continuity argument)

The continuity argument is run along a single causal curve `c`, in the rest frame of `c s`, with
`s` as the parameter. So it needs neither global hyperbolicity nor closedness of `J`.
-/

open scoped RealInnerProductSpace Topology
open Set Filter

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- What the estimates give for the coframe `D` in normal coordinates on the ball of radius `ρ`.
These properties are PROVED for normal coordinates in `Curvature.lean`. -/
structure Chart (e : E) (D : E → E →L[ℝ] E) (ρ k : ℝ) : Prop where
  k_nonneg : 0 ≤ k
  small : k * ρ ^ 2 ≤ 1
  near : ∀ z, ‖z‖ < ρ → ∀ u, ‖D z u - u‖ ≤ 1 / 5 * ‖u‖
  boost : ∀ f, UnitFut e f → ∀ z, ‖z‖ < ρ → 4 * ⟪e, f⟫ ^ 2 * k * ‖lor e f z‖ ^ 2 ≤ 1 →
    ∀ u, ‖lor e f (D z (lor e f u)) - u‖ ≤ 4 * ⟪e, f⟫ ^ 2 * k * ‖lor e f z‖ ^ 2 / 5 * ‖u‖
  gauss : ∀ z, ‖z‖ < ρ → ∀ u, mink e z (D z u) = mink e z u

/-- The time coordinate does not decrease along a causal curve. -/
theorem time_mono {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {c c' : ℝ → E} {a b : ℝ} (hc : CausalCurve e D c c' a b) (hb : ∀ s ∈ Icc a b, ‖c s‖ < ρ)
    {r s : ℝ} (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) : ⟪e, c r⟫ ≤ ⟪e, c s⟫ := by
  have hA := hc.mono hr hs
  have := cone_bound (e := e) (m := slope (1 / 2)) hrs hA.cont hA.deriv fun x hx =>
    slope_upper he zero_le_one le_rfl
      (C.near _ (hb x ⟨hr.trans hx.1, hx.2.le.trans hs⟩) _) (hA.fut x hx)
  rw [inner_sub_right] at this
  have h1 : 1 ≤ slope (1 / 2) := one_le_slope (by norm_num) (by norm_num)
  have h2 := (norm_nonneg _).trans this
  by_contra h
  push Not at h
  nlinarith

/-- `c s / s`, extended by the initial velocity -/
noncomputable def quot (c c' : ℝ → E) (s : ℝ) : E := if s = 0 then c' 0 else s⁻¹ • c s

theorem smul_quot {c c' : ℝ → E} (h0 : c 0 = 0) (s : ℝ) : s • quot c c' s = c s := by
  unfold quot
  split_ifs with h
  · simp [h, h0]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem quot_cont {c c' : ℝ → E} (h0 : c 0 = 0) (hc : ContinuousOn c (Icc 0 1))
    (hd : HasDerivWithinAt c (c' 0) (Ici 0) 0) : ContinuousOn (quot c c') (Icc 0 1) := by
  intro s hs
  rcases eq_or_ne s 0 with rfl | hne
  · have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hd
    have h2 : Tendsto (quot c c') (𝓝[Ici 0 \ {0}] 0) (𝓝 (quot c c' 0)) := by
      have : quot c c' 0 = c' 0 := by simp [quot]
      rw [this]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx.2
      simp [quot, hx0, _root_.slope, h0]
    have h3 : ContinuousWithinAt (quot c c') (Ici 0 \ {0}) 0 := h2
    rw [continuousWithinAt_sdiff_self] at h3
    exact h3.mono Icc_subset_Ici_self
  · have h1 : ContinuousWithinAt (fun s : ℝ => s⁻¹ • c s) (Icc 0 1) s :=
      (continuousAt_inv₀ hne).continuousWithinAt.smul (hc s hs)
    refine h1.congr_of_eventuallyEq ?_ (by simp [quot, hne])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)] with x hx
    have : x ≠ 0 := hx
    simp [quot, this]

theorem isOpen_futS (e : E) : IsOpen {u : E | FutS e u} := by
  have h1 : Continuous fun u : E => mink e u u := by unfold mink; fun_prop
  have h2 : Continuous fun u : E => ⟪e, u⟫ := by fun_prop
  change IsOpen ({u : E | mink e u u < 0} ∩ {u : E | 0 < ⟪e, u⟫})
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)

theorem FutS.smul {e u : E} (h : FutS e u) {a : ℝ} (ha : 0 < a) : FutS e (a • u) := by
  refine ⟨?_, ?_⟩
  · rw [mink_smul_left, mink_smul_right, ← mul_assoc]
    exact mul_neg_of_pos_of_neg (by positivity) h.1
  · rw [real_inner_smul_right]; exact mul_pos ha h.2

theorem contOn_mink (e : E) {f h : ℝ → E} {S : Set ℝ} (hf : ContinuousOn f S)
    (hh : ContinuousOn h S) : ContinuousOn (fun s => mink e (f s) (h s)) S := by
  unfold mink
  exact (hf.inner hh).sub ((continuousOn_const.mul (continuousOn_const.inner hf)).mul
    (continuousOn_const.inner hh))

theorem hasDeriv_mink {e : E} {c : ℝ → E} {v : E} {s : ℝ} {S : Set ℝ}
    (h1 : HasDerivWithinAt c v S s) :
    HasDerivWithinAt (fun s => mink e (c s) (c s)) (2 * mink e (c s) v) S s := by
  have h2 := HasDerivWithinAt.inner_const e h1
  have h3 := (h1.inner ℝ h1).sub ((h2.const_mul 2).mul h2)
  refine h3.congr_deriv ?_
  unfold mink
  rw [real_inner_comm (c s) v]; ring

theorem le_of_small_slope {x y L : ℝ} (hy : y < 0) (hL : 0 ≤ L)
    (key : ∀ κ : ℝ, 0 < κ → y + κ * L < 0 → x ≤ y + κ * L) : x ≤ y := by
  by_contra h
  push Not at h
  obtain ⟨κ, h1, h2, h3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * L < x - y ∧ κ * L < -y := by
    have hm : 0 < min (x - y) (-y) := lt_min (by linarith) (by linarith)
    refine ⟨min (x - y) (-y) / (L + 1), by positivity, ?_, ?_⟩
    · refine lt_of_lt_of_le ?_ (min_le_left (x - y) (-y))
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    · refine lt_of_lt_of_le ?_ (min_le_right (x - y) (-y))
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  linarith [key κ h1 (by linarith)]

theorem hasDerivAt_affine (M κ a : ℝ) (x : ℝ) : HasDerivAt (fun s : ℝ => M + κ * (s - a)) κ x := by
  have h := (((hasDerivAt_id' x).sub_const a).const_mul κ).const_add M
  rwa [mul_one] at h

theorem futS_persist_key {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ}
    (C : Chart e D ρ k) {c c' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hc : CausalCurve e D c c' a b)
    (hb : ∀ s ∈ Icc a b, ‖c s‖ < ρ) (ht : ∀ s ∈ Icc a b, 0 < ⟪e, c s⟫) {κ : ℝ} (hκ : 0 < κ)
    (hneg : mink e (c a) (c a) + κ * (b - a) < 0) :
    mink e (c b) (c b) ≤ mink e (c a) (c a) + κ * (b - a) := by
  have hcont : ContinuousOn (fun s => mink e (c s) (c s)) (Icc a b) :=
    contOn_mink e hc.cont hc.cont
  have hder : ∀ s ∈ Ico a b, HasDerivWithinAt (fun s => mink e (c s) (c s))
      (2 * mink e (c s) (c' s)) (Ici s) s := fun s hs => hasDeriv_mink (hc.deriv s hs)
  have hB := hasDerivAt_affine (mink e (c a) (c a)) κ a
  have hmain := image_le_of_deriv_right_lt_deriv_boundary (a := a) (b := b)
    (f := fun s => mink e (c s) (c s)) (f' := fun s => 2 * mink e (c s) (c' s))
    (B := fun s => mink e (c a) (c a) + κ * (s - a)) (B' := fun _ => κ) hcont hder
    (by simp) hB
  refine hmain (fun s hs heq => ?_) (right_mem_Icc.2 hab)
  clear hmain
  have hs' := Ico_subset_Icc_self hs
  have h1 : Fut e (c s) := by
    refine ⟨?_, (ht s hs').le⟩
    rw [heq]
    have : κ * (s - a) ≤ κ * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hκ.le
    linarith
  have h2 := h1.mink_nonpos he (hc.fut s hs)
  rw [C.gauss _ (hb s hs')] at h2
  linarith

/-- By the Gauss lemma, a causal curve that is once in the open future cone stays there. -/
theorem futS_persist {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {c c' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hc : CausalCurve e D c c' a b)
    (hb : ∀ s ∈ Icc a b, ‖c s‖ < ρ) (h : FutS e (c a)) : mink e (c b) (c b) ≤ mink e (c a) (c a) ∧
    FutS e (c b) := by
  have ht : ∀ s ∈ Icc a b, 0 < ⟪e, c s⟫ := fun s hs =>
    h.2.trans_le (time_mono he C hc hb le_rfl hs.1 hs.2)
  have hle : mink e (c b) (c b) ≤ mink e (c a) (c a) :=
    le_of_small_slope h.1 (sub_nonneg.2 hab) fun κ hκ hn => futS_persist_key he C hab hc hb ht hκ hn
  exact ⟨hle, hle.trans_lt h.1, ht b (right_mem_Icc.2 hab)⟩

/-- `‖z‖²` in the rest frame of `w`, divided by the squared proper time of `w` -/
noncomputable def relsq (e w z : E) : ℝ :=
  mink e z z / (-mink e w w) + 2 * mink e w z ^ 2 / (mink e w w) ^ 2

theorem relsq_eq {e : E} (he : ‖e‖ = 1) {f z : E} (hf : UnitFut e f) {T : ℝ} (hT : 0 < T) :
    relsq e (T • f) z = ‖lor e f z‖ ^ 2 / T ^ 2 := by
  rw [lor_norm_sq he hf, relsq]
  simp only [mink_smul_left, mink_smul_right, hf.1]
  field_simp

theorem relsq_smul (e w z : E) {s : ℝ} (hs : s ≠ 0) : relsq e (s • w) (s • z) = relsq e w z := by
  unfold relsq
  simp only [mink_smul_left, mink_smul_right]
  rcases eq_or_ne (mink e w w) 0 with h | h
  · simp [h]
  · field_simp

/-- A timelike future vector is a positive multiple of a unit one. -/
theorem FutS.exists_unit {e w : E} (h : FutS e w) :
    ∃ f T, UnitFut e f ∧ 0 < T ∧ w = T • f ∧ T ^ 2 = -mink e w w := by
  have h1 : 0 < -mink e w w := by linarith [h.1]
  have hT := Real.sqrt_pos.2 h1
  have hTs := Real.sq_sqrt h1.le
  refine ⟨(√(-mink e w w))⁻¹ • w, √(-mink e w w), ⟨?_, ?_⟩, hT, ?_, hTs⟩
  · rw [mink_smul_left, mink_smul_right, ← mul_assoc, ← sq, inv_pow, hTs]
    field_simp
    rw [div_self h.1.ne]
  · rw [real_inner_smul_right]; exact mul_pos (inv_pos.2 hT) h.2
  · rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]

/-- One round of the continuity argument: if the curve up to `s₁` is in the boosted ball of radius
`2T`, it is in the double cone, so in the ball of radius `T`. -/
theorem improve {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {c c' : ℝ → E} {s₁ : ℝ} (hc : CausalCurve e D c c' 0 s₁) (h0 : c 0 = 0)
    (hb : ∀ s ∈ Icc 0 s₁, ‖c s‖ < ρ) {f : E} (hf : UnitFut e f) {T : ℝ} (hT : 0 < T)
    (h1 : c s₁ = T • f) (hw : 4 * ⟪e, c s₁⟫ ≤ ρ)
    (h2 : ∀ r ∈ Icc 0 s₁, ‖lor e f (c r)‖ ≤ 2 * T) :
    ∀ r ∈ Icc 0 s₁, lor e f (c r) ∈ dcone e (slope (8 * k * ⟪e, c s₁⟫ ^ 2)) T := by
  have hγ := hf.2
  have hk := C.k_nonneg
  set a := 16 * k * ⟪e, c s₁⟫ ^ 2 with ha
  have hwt : ⟪e, c s₁⟫ = T * ⟪e, f⟫ := by rw [h1, real_inner_smul_right]
  have hw0 : 0 < ⟪e, c s₁⟫ := by rw [hwt]; positivity
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    have : (4 * ⟪e, c s₁⟫) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
    have := mul_le_mul_of_nonneg_left this hk
    calc a = k * (4 * ⟪e, c s₁⟫) ^ 2 := by rw [ha]; ring
      _ ≤ _ := this
      _ ≤ 1 := C.small
  have hq : ∀ r ∈ Icc 0 s₁, 4 * ⟪e, f⟫ ^ 2 * k * ‖lor e f (c r)‖ ^ 2 ≤ a := by
    intro r hr
    have : ‖lor e f (c r)‖ ^ 2 ≤ (2 * T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h2 r hr) 2
    calc _ ≤ 4 * ⟪e, f⟫ ^ 2 * k * (2 * T) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = a := by rw [ha, hwt]; ring
  set D' : E → E →L[ℝ] E := fun z => (lor e f).comp ((D (lor e f z)).comp (lor e f)) with hD'
  have hc' : CausalCurve e D' (fun s => lor e f (c s)) (fun s => lor e f (c' s)) 0 s₁ := by
    refine ⟨(lor e f).continuous.comp_continuousOn hc.cont, fun s hs => ?_, fun s hs => ?_⟩
    · exact (lor e f).hasFDerivAt.comp_hasDerivWithinAt s (hc.deriv s hs)
    · simp only [hD', ContinuousLinearMap.comp_apply, lor_lor he hf]
      exact lor_fut he hf (hc.fut s hs)
  have := frame_cone he (τ := T) ha0 ha1 hc' (by simp [h0])
    (by simp only [h1, map_smul, lor_f he hf]) ?_
  · intro r hr
    have h3 := this r hr
    rwa [show a / 2 = 8 * k * ⟪e, c s₁⟫ ^ 2 by rw [ha]; ring] at h3
  · intro s hs u
    simp only [hD', ContinuousLinearMap.comp_apply, lor_lor he hf]
    refine (C.boost f hf _ (hb s hs) ((hq s hs).trans ha1) u).trans ?_
    have := hq s hs
    gcongr

/-- A causal curve from `0` with timelike initial velocity is in the open future cone afterwards. -/
theorem futS_along {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1) (h0 : c 0 = 0)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) (hv : FutS e (c' 0)) :
    ∀ s ∈ Icc (0:ℝ) 1, FutS e (quot c c' s) := by
  have hqc := quot_cont (c' := c') h0 hc.cont (hc.deriv 0 (by simp))
  have hq0 : FutS e (quot c c' 0) := by simpa [quot] using hv
  have hev : ∀ᶠ s in 𝓝[Icc 0 1] (0:ℝ), FutS e (quot c c' s) :=
    hqc 0 (by simp) ((isOpen_futS e).mem_nhds hq0)
  have hev2 : ∀ᶠ s in 𝓝[>] (0:ℝ), FutS e (quot c c' s) := by
    have : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 :=
      nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩)
    exact this hev
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; exact hq0
  · obtain ⟨s₁, h1, h2⟩ := (hev2.and (Ioc_mem_nhdsGT h)).exists
    have h3 : FutS e (c s₁) := by rw [← smul_quot (c' := c') h0 s₁]; exact h1.smul h2.1
    have h4 := (futS_persist he C h2.2 (hc.mono h2.1.le hs.2)
      (fun x hx => hb x ⟨h2.1.le.trans hx.1, hx.2.trans hs.2⟩) h3).2
    have h5 : quot c c' s = s⁻¹ • c s := by simp [quot, h.ne']
    rw [h5]; exact h4.smul (inv_pos.2 h)

/-- **Step 4.** A causal curve from `0` with timelike initial velocity lies in the boosted ball of
its endpoint. -/
theorem confine_timelike {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1) (h0 : c 0 = 0)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) (hv : FutS e (c' 0)) (hw : 4 * ⟪e, c 1⟫ ≤ ρ) :
    FutS e (c 1) ∧ ∀ r ∈ Icc (0:ℝ) 1, relsq e (c 1) (c r) ≤ 1 := by
  have hqc := quot_cont (c' := c') h0 hc.cont (hc.deriv 0 (by simp))
  -- the curve is in the open future cone
  have hqf := futS_along he C hc h0 hb hv
  have hcf : ∀ s ∈ Ioc (0:ℝ) 1, FutS e (c s) := fun s hs => by
    rw [← smul_quot (c' := c') h0 s]; exact (hqf s ⟨hs.1.le, hs.2⟩).smul hs.1
  refine ⟨hcf 1 (by simp), ?_⟩
  -- the largest boosted radius of `c` on `[0, s]`
  set p : ℝ → E := fun s => quot c c' (projIcc 0 1 zero_le_one s) with hp
  have hpc : Continuous p := by
    have := (continuousOn_iff_continuous_domRestrict.1 hqc).comp
      (continuous_projIcc (h := zero_le_one (α := ℝ)))
    exact this
  have hpI : ∀ s ∈ Icc (0:ℝ) 1, p s = quot c c' s := fun s hs => by
    simp [hp, projIcc_of_mem zero_le_one hs]
  have hpf : ∀ s, mink e (p s) (p s) ≠ 0 := fun s =>
    (hqf _ (projIcc 0 1 zero_le_one s).2).1.ne
  set F : ℝ → ℝ → ℝ := fun s l => relsq e (p s) (l • p (l * s)) with hF
  have hFc : Continuous ↿F := by
    have h1 : Continuous fun x : ℝ × ℝ => p x.1 := hpc.comp continuous_fst
    have h2 : Continuous fun x : ℝ × ℝ => x.2 • p (x.2 * x.1) :=
      continuous_snd.smul (hpc.comp (continuous_snd.mul continuous_fst))
    have hm : ∀ {u v : ℝ × ℝ → E}, Continuous u → Continuous v →
        Continuous fun x => mink e (u x) (v x) := fun hu hv =>
      (continuous_mink e).comp (hu.prodMk hv)
    change Continuous fun x : ℝ × ℝ => relsq e (p x.1) (x.2 • p (x.2 * x.1))
    unfold relsq
    refine ((hm h2 h2).div (hm h1 h1).neg fun x => neg_ne_zero.2 (hpf _)).add
      ((continuous_const.mul ((hm h1 h2).pow 2)).div ((hm h1 h1).pow 2) fun x =>
        pow_ne_zero 2 (hpf _))
  set M : ℝ → ℝ := fun s => sSup (F s '' Icc 0 1) with hM
  have hMc : Continuous M := isCompact_Icc.continuous_sSup hFc
  have hFM : ∀ s, ∀ l ∈ Icc (0:ℝ) 1, F s l ≤ M s := fun s l hl =>
    le_csSup (isCompact_Icc.bddAbove_image (hFc.comp (.prodMk_right s)).continuousOn)
      (mem_image_of_mem _ hl)
  have hMle : ∀ s B, (∀ l ∈ Icc (0:ℝ) 1, F s l ≤ B) → M s ≤ B := fun s B h =>
    csSup_le ((nonempty_Icc.2 zero_le_one).image _) (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  -- F in terms of the curve
  have hFs : ∀ s ∈ Ioc (0:ℝ) 1, ∀ l ∈ Icc (0:ℝ) 1, F s l = relsq e (c s) (c (l * s)) := by
    intro s hs l hl
    have hls : l * s ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hl.1 hs.1.le, by nlinarith [hl.1, hl.2, hs.1, hs.2]⟩
    simp only [hF]
    rw [hpI s ⟨hs.1.le, hs.2⟩, hpI _ hls, ← relsq_smul e _ _ hs.1.ne', smul_quot h0, smul_smul,
      mul_comm s l, smul_quot h0]
  have hstep : ∀ s ∈ Ioc (0:ℝ) 1, M s ≤ 4 → M s ≤ 1 := by
    intro s hs h4
    obtain ⟨f, T, hf, hT, hwf, -⟩ := (hcf s hs).exists_unit
    have hcs := hc.mono le_rfl hs.2
    have hbs : ∀ r ∈ Icc 0 s, ‖c r‖ < ρ := fun r hr => hb r ⟨hr.1, hr.2.trans hs.2⟩
    have hball : ∀ r ∈ Icc 0 s, ‖lor e f (c r)‖ ≤ 2 * T := by
      intro r hr
      have hl : r / s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hr.1 hs.1.le, (div_le_one hs.1).2 hr.2⟩
      have h5 := (hFM s _ hl).trans h4
      rw [hFs s hs _ hl, div_mul_cancel₀ _ hs.1.ne', hwf, relsq_eq he hf hT,
        div_le_iff₀ (by positivity)] at h5
      exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
    have hts : 4 * ⟪e, c s⟫ ≤ ρ := by
      linarith [time_mono he C hc hb hs.1.le hs.2 le_rfl]
    have himp := improve he C hcs h0 hbs hf hT hwf hts hball
    have hk := C.k_nonneg
    have hw0 := (hcf s hs).2
    have hε : 8 * k * ⟪e, c s⟫ ^ 2 ≤ 1 / 2 := by
      have : (4 * ⟪e, c s⟫) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hts 2
      nlinarith [mul_le_mul_of_nonneg_left this hk, C.small]
    refine hMle s 1 fun l hl => ?_
    have hr : l * s ∈ Icc 0 s := ⟨mul_nonneg hl.1 hs.1.le, by nlinarith [hl.2, hs.1]⟩
    rw [hFs s hs l hl, hwf, relsq_eq he hf hT, div_le_one (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) (dcone_norm_le he ?_ ?_ (himp _ hr)) 2
    · exact zero_lt_one.trans_le (one_le_slope (by positivity) hε)
    · exact slope_sq_le (by positivity) hε
  have hM0 : M 0 ≤ 1 := by
    refine hMle 0 1 fun l hl => ?_
    obtain ⟨f, T, hf, hT, hwf, -⟩ := (hqf 0 (by simp)).exists_unit
    simp only [hF, mul_zero]
    rw [hpI 0 (by simp), hwf, relsq_eq he hf hT, div_le_one (by positivity)]
    simp only [map_smul, lor_f he hf, norm_smul, he, Real.norm_eq_abs, mul_one, abs_of_pos hT,
      abs_of_nonneg hl.1]
    refine pow_le_pow_left₀ (mul_nonneg hl.1 hT.le) ?_ 2
    nlinarith [hl.2]
  have hM1 : M 1 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hgt4 : 4 < M 1 := by
      by_contra h; push Not at h
      exact absurd (hstep 1 (by simp) h) (not_le.2 hgt)
    obtain ⟨s, hs, hs2⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hMc.continuousOn
      (show (2:ℝ) ∈ Icc (M 0) (M 1) from ⟨by linarith, by linarith⟩)
    have hs0 : 0 < s := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h] at hs2; linarith
      · exact h
    have := hstep s ⟨hs0, hs.2⟩ (by linarith)
    linarith
  intro r hr
  have := (hFM 1 r hr).trans hM1
  rwa [hFs 1 (by simp) r hr, mul_one] at this

end CausalVolume
