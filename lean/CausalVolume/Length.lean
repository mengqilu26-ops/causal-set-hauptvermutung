import CausalVolume.Main

/-!
# Proper time

`√(-g₀(w, w))` is the greatest length of a causal curve from `0` to `w` in the coordinate ball. So it
is the Lorentzian distance `τ(p, q)` of the region covered by the coordinates.
-/

open scoped RealInnerProductSpace Topology
open Set Filter

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- reversed Cauchy-Schwarz inequality -/
theorem Fut.reversed_cs {e u v : E} (he : ‖e‖ = 1) (hu : Fut e u) (hv : Fut e v) :
    √(-mink e u u) * √(-mink e v v) ≤ -mink e u v := by
  rw [← Real.sqrt_mul (by linarith [hu.1])]
  refine Real.sqrt_le_iff.2 ⟨by linarith [hu.mink_nonpos he hv], ?_⟩
  have h1 := (fut_iff he u).1 hu
  have h2 := (fut_iff he v).1 hv
  simp only [mink_eq_sp he, real_inner_self_eq_norm_sq]
  have h3 := real_inner_le_norm (sp e u) (sp e v)
  have h4 := norm_nonneg (sp e u)
  have h5 := norm_nonneg (sp e v)
  have h6 : ‖sp e u‖ * ‖sp e v‖ ≤ ⟪e, u⟫ * ⟪e, v⟫ := mul_le_mul h1 h2 h5 hu.2
  have h7 : (⟪e, u⟫ * ⟪e, v⟫ - ‖sp e u‖ * ‖sp e v‖) ^ 2 ≤
      (-(⟪sp e u, sp e v⟫ - ⟪e, u⟫ * ⟪e, v⟫)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine le_trans ?_ h7
  nlinarith [sq_nonneg (⟪e, u⟫ * ‖sp e v‖ - ⟪e, v⟫ * ‖sp e u‖)]

/-- A causal vector orthogonal to a nonzero null vector is null. -/
theorem Fut.null_of_orth {e u v : E} (he : ‖e‖ = 1) (hu : Fut e u) (hv : Fut e v) (hu0 : u ≠ 0)
    (hn : mink e u u = 0) (h : mink e u v = 0) : mink e v v = 0 := by
  have h2 := (fut_iff he v).1 hv
  rw [mink_eq_sp he, real_inner_self_eq_norm_sq] at hn
  have h3 : ‖sp e u‖ = ⟪e, u⟫ := by
    have : ‖sp e u‖ ^ 2 = ⟪e, u⟫ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hu.2).1 this
  have hpos : 0 < ⟪e, u⟫ := by
    rcases hu.2.eq_or_lt with h4 | h4
    · exfalso
      apply hu0
      have h5 := norm_sp_sq he u
      rw [h3, ← h4] at h5
      have : ‖u‖ ^ 2 = 0 := by linarith
      simpa using this
    · exact h4
  rw [mink_eq_sp he] at h
  have h4 := real_inner_le_norm (sp e u) (sp e v)
  rw [h3] at h4
  have h5 : ⟪e, v⟫ ≤ ‖sp e v‖ := by
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  rw [mink_eq_sp he, real_inner_self_eq_norm_sq, le_antisymm h2 h5]
  ring

/-- Every causal curve from `0` stays in the closed future cone of `0`. -/
theorem fut_along {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1)
    (h0 : c 0 = 0) (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) (hwρ : 4 * ⟪e, c 1⟫ < ρ) (hρ : 0 < ρ) :
    ∀ s ∈ Icc (0:ℝ) 1, Fut e (c s) := by
  intro s hs
  refine ⟨?_, by simpa [h0] using time_mono he C hc hb le_rfl hs.1 hs.2⟩
  obtain ⟨A, hA0, hper⟩ := perturb he C hΛ hc h0 hb hwρ hρ
  have hcont : Continuous fun δ : ℝ =>
      mink e (c s + (δ * bump e c A s) • e) (c s + (δ * bump e c A s) • e) := by
    have : Continuous fun δ : ℝ => c s + (δ * bump e c A s) • e := by fun_prop
    exact (continuous_mink e).comp (this.prodMk this)
  have hlim : Tendsto (fun δ : ℝ => mink e (c s + (δ * bump e c A s) • e) (c s + (δ * bump e c A s) • e))
      (𝓝[>] 0) (𝓝 (mink e (c s) (c s))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  refine le_of_tendsto hlim ?_
  have hbound : 2 * ⟪e, c 1⟫ < ρ / 2 := by linarith
  have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 2 * ⟪e, c 1⟫ + δ * bump e c A 1 < ρ / 2 := by
    have : Continuous fun δ : ℝ => 2 * ⟪e, c 1⟫ + δ * bump e c A 1 := by fun_prop
    exact nhdsWithin_le_nhds ((this.tendsto 0).eventually_lt_const (by simp only [zero_mul]; linarith))
  filter_upwards [e1, self_mem_nhdsWithin] with δ h1 h2
  obtain ⟨c'', hcc, hv, hnc⟩ := hper δ h2 h1.le
  have hz : (fun s => c s + (δ * bump e c A s) • e) 0 = 0 := by simp [h0, bump_zero h0]
  have h3 := futS_along he C hcc hz hnc hv s hs
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; simp [h0, bump_zero h0, mink]
  · have h4 := h3.smul h
    rw [smul_quot hz s] at h4
    exact h4.1.le

theorem tendsto_mink {e u v : E} {f h : ℝ → E} {l : Filter ℝ} (hf : Tendsto f l (𝓝 u))
    (hh : Tendsto h l (𝓝 v)) : Tendsto (fun s => mink e (f s) (h s)) l (𝓝 (mink e u v)) := by
  unfold mink
  exact (hf.inner hh).sub ((tendsto_const_nhds.mul (tendsto_const_nhds.inner hf)).mul
    (tendsto_const_nhds.inner hh))

/-- If a curve leaves `0` along null vectors, its velocity is null. -/
theorem null_velocity {e v : E} {c : ℝ → E} {s : ℝ} (hd : HasDerivWithinAt c v (Ici s) s)
    (hcs : c s = 0) (hev : ∀ᶠ x in 𝓝[≥] s, mink e (c x) (c x) = 0) : mink e v v = 0 := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have h2 := tendsto_mink (e := e) h1 h1
  have hne : (𝓝[Ici s \ {s}] s).NeBot := by
    rw [Ici_sdiff_left]; infer_instance
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  have hev2 : ∀ᶠ x in 𝓝[Ici s \ {s}] s, mink e (c x) (c x) = 0 :=
    nhdsWithin_mono s sdiff_subset hev
  filter_upwards [hev2] with x hx
  rw [slope_def_module, hcs, sub_zero, mink_smul_left, mink_smul_right, hx]
  ring

/-- **Length bound.** `ℓ` is the arc length: its right derivative `ℓ'` is
at most `√(-g(c', c'))`. -/
theorem length_le {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    {c c' : ℝ → E} (hc : CausalCurve e D c c' 0 1)
    (h0 : c 0 = 0) (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) (hρ : 0 < ρ)
    (hwρ : 4 * ⟪e, c 1⟫ < ρ) {ℓ ℓ' : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1))
    (hℓ' : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt ℓ (ℓ' s) (Ici s) s)
    (hℓ0 : ∀ s ∈ Ico (0:ℝ) 1, 0 ≤ ℓ' s)
    (hℓ1 : ∀ s ∈ Ico (0:ℝ) 1, ℓ' s ≤ √(-mink e (D (c s) (c' s)) (D (c s) (c' s)))) :
    ℓ 1 - ℓ 0 ≤ √(-mink e (c 1) (c 1)) := by
  have hfut := fut_along he C hΛ hc h0 hb hwρ hρ
  set φ : ℝ → ℝ := fun s => mink e (c s) (c s) with hφ
  have hφc : ContinuousOn φ (Icc 0 1) :=
    contOn_mink e hc.cont hc.cont
  have hgauss : ∀ s ∈ Icc (0:ℝ) 1, ∀ u, mink e (c s) (D (c s) u) = mink e (c s) u := fun s hs u =>
    C.gauss _ (hb s hs) u
  have hφd : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt φ (2 * mink e (c s) (D (c s) (c' s))) (Ici s) s :=
    fun s hs => by
      rw [hgauss s (Ico_subset_Icc_self hs)]
      exact hasDeriv_mink (hc.deriv s hs)
  have hprod : ∀ s ∈ Ico (0:ℝ) 1, mink e (c s) (D (c s) (c' s)) ≤ 0 := fun s hs =>
    (hfut s (Ico_subset_Icc_self hs)).mink_nonpos he (hc.fut s hs)
  have hanti : ∀ r s, 0 ≤ r → r ≤ s → s ≤ 1 → φ s ≤ φ r := by
    intro r s hr hrs hs
    exact image_le_of_deriv_right_le_deriv_boundary (f := φ) (B := fun _ => φ r) (B' := fun _ => 0)
      (hφc.mono (Icc_subset_Icc hr hs)) (fun x hx => hφd x ⟨hr.trans hx.1, hx.2.trans_le hs⟩) le_rfl
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
      (fun x hx => by linarith [hprod x ⟨hr.trans hx.1, hx.2.trans_le hs⟩]) (right_mem_Icc.2 hrs)
  -- the timelike part
  have hA : ∀ s ∈ Icc (0:ℝ) 1, φ s < 0 → ℓ 1 - ℓ s ≤ √(-φ 1) := by
    intro s hs hneg
    have hneg' : ∀ x ∈ Icc s 1, φ x < 0 := fun x hx =>
      (hanti s x hs.1 hx.1 hx.2).trans_lt hneg
    have hsub : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs.1 le_rfl
    have := image_le_of_deriv_right_le_deriv_boundary (a := s) (b := 1) (f := ℓ)
      (B := fun x => √(-φ x) - √(-φ s) + ℓ s)
      (f' := ℓ')
      (B' := fun x => -(2 * mink e (c x) (D (c x) (c' x))) / (2 * √(-φ x)))
      (hℓ.mono hsub) (fun x hx => hℓ' x ⟨hs.1.trans hx.1, hx.2⟩) (by simp)
      ((((hφc.mono hsub).neg.sqrt).sub continuousOn_const).add continuousOn_const)
      (fun x hx => (((hφd x ⟨hs.1.trans hx.1, hx.2⟩).neg.sqrt
        (by have := hneg' x (Ico_subset_Icc_self hx); simp only [Pi.neg_apply]; linarith)).sub_const _).add_const _) ?_
      (right_mem_Icc.2 hs.2)
    · have h1 := Real.sqrt_nonneg (-φ s)
      linarith
    · intro x hx
      have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hx.1, hx.2⟩
      have hT : 0 < √(-φ x) := Real.sqrt_pos.2 (by linarith [hneg' x (Ico_subset_Icc_self hx)])
      have h1 := (hfut x (Ico_subset_Icc_self hx')).reversed_cs he (hc.fut x hx')
      rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left (hℓ1 x hx') hT.le
      linarith
  -- the null part
  set Z : Set ℝ := Icc 0 1 ∩ φ ⁻¹' {0} with hZ
  have hZc : IsClosed Z := hφc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hφ0 : φ 0 = 0 := by simp [hφ, h0, mink]
  have hZne : Z.Nonempty := ⟨0, by simp, hφ0⟩
  have hZb : BddAbove Z := ⟨1, fun x hx => hx.1.2⟩
  set s₀ := sSup Z with hs₀
  obtain ⟨hs₀I, hs₀φ⟩ : s₀ ∈ Z := hZc.csSup_mem hZne hZb
  have hs₀φ : φ s₀ = 0 := hs₀φ
  have hzero : ∀ s ∈ Icc 0 s₀, φ s = 0 := fun s hs =>
    le_antisymm (hφ0 ▸ hanti 0 s le_rfl hs.1 (hs.2.trans hs₀I.2))
      (hs₀φ ▸ hanti s s₀ hs.1 hs.2 hs₀I.2)
  have hnull : ∀ s ∈ Ico 0 s₀, mink e (D (c s) (c' s)) (D (c s) (c' s)) = 0 := by
    intro s hs
    have hsI : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs.2.trans_le hs₀I.2⟩
    have hsI' := Ico_subset_Icc_self hsI
    have hev : ∀ᶠ x in 𝓝[≥] s, φ x = 0 := by
      filter_upwards [Icc_mem_nhdsGE hs.2] with x hx
      exact hzero x ⟨hs.1.trans hx.1, hx.2⟩
    by_cases hcs : c s = 0
    · -- at the vertex: `c'` is a limit of null vectors
      have hD : D (c s) (c' s) = c' s := by rw [hcs]; exact C.at_zero he hρ _
      rw [hD]
      exact null_velocity (hc.deriv s hsI) hcs hev
    · have h1 : HasDerivWithinAt φ 0 (Ici s) s :=
        (hasDerivWithinAt_const s (Ici s) (0:ℝ)).congr_of_eventuallyEq hev
          (hzero s (Ico_subset_Icc_self hs))
      have h2 := (uniqueDiffWithinAt_Ici s).eq_deriv _ (hφd s hsI) h1
      exact (hfut s hsI').null_of_orth he (hc.fut s hsI) hcs (hzero s (Ico_subset_Icc_self hs))
        (by linarith)
  have hℓs : ℓ s₀ = ℓ 0 := by
    refine constant_of_has_deriv_right_zero (hℓ.mono (Icc_subset_Icc le_rfl hs₀I.2))
      (fun s hs => ?_) s₀ (right_mem_Icc.2 hs₀I.1)
    have := hℓ' s ⟨hs.1, hs.2.trans_le hs₀I.2⟩
    have h1 := hℓ1 s ⟨hs.1, hs.2.trans_le hs₀I.2⟩
    rw [hnull s hs, neg_zero, Real.sqrt_zero] at h1
    rwa [le_antisymm h1 (hℓ0 s ⟨hs.1, hs.2.trans_le hs₀I.2⟩)] at this
  rcases hs₀I.2.eq_or_lt with hs₀1 | hs₀1
  · rw [← hs₀1, hℓs, sub_self]; exact Real.sqrt_nonneg _
  -- let `s` decrease to `s₀`
  have hlim : Tendsto (fun s => ℓ 1 - ℓ s) (𝓝[>] s₀) (𝓝 (ℓ 1 - ℓ s₀)) := by
    have h1 : Tendsto ℓ (𝓝[>] s₀) (𝓝 (ℓ s₀)) :=
      (hℓ s₀ hs₀I).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨hs₀I.1, hs₀1⟩))
    exact tendsto_const_nhds.sub h1
  rw [← hℓs]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hs₀1] with s hs
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs₀I.1.trans hs.1.le, hs.2⟩
  refine hA s hsI (lt_of_le_of_ne (hfut s hsI).1 fun h => ?_)
  exact absurd (le_csSup hZb ⟨hsI, h⟩) (not_le.2 hs.1)

section
variable {e : E} {ρ : ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {Γ' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E} {D : E → E →L[ℝ] E} {D' : E → E →L[ℝ] E →L[ℝ] E}

/-- lengths of future causal curves from `0` to `w` in the coordinate ball -/
def lengths (e : E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (D : E → E →L[ℝ] E) (ρ : ℝ) (w : E) : Set ℝ :=
  {L | ∃ (c c' : ℝ → E) (ℓ : ℝ → ℝ), ContinuousOn c (Icc 0 1) ∧
    (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt c (c' s) (Ici s) s) ∧
    (∀ s ∈ Ico (0:ℝ) 1, FutureCausal e g D (c s) (c' s)) ∧
    c 0 = 0 ∧ c 1 = w ∧ (∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) ∧
    ContinuousOn ℓ (Icc 0 1) ∧
    (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt ℓ (√(-g (c s) (c' s) (c' s))) (Ici s) s) ∧
    L = ℓ 1 - ℓ 0}

/-- **Proper time.** `√(-g₀(w, w))` is the greatest length of a causal curve from `0` to `w`. -/
theorem properTime [FiniteDimensional ℝ E] (he : ‖e‖ = 1) (N : NormalCoords e ρ g Γ Γ' D D')
    (hD' : ContinuousOn D' (Metric.ball 0 ρ)) {k : ℝ} (hk : 0 ≤ k) (hkρ : k * ρ ^ 2 ≤ 1)
    (K : CurvBound e ρ k Γ Γ' D) {w : E} (hw : g 0 w w < 0) (hw0 : 0 < ⟪e, w⟫)
    (hwρ : 4 * ⟪e, w⟫ < ρ) : IsGreatest (lengths e g D ρ w) (√(-g 0 w w)) := by
  have hρ : 0 < ρ := by linarith
  obtain ⟨Λ, hΛ⟩ := lipschitz_of_cont N hD' hρ
  have C := chart_of_jacobi he hk hkρ fun z hz u => jacobi_of_metric N K hz u
  have hwm := hw
  rw [N.g_zero] at hwm
  constructor
  · have hnw : ‖w‖ < ρ := by
      have h1 : ‖w‖ ^ 2 ≤ (2 * ⟪e, w⟫) ^ 2 := by rw [norm_sq_eq_mink e w]; nlinarith
      have := abs_le_of_sq_le_sq' h1 (by linarith) |>.2
      linarith
    have hr : ∀ s ∈ Icc (0:ℝ) 1, D (s • w) w = w := fun s hs => D_radial N hnw hs
    have hgw : ∀ s ∈ Icc (0:ℝ) 1, g (s • w) w w = g 0 w w := fun s hs => by
      rw [g_eq N (ray_mem hnw hs), hr s hs, N.g_zero]
    refine ⟨fun s => s • w, fun _ => w, fun s => s * √(-g 0 w w), by fun_prop,
      fun s _ => (ray_deriv w s).hasDerivWithinAt, fun s hs => ?_,
      by simp, by simp, fun s hs => ray_mem hnw hs, by fun_prop, fun s hs => ?_, by simp⟩
    · have hs' := Ico_subset_Icc_self hs
      exact ⟨by rw [hgw s hs']; exact hw.le, by rw [hr s hs']; exact hw0.le⟩
    · dsimp only
      rw [hgw s (Ico_subset_Icc_self hs)]
      simpa using ((hasDerivAt_id s).mul_const (√(-g 0 w w))).hasDerivWithinAt
  · rintro _ ⟨c, c', ℓ, h1, h2, h4, h5, rfl, h7, h8, h9, rfl⟩
    have hgs : ∀ s ∈ Ico (0:ℝ) 1, ∀ u v, g (c s) u v = mink e (D (c s) u) (D (c s) v) :=
      fun s hs => g_eq N (h7 s (Ico_subset_Icc_self hs))
    rw [N.g_zero]
    refine length_le he C hΛ ⟨h1, h2, fun s hs => ⟨?_, (h4 s hs).2⟩⟩ h5 h7 hρ hwρ h8 h9
      (fun s hs => Real.sqrt_nonneg _) fun s hs => ?_
    · rw [← hgs s hs]; exact (h4 s hs).1
    · rw [← hgs s hs]

end

/-! ### Null pairs -/

theorem mink_add_smul_e {e : E} (he : ‖e‖ = 1) (w : E) (δ : ℝ) :
    mink e (w + δ • e) (w + δ • e) = mink e w w - 2 * δ * ⟪e, w⟫ - δ ^ 2 := by
  simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_comm e w e,
    mink_e_left he, real_inner_self_eq_norm_sq, he]
  ring

end CausalVolume
