import CausalVolume.Metric

/-!
# Proposition 14, in normal coordinates

Everything is stated for the metric `g`. The frame enters through its coframe `D`.
-/

open scoped RealInnerProductSpace ENNReal
open Set MeasureTheory Module

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `v` is a future directed causal vector at `z`: `g(v, v) ≤ 0`, and its component along the time
direction of the frame is nonnegative. -/
def FutureCausal (e : E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (D : E → E →L[ℝ] E) (z v : E) : Prop :=
  g z v v ≤ 0 ∧ 0 ≤ ⟪e, D z v⟫

/-- The causal diamond `J(0, w)` of `g`: the points on future causal curves from `0` to `w` in the
coordinate ball of radius `ρ`. -/
def J (e : E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (D : E → E →L[ℝ] E) (ρ : ℝ) (w : E) : Set E :=
  {x | ∃ c c' : ℝ → E, ContinuousOn c (Icc 0 1) ∧
    (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt c (c' s) (Ici s) s) ∧
    (∃ B, ∀ s ∈ Ico (0:ℝ) 1, ‖c' s‖ ≤ B) ∧
    (∀ s ∈ Ico (0:ℝ) 1, FutureCausal e g D (c s) (c' s)) ∧
    c 0 = 0 ∧ c 1 = w ∧ (∀ s ∈ Icc (0:ℝ) 1, ‖c s‖ < ρ) ∧ ∃ r ∈ Icc (0:ℝ) 1, c r = x}

section
variable {e : E} {ρ : ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {Γ' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E} {D : E → E →L[ℝ] E} {D' : E → E →L[ℝ] E →L[ℝ] E}

theorem J_eq_diamond (N : NormalCoords e ρ g Γ Γ' D D') (w : E) :
    J e g D ρ w = Diamond e D ρ w := by
  have key : ∀ {z v : E}, ‖z‖ < ρ → (FutureCausal e g D z v ↔ Fut e (D z v)) := fun hz => by
    unfold FutureCausal Fut; rw [g_eq N hz]
  ext x
  constructor
  · rintro ⟨c, c', h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨c, c', ⟨h1, h2, fun s hs => (key (h7 s (Ico_subset_Icc_self hs))).1 (h4 s hs)⟩,
      h3, h5, h6, h7, h8⟩
  · rintro ⟨c, c', ⟨h1, h2, h4⟩, h3, h5, h6, h7, h8⟩
    exact ⟨c, c', h1, h2, h3, fun s hs => (key (h7 s (Ico_subset_Icc_self hs))).2 (h4 s hs),
      h5, h6, h7, h8⟩

/-- A `C¹` coframe is Lipschitz on the half ball. -/
theorem lipschitz_of_cont [FiniteDimensional ℝ E] (N : NormalCoords e ρ g Γ Γ' D D')
    (hD' : ContinuousOn D' (Metric.ball 0 ρ)) (hρ : 0 < ρ) :
    ∃ Λ : ℝ, ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖ := by
  have hsub : Metric.closedBall (0:E) (ρ / 2) ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨Λ, hΛ⟩ := (isCompact_closedBall (0:E) (ρ / 2)).exists_bound_of_continuousOn
    (hD'.mono hsub)
  refine ⟨Λ, fun z z' hz hz' => ?_⟩
  refine (convex_closedBall (0:E) (ρ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := D') (fun x hx => ?_) hΛ (by simpa using hz') (by simpa using hz)
  exact (N.D_deriv x (by simpa using hsub hx)).hasFDerivWithinAt

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- volume of `J(0, w)` for the metric `g` -/
noncomputable def vol {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (e : E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (D : E → E →L[ℝ] E) (ρ : ℝ) (w : E) : ℝ≥0∞ :=
  ∫⁻ z in J e g D ρ w, ENNReal.ofReal (sqrtDet b (g z))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem J_subset_ball (w : E) : J e g D ρ w ⊆ Metric.ball 0 ρ := by
  rintro x ⟨c, c', -, -, -, -, -, -, h, r, hr, rfl⟩
  simpa using h r hr

theorem vol_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (he : ‖e‖ = 1) (N : NormalCoords e ρ g Γ Γ' D D') (w : E) :
    vol b e g D ρ w = diamondVol e D ρ w := by
  unfold vol diamondVol
  rw [← J_eq_diamond N]
  have h1 : ∀ᵐ z ∂(volume.restrict (J e g D ρ w)), z ∈ Metric.ball (0:E) ρ :=
    ae_mono (Measure.restrict_mono (J_subset_ball w) le_rfl) (ae_restrict_mem measurableSet_ball)
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with z hz
  rw [sqrtDet_eq b he (g_eq N (by simpa using hz)), dens]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

/-- **Proposition 14 with explicit constants**, in normal coordinates at `p = 0`.

`k` bounds the curvature operator on bivectors in the radially parallel frame, on the ball of radius
`ρ`. The endpoint is `w = T f` with `f` a unit future vector, so `T` is the proper time, and `⟪e, w⟫ = w⁰`
is the height. With `ε = 8 k (w⁰)²` the ratio `V / (c_d T^d)` is between
`(1-ε)^{d/2} ((1-ε)/(1+ε))^{(d-1)/2}` and `(1+ε)^{d/2} ((1+ε)/(1-ε))^{(d-1)/2}`. -/
theorem proposition14_explicit (he : ‖e‖ = 1) (N : NormalCoords e ρ g Γ Γ' D D')
    (hD' : ContinuousOn D' (Metric.ball 0 ρ)) {k : ℝ} (hk : 0 ≤ k) (hkρ : k * ρ ^ 2 ≤ 1)
    (K : CurvBound e ρ k Γ Γ' D) {f : E} (hf : UnitFut e f) {T : ℝ} (hT : 0 < T)
    (hw : 4 * ⟪e, T • f⟫ < ρ) {n : ℕ} (hn : finrank ℝ E = n + 1) {ε : ℝ}
    (hε : ε = 8 * k * ⟪e, T • f⟫ ^ 2) :
    ENNReal.ofReal (√(1 - ε) ^ (n + 1) * (T ^ (n + 1) * (slope ε)⁻¹ ^ n)) * volume (unitDiamond e)
      ≤ vol b e g D ρ (T • f) ∧
    vol b e g D ρ (T • f) ≤
      ENNReal.ofReal (√(1 + ε) ^ (n + 1) * (T ^ (n + 1) * slope ε ^ n)) *
        volume (unitDiamond e) := by
  have hρ : 0 < ρ := by linarith [(hf.futS.smul hT).2]
  obtain ⟨Λ, hΛ⟩ := lipschitz_of_cont N hD' hρ
  rw [vol_eq b he N]
  exact volume_bounds he (chart_of_jacobi he hk hkρ fun z hz u => jacobi_of_metric N K hz u) hΛ hf hT
    hw hn hε

/-- **(G2).** `|V - c_d τ^d| ≤ K h² c_d τ^d` with `K = 8 · 4^d k`, for every timelike `w` of height
`h = ⟪e, w⟫ < ρ/4`, however close to null. -/
theorem proposition14 (he : ‖e‖ = 1) (N : NormalCoords e ρ g Γ Γ' D D')
    (hD' : ContinuousOn D' (Metric.ball 0 ρ)) {k : ℝ} (hk : 0 ≤ k) (hkρ : k * ρ ^ 2 ≤ 1)
    (K : CurvBound e ρ k Γ Γ' D) {w : E} (hw : g 0 w w < 0) (hw0 : 0 < ⟪e, w⟫)
    (hwρ : 4 * ⟪e, w⟫ < ρ) :
    vol b e g D ρ w ≠ ∞ ∧
    |(vol b e g D ρ w).toReal - flatConst e * √(-g 0 w w) ^ finrank ℝ E| ≤
      8 * 4 ^ finrank ℝ E * k * ⟪e, w⟫ ^ 2 * (flatConst e * √(-g 0 w w) ^ finrank ℝ E) := by
  have hρ : 0 < ρ := by linarith
  obtain ⟨Λ, hΛ⟩ := lipschitz_of_cont N hD' hρ
  rw [N.g_zero] at hw ⊢
  rw [vol_eq b he N]
  exact G2_of_chart he (chart_of_jacobi he hk hkρ fun z hz u => jacobi_of_metric N K hz u) hΛ
    ⟨hw, hw0⟩ hwρ

end

/-! ## The hypotheses are consistent: flat space -/

theorem flat_normalCoords (e : E) (ρ : ℝ) :
    NormalCoords e ρ (fun _ => minkL e)
      (fun _ => 0) (fun _ => 0) (fun _ => ContinuousLinearMap.id ℝ E) (fun _ => 0) where
  g_zero u v := minkL_apply e u v
  Γ_symm _ _ _ _ := rfl
  compat z _ := ⟨0, hasFDerivAt_const _ _, fun x u v => by simp⟩
  Γ_deriv z _ := hasFDerivAt_const _ _
  geodesic _ _ _ _ := rfl
  D_zero _ := rfl
  D_deriv z _ := hasFDerivAt_const _ _
  D_parallel _ _ _ _ _ := by simp

theorem flat_curvBound (e : E) (ρ : ℝ) :
    CurvBound e ρ 0 (fun _ => 0) (fun _ => 0) (fun _ => ContinuousLinearMap.id ℝ E) := by
  intro z _ x y u v
  simp [riem, mink]

end CausalVolume
