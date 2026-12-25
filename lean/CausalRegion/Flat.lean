import CausalRegion.Main

/-!
# The hypotheses are consistent

The causal diamond of height `T` in flat space of any dimension `d ≥ 2` is a `CompactRegion`.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume

namespace CausalRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Minkowski space with time direction `e` -/
noncomputable def flatSpace (e : E) : Spacetime E E where
  g _ := minkL e
  t x := ⟪e, x⟫
  dt _ := innerL E e
  t_deriv _ := hasMFDerivAt_iff_hasFDerivAt.2 (innerL E e).hasFDerivAt
  vol := volume

theorem flat_pull (e p : E) : pull (flatSpace e) (fun z => p + z)
    (fun _ => ContinuousLinearMap.id ℝ E) = fun _ => minkL e := rfl

/-- normal coordinates in flat space -/
noncomputable def flatChart (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) (ρ : ℝ) (p : E) :
    NormalChart (flatSpace e) b e ρ 0 1 p where
  exp z := p + z
  log x := x - p
  dexp _ := ContinuousLinearMap.id ℝ E
  dlog _ := ContinuousLinearMap.id ℝ E
  exp_zero := add_zero p
  log_exp z _ := add_sub_cancel_left p z
  isOpen_image := (Homeomorph.addLeft p).isOpenMap _ Metric.isOpen_ball
  exp_deriv z _ := hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id z).const_add p)
  log_deriv z _ := hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (p + z)).sub_const p)
  Γ _ := 0
  Γ' _ := 0
  D _ := ContinuousLinearMap.id ℝ E
  D' _ := 0
  normal := by rw [flat_pull]; exact flat_normalCoords e ρ
  D'_cont := continuousOn_const
  curv := flat_curvBound e ρ
  time z _ u _ := (one_mul _).le
  vol_eq A _ _ := by
    have h : ∀ u v, minkL e u v =
        mink e (ContinuousLinearMap.id ℝ E u) (ContinuousLinearMap.id ℝ E v) := minkL_apply e
    have h1 : sqrtDet b (minkL e) = 1 := by
      rw [sqrtDet_eq b he h]
      simp
    rw [flat_pull]
    simp only [h1, ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ]
    change volume ((fun z => p + z) '' A) = volume A
    rw [Set.image_add_left, measure_preimage_add]

/-- the causal diamond between `0` and `T e` -/
def flatDiamond (e : E) (T : ℝ) : Set E := {x | Fut e x ∧ Fut e (T • e - x)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fut_add {e : E} (he : ‖e‖ = 1) {u v : E} (hu : Fut e u) (hv : Fut e v) : Fut e (u + v) := by
  rw [fut_iff he] at *
  rw [sp_add, inner_add_right]
  exact (norm_add_le _ _).trans (add_le_add hu hv)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_fut (e : E) : IsClosed {u : E | Fut e u} := by
  have h1 : Continuous fun u : E => mink e u u := by unfold mink; fun_prop
  have h2 : Continuous fun u : E => ⟪e, u⟫ := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le continuous_const h2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flatDiamond_t {e : E} (he : ‖e‖ = 1) {T : ℝ} {x : E} (hx : x ∈ flatDiamond e T) :
    0 ≤ ⟪e, x⟫ ∧ ⟪e, x⟫ ≤ T := by
  refine ⟨hx.1.2, ?_⟩
  have := hx.2.2
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at this
  linarith

/-- in flat space `p ≤ q` implies that `q - p` is future causal -/
theorem flat_le (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) {p q : E}
    (h : (flatSpace e).le p q) : Fut e (q - p) := by
  have h0 : ⟪e, p⟫ ≤ ⟪e, q⟫ := Spacetime.t_mono h
  set r := 8 * (⟪e, q⟫ - ⟪e, p⟫) + 1 with hr
  obtain ⟨w, h1, h2, -⟩ := (flatChart b he r p).cost_coord he le_rfl (by simp) one_pos
    (by linarith) h.cost (by change 8 * (⟪e, q⟫ - ⟪e, p⟫) ≤ 1 * r; linarith)
  have h3 : p + w = q := h1
  rwa [← h3, add_sub_cancel_left]

/-- **The hypotheses of `CompactRegion` can be satisfied.** -/
noncomputable def flatRegion (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1)
    (hd : 2 ≤ finrank ℝ E) {T : ℝ} (hT : 0 < T) :
    CompactRegion (flatSpace e) b e (flatDiamond e T) (8 * T) 0 1 T T where
  isCompact := by
    refine (isCompact_closedBall (0:E) (2 * T)).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_fut e).inter ((isClosed_fut e).preimage (by fun_prop))
    · rw [mem_closedBall_zero_iff]
      have := (norm_le_two_time he (u := x) (v := x) (by simp) hx.1).2
      linarith [(flatDiamond_t he hx).2]
  convex p hp q hq x hx := by
    constructor
    · have := fut_add he hp.1 (flat_le b he hx.1)
      rwa [add_sub_cancel] at this
    · have := fut_add he hq.2 (flat_le b he hx.2)
      rwa [sub_add_sub_cancel] at this
  chart p := flatChart b he _ p
  exp_cont p := ⟨fun _ => LinearIsometryEquiv.refl ℝ E, fun _ => rfl, fun z _ => by
    have : Continuous fun y : flatDiamond e T × E => (y.1 : E) + y.2 := by fun_prop
    exact this.continuousAt⟩
  height p hp q hq := by
    change |⟪e, q⟫ - ⟪e, p⟫| ≤ T
    have h1 := flatDiamond_t he hp
    have h2 := flatDiamond_t he hq
    rw [abs_le]; constructor <;> linarith
  norm_e := he
  two_le_dim := hd
  ρ_pos := by linarith
  κ_pos := one_pos
  k_nonneg := le_rfl
  k_small := by simp
  r₀_pos := hT
  r₀_le_H := le_rfl
  r₀_small := by linarith
  r₀_curv := by simp

end CausalRegion
