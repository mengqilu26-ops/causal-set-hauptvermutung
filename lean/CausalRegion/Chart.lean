import CausalRegion.Spacetime

/-!
# Normal coordinates around a point, and nearby causal curves

`NormalChart S b e ρ k κ p` is the input from differential geometry: the exponential map at `p`, on the
ball of radius `ρ`. The file proves that every causal curve from `p` to a point of small height stays
in the coordinates (`localize`), and translates order, length and volume to the coordinates.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume

namespace CausalRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]

/-- the metric in the coordinates `exp`, with differential `dexp` -/
noncomputable def pull (S : Spacetime E M) (exp : E → M) (dexp : E → E →L[ℝ] E) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ := (S.g (exp z)).bilinearComp (dexp z) (dexp z)

/-- **Normal coordinates at `p`** on the ball of radius `ρ`, with curvature bound `k` and lower bound `κ`
for the rate of the time function. `e` is the time direction at `p`, and `D z` gives the components of
a coordinate vector at `z` in the frame that is parallel along rays from `p`. -/
structure NormalChart [MeasurableSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spacetime E M)
    (b : OrthonormalBasis ι ℝ E)
    [FiniteDimensional ℝ E] [BorelSpace E] (e : E) (ρ k κ : ℝ) (p : M) where
  /-- the exponential map -/
  exp : E → M
  /-- its inverse -/
  log : M → E
  /-- differential of `exp` at `z` -/
  dexp : E → E →L[ℝ] E
  /-- differential of `log` at `exp z` -/
  dlog : E → E →L[ℝ] E
  exp_zero : exp 0 = p
  log_exp : ∀ z, ‖z‖ < ρ → log (exp z) = z
  isOpen_image : IsOpen (exp '' Metric.ball 0 ρ)
  exp_deriv : ∀ z, ‖z‖ < ρ → HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) exp z (dexp z)
  log_deriv : ∀ z, ‖z‖ < ρ → HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) log (exp z) (dlog z)
  /-- Christoffel symbols -/
  Γ : E → E →L[ℝ] E →L[ℝ] E
  Γ' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E
  /-- parallel coframe -/
  D : E → E →L[ℝ] E
  D' : E → E →L[ℝ] E →L[ℝ] E
  normal : NormalCoords e ρ (pull S exp dexp) Γ Γ' D D'
  D'_cont : ContinuousOn D' (Metric.ball 0 ρ)
  /-- the curvature operator is bounded by `k` -/
  curv : CurvBound e ρ k Γ Γ' D
  /-- the time function grows at least at the rate `κ` relative to the frame -/
  time : ∀ z, ‖z‖ < ρ → ∀ u, Fut e (D z u) → κ * ⟪e, D z u⟫ ≤ S.dt (exp z) (dexp z u)
  /-- `S.vol` is the volume measure of the metric -/
  vol_eq : ∀ A : Set E, MeasurableSet A → A ⊆ Metric.ball 0 ρ →
    S.vol (exp '' A) = ∫⁻ z in A, ENNReal.ofReal (sqrtDet b (pull S exp dexp z))

variable [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Spacetime E M} {b : OrthonormalBasis ι ℝ E}
  {e : E} {ρ k κ : ℝ} {p : M}

namespace NormalChart

variable (Φ : NormalChart S b e ρ k κ p)
include Φ

theorem dlog_dexp {z : E} (hz : ‖z‖ < ρ) (u : E) : Φ.dlog z (Φ.dexp z u) = u := by
  have h1 : HasFDerivAt (Φ.log ∘ Φ.exp) ((Φ.dlog z).comp (Φ.dexp z)) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp z (Φ.log_deriv z hz) (Φ.exp_deriv z hz))
  have h2 : HasFDerivAt (Φ.log ∘ Φ.exp) (ContinuousLinearMap.id ℝ E) z := by
    refine (hasFDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    exact Φ.log_exp y hy
  exact congrArg (fun L : E →L[ℝ] E => L u) (h1.unique h2)

theorem dexp_dlog {z : E} (hz : ‖z‖ < ρ) (u : E) : Φ.dexp z (Φ.dlog z u) = u := by
  have hinj : Function.Injective (Φ.dexp z : E →ₗ[ℝ] E) :=
    Function.LeftInverse.injective (g := Φ.dlog z) (Φ.dlog_dexp hz)
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj u
  have hw' : Φ.dexp z w = u := hw
  rw [← hw', Φ.dlog_dexp hz]

theorem pull_eq {z : E} (hz : ‖z‖ < ρ) (u v : E) :
    S.g (Φ.exp z) (Φ.dexp z u) (Φ.dexp z v) = mink e (Φ.D z u) (Φ.D z v) :=
  g_eq Φ.normal hz u v

/-- future vectors in the coordinates -/
theorem future_iff (hκ : 0 < κ) {z : E} (hz : ‖z‖ < ρ) (u : E) :
    S.Future (Φ.exp z) (Φ.dexp z u) ↔ Fut e (Φ.D z u) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [Φ.pull_eq hz] at h1
    refine ⟨h1, ?_⟩
    by_contra hn
    push Not at hn
    have h3 : Fut e (Φ.D z (-u)) := by
      refine ⟨?_, ?_⟩
      · rw [map_neg, mink_neg_left, mink_neg_right, neg_neg]; exact h1
      · rw [map_neg, inner_neg_right]; linarith
    have h4 := Φ.time z hz _ h3
    rw [map_neg, map_neg, map_neg, inner_neg_right] at h4
    nlinarith
  · intro h
    exact ⟨by rw [Φ.pull_eq hz]; exact h.1, (mul_nonneg hκ.le h.2).trans (Φ.time z hz u h)⟩

theorem speed_eq {z : E} (hz : ‖z‖ < ρ) (u : E) :
    S.speed (Φ.exp z) (Φ.dexp z u) = √(-mink e (Φ.D z u) (Φ.D z u)) := by
  rw [Spacetime.speed, Φ.pull_eq hz]

/-- at the centre, proper time runs at most `1/κ` times as fast as `t` -/
theorem speed_le (he : ‖e‖ = 1) (hκ : 0 < κ) (hρ : 0 < ρ) {v : E} (h : S.Future p v) :
    κ * S.speed p v ≤ S.dt p v := by
  have h0 : ‖(0:E)‖ < ρ := by simpa using hρ
  have hv := Φ.dexp_dlog h0 v
  rw [← Φ.exp_zero, ← hv] at h ⊢
  have h1 := (Φ.future_iff hκ h0 _).1 h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) (Φ.time 0 h0 _ h1)
  rw [Φ.speed_eq h0]
  refine Real.sqrt_le_iff.2 ⟨h1.2, ?_⟩
  have h2 := real_inner_le_norm e (Φ.D 0 (Φ.dlog 0 v))
  rw [he, one_mul] at h2
  have h3 := pow_le_pow_left₀ h1.2 h2 2
  unfold mink; rw [real_inner_self_eq_norm_sq]
  nlinarith

variable (he : ‖e‖ = 1) (hk : 0 ≤ k) (hkρ : k * ρ ^ 2 ≤ 1) (hκ : 0 < κ) (hρ : 0 < ρ)

omit [MeasurableSpace M] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] Φ in
theorem _root_.CausalRegion.time_comp_le (he : ‖e‖ = 1) {u v : E} (h : ‖v - u‖ ≤ 1 / 5 * ‖u‖)
    (hv : Fut e v) : ⟪e, u⟫ ≤ 5 / 3 * ⟪e, v⟫ := by
  have h1 := (abs_le.1 (abs_real_inner_le_norm e (v - u))).1
  rw [inner_sub_right, he, one_mul] at h1
  have h2 := (norm_le_two_time he h hv).2
  linarith

include he hk hkρ in
theorem estimates : Chart e Φ.D ρ k :=
  chart_of_jacobi he hk hkρ fun _ hz u => jacobi_of_metric Φ.normal Φ.curv hz u

theorem log_p (hρ : 0 < ρ) : Φ.log p = 0 := by
  have h := Φ.log_exp 0 (by simpa using hρ)
  rwa [Φ.exp_zero] at h

/-- the coordinate curve and its velocity -/
theorem coord_curve (hκ : 0 < κ) {c : ℝ → M} {v : ℝ → E} {b' : ℝ}
    (hc : CurveOn S.Future c v 0 b') (hU : ∀ s ∈ Icc 0 b', c s ∈ Φ.exp '' Metric.ball 0 ρ) :
    (∀ s ∈ Icc 0 b', ‖Φ.log (c s)‖ < ρ ∧ Φ.exp (Φ.log (c s)) = c s) ∧
    CausalCurve e Φ.D (fun s => Φ.log (c s)) (fun s => Φ.dlog (Φ.log (c s)) (v s)) 0 b' := by
  have h1 : ∀ s ∈ Icc 0 b', ‖Φ.log (c s)‖ < ρ ∧ Φ.exp (Φ.log (c s)) = c s := by
    intro s hs
    obtain ⟨z, hz, hzc⟩ := hU s hs
    have hz' : ‖z‖ < ρ := by simpa using hz
    rw [← hzc, Φ.log_exp z hz']
    exact ⟨hz', rfl⟩
  have hd : ∀ s ∈ Icc 0 b', HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.log (c s) (Φ.dlog (Φ.log (c s))) := by
    intro s hs
    have := Φ.log_deriv _ (h1 s hs).1
    rwa [(h1 s hs).2] at this
  refine ⟨h1, fun s hs => (hd s hs).continuousAt.comp_continuousWithinAt (hc.cont s hs),
    fun s hs => (hc.vel s hs).comp (hd s (Ico_subset_Icc_self hs)), fun s hs => ?_⟩
  obtain ⟨h2, h3⟩ := h1 s (Ico_subset_Icc_self hs)
  rw [← Φ.future_iff hκ h2, Φ.dexp_dlog h2, h3]
  exact hc.prop s hs

include he hk hkρ in
/-- heights in the coordinates are bounded by differences of the time function -/
theorem height_le (hκ : 0 < κ) {c : ℝ → M} {v : ℝ → E} {b' : ℝ} (hb : 0 ≤ b') (h0 : c 0 = p)
    (hρ : 0 < ρ)
    (hc : CurveOn S.Future c v 0 b') (hU : ∀ s ∈ Icc 0 b', c s ∈ Φ.exp '' Metric.ball 0 ρ) :
    ⟪e, Φ.log (c b')⟫ ≤ 5 / 3 * ((S.t (c b') - S.t p) / κ) ∧
      ‖Φ.log (c b')‖ ≤ 2 * ⟪e, Φ.log (c b')⟫ := by
  have C := Φ.estimates he hk hkρ
  obtain ⟨h1, h2⟩ := Φ.coord_curve hκ hc hU
  obtain ⟨t1, t2⟩ := Spacetime.t_curve hc
  have hlog0 : Φ.log (c 0) = 0 := by
    rw [h0, Φ.log_p hρ]
  have hnear : ∀ s ∈ Ico 0 b', ‖Φ.D (Φ.log (c s)) (Φ.dlog (Φ.log (c s)) (v s)) -
      Φ.dlog (Φ.log (c s)) (v s)‖ ≤ 1 / 5 * ‖Φ.dlog (Φ.log (c s)) (v s)‖ := fun s hs =>
    C.near _ (h1 s (Ico_subset_Icc_self hs)).1 _
  constructor
  · have hi : ContinuousOn (fun s => κ * ⟪e, Φ.log (c s)⟫) (Icc 0 b') :=
      continuousOn_const.mul (continuousOn_const.inner h2.cont)
    have := image_le_of_deriv_right_le_deriv_boundary
      (f := fun s => κ * ⟪e, Φ.log (c s)⟫) (B := fun s => 5 / 3 * (S.t (c s) - S.t p)) hi
      (fun s hs => (HasDerivWithinAt.inner_const e (h2.deriv s hs)).const_mul κ)
      (by simp only [hlog0]; simp [h0]) (continuousOn_const.mul (t1.sub continuousOn_const))
      (fun s hs => ((t2 s hs).sub_const _).const_mul _) (fun s hs => ?_) (right_mem_Icc.2 hb)
    · rw [mul_div_assoc', le_div_iff₀ hκ]
      linarith
    · have h3 := CausalRegion.time_comp_le he (hnear s hs) (h2.fut s hs)
      obtain ⟨h4, h5⟩ := h1 s (Ico_subset_Icc_self hs)
      have h6 := Φ.time _ h4 _ (h2.fut s hs)
      rw [Φ.dexp_dlog h4, h5] at h6
      nlinarith [mul_le_mul_of_nonneg_left h3 hκ.le]
  · -- integrate the slope bound
    have h3 := cone_bound (e := e) (m := CausalVolume.slope (1 / 2)) hb h2.cont h2.deriv fun s hs =>
      slope_upper he zero_le_one le_rfl (hnear s hs) (h2.fut s hs)
    simp only [hlog0, sub_zero] at h3
    have h5 := slope_sq_le (ε := 1 / 2) (by norm_num) le_rfl
    have h6 : 1 ≤ CausalVolume.slope (1 / 2) := one_le_slope (by norm_num) le_rfl
    have h7 := norm_nonneg (sp e (Φ.log (c b')))
    have h8 : 0 ≤ ⟪e, Φ.log (c b')⟫ := by
      by_contra hn
      push Not at hn
      nlinarith
    have h4 : ‖sp e (Φ.log (c b'))‖ ^ 2 ≤ CausalVolume.slope (1 / 2) ^ 2 * ⟪e, Φ.log (c b')⟫ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [norm_sp_sq he] at h4
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg ⟪e, Φ.log (c b')⟫]

include he hk hkρ in
/-- **Nothing escapes.** A causal curve from `p` whose height is small compared with `κ ρ` stays in
the coordinate ball. -/
theorem localize [T2Space M] (hκ : 0 < κ) (hρ : 0 < ρ) {c : ℝ → M} {v : ℝ → E} (h0 : c 0 = p)
    (hc : CurveOn S.Future c v 0 1) (hh : 10 / 3 * ((S.t (c 1) - S.t p) / κ) < ρ) :
    ∀ s ∈ Icc (0:ℝ) 1, c s ∈ Φ.exp '' Metric.ball 0 ρ := by
  set U := Φ.exp '' Metric.ball 0 ρ with hU
  set r := 10 / 3 * ((S.t (c 1) - S.t p) / κ) with hr
  set K := Φ.exp '' Metric.closedBall 0 r with hK
  have hKc : IsClosed K := by
    refine ((isCompact_closedBall (0:E) r).image_of_continuousOn fun z hz => ?_).isClosed
    exact (Φ.exp_deriv z (lt_of_le_of_lt (by simpa using hz) hh)).continuousAt.continuousWithinAt
  have hKU : K ⊆ U := image_mono (Metric.closedBall_subset_ball hh)
  by_contra hne
  push Not at hne
  set B : Set ℝ := Icc 0 1 ∩ c ⁻¹' Uᶜ with hB
  have hBc : IsClosed B :=
    hc.cont.preimage_isClosed_of_isClosed isClosed_Icc Φ.isOpen_image.isClosed_compl
  have hBne : B.Nonempty := by obtain ⟨s, hs, h⟩ := hne; exact ⟨s, hs, h⟩
  have hBb : BddBelow B := ⟨0, fun x hx => hx.1.1⟩
  obtain ⟨hsI, hsU⟩ : sInf B ∈ B := hBc.csInf_mem hBne hBb
  set s₀ := sInf B with hs₀
  have hs0 : 0 < s₀ := by
    refine lt_of_le_of_ne hsI.1 fun h => hsU ?_
    rw [← h, h0]
    exact ⟨0, by simpa using hρ, Φ.exp_zero⟩
  have hlt : ∀ s ∈ Ico 0 s₀, c s ∈ U := fun s hs => by
    by_contra h
    exact absurd (csInf_le hBb ⟨⟨hs.1, hs.2.le.trans hsI.2⟩, h⟩) (not_le.2 hs.2)
  have hltK : ∀ s ∈ Ico 0 s₀, c s ∈ K := fun s hs => by
    have hs1 : s ≤ 1 := hs.2.le.trans hsI.2
    have hU' : ∀ x ∈ Icc 0 s, c x ∈ U := fun x hx => hlt x ⟨hx.1, hx.2.trans_lt hs.2⟩
    have hcs := hc.mono le_rfl hs1
    obtain ⟨h1, h2⟩ := Φ.height_le he hk hkρ hκ hs.1 h0 hρ hcs hU'
    obtain ⟨h3, h4⟩ := (Φ.coord_curve hκ hcs hU').1 s (right_mem_Icc.2 hs.1)
    rw [← h4]
    refine mem_image_of_mem _ ?_
    rw [mem_closedBall_zero_iff, hr]
    have h5 := Spacetime.t_mono_curve hc hs.1 hs1 le_rfl
    have h6 : (S.t (c s) - S.t p) / κ ≤ (S.t (c 1) - S.t p) / κ :=
      div_le_div_of_nonneg_right (by linarith) hκ.le
    linarith
  have hmem : c s₀ ∈ K := by
    have hne : (𝓝[Iio s₀] s₀).NeBot := inferInstance
    have h1 : Tendsto c (𝓝[Ico 0 s₀] s₀) (𝓝 (c s₀)) :=
      (hc.cont s₀ hsI).mono_left (nhdsWithin_mono _ fun x hx => ⟨hx.1, hx.2.le.trans hsI.2⟩)
    have h2 : (𝓝[Ico 0 s₀] s₀).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hs0]; infer_instance
    exact hKc.mem_of_tendsto h1 (eventually_mem_nhdsWithin.mono hltK)
  exact hsU (hKU hmem)

/-- coordinate curves give curves in the spacetime -/
theorem push_curve (hκ : 0 < κ) {z z' : ℝ → E} {a b' : ℝ} (hz : CausalCurve e Φ.D z z' a b')
    (hb : ∀ s ∈ Icc a b', ‖z s‖ < ρ) :
    CurveOn S.Future (fun s => Φ.exp (z s)) (fun s => Φ.dexp (z s) (z' s)) a b' :=
  ⟨fun s hs => (Φ.exp_deriv _ (hb s hs)).continuousAt.comp_continuousWithinAt (hz.cont s hs),
    fun s hs => hasVel_push (hz.deriv s hs) (Φ.exp_deriv _ (hb s (Ico_subset_Icc_self hs))),
    fun s hs => (Φ.future_iff hκ (hb s (Ico_subset_Icc_self hs)) _).2 (hz.fut s hs)⟩

/-- the coframe is Lipschitz near the centre -/
theorem lipschitz (hρ : 0 < ρ) :
    ∃ Λ : ℝ, ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖Φ.D z - Φ.D z'‖ ≤ Λ * ‖z - z'‖ :=
  lipschitz_of_cont Φ.normal Φ.D'_cont hρ

include he hk hkρ in
/-- What a causal curve from `p` to a nearby point looks like in the coordinates. -/
theorem cost_coord [T2Space M] (hκ : 0 < κ) (hρ : 0 < ρ) {q : M} {L : ℝ}
    (h : S.Cost S.LeSpeed p q L) (hh : 8 * (S.t q - S.t p) ≤ κ * ρ) :
    ∃ w, Φ.exp w = q ∧ Fut e w ∧ ⟪e, w⟫ ≤ 5 / 3 * ((S.t q - S.t p) / κ) ∧ ‖w‖ ≤ 2 * ⟪e, w⟫ ∧
      4 * ⟪e, w⟫ < ρ ∧ L ≤ √(-mink e w w) := by
  obtain ⟨c, v, ℓ, ℓ', h1, h2, rfl, h4, h5, h6, h7⟩ := h
  have hr : (S.t (c 1) - S.t p) / κ ≤ ρ / 8 := by
    rw [div_le_iff₀ hκ]; linarith
  have hU := Φ.localize he hk hkρ hκ hρ h2 h1 (by linarith)
  obtain ⟨c1, c2⟩ := Φ.coord_curve hκ h1 hU
  obtain ⟨e1, e2⟩ := Φ.height_le he hk hkρ hκ zero_le_one h2 hρ h1 hU
  have C := Φ.estimates he hk hkρ
  obtain ⟨Λ, hΛ⟩ := Φ.lipschitz hρ
  have hlog0 : Φ.log (c 0) = 0 := by
    rw [h2, Φ.log_p hρ]
  have h4w : 4 * ⟪e, Φ.log (c 1)⟫ < ρ := by linarith
  refine ⟨Φ.log (c 1), (c1 1 (by simp)).2,
    fut_along he C hΛ c2 hlog0 (fun s hs => (c1 s hs).1) h4w hρ 1 (by simp), e1, e2, h4w, ?_⟩
  rw [h7]
  refine length_le he C hΛ c2 hlog0 (fun s hs => (c1 s hs).1) hρ h4w h4 h5
    (fun s hs => (h6 s hs).1) fun s hs => ?_
  obtain ⟨h8, h9⟩ := c1 s (Ico_subset_Icc_self hs)
  have h10 := (h6 s hs).2
  rwa [← h9, ← Φ.dexp_dlog h8 (v s), Φ.speed_eq h8] at h10

omit [MeasurableSpace M] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] Φ in
theorem _root_.CausalRegion.radial_curve {Φ : E → E →L[ℝ] E} {w : E} (hw : Fut e w)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, Φ (s • w) w = w) :
    CausalCurve e Φ (fun s => s • w) (fun _ => w) 0 1 :=
  ⟨by fun_prop, fun s _ => (ray_deriv w s).hasDerivWithinAt, fun s hs => by
    rw [hr s (Ico_subset_Icc_self hs)]; exact hw⟩

/-- The ray to `w` is a causal curve of length `√(-mink w w)`. -/
theorem ray_cost (hκ : 0 < κ) {w : E} (hwρ : ‖w‖ < ρ) (hw : Fut e w) :
    S.Cost S.EqSpeed p (Φ.exp w) (√(-mink e w w)) := by
  have hr : ∀ s ∈ Icc (0:ℝ) 1, Φ.D (s • w) w = w := fun s hs => D_radial Φ.normal hwρ hs
  have hb : ∀ s ∈ Icc (0:ℝ) 1, ‖s • w‖ < ρ := fun s hs => ray_mem hwρ hs
  refine ⟨_, _, fun s => s * √(-mink e w w), fun _ => √(-mink e w w),
    Φ.push_curve hκ (radial_curve hw hr) hb, by simp [Φ.exp_zero], by simp, by fun_prop,
    fun s _ => ?_, fun s hs => ?_, by simp⟩
  · simpa using ((hasDerivAt_id s).mul_const (√(-mink e w w))).hasDerivWithinAt
  · have hs' := Ico_subset_Icc_self hs
    change _ = S.speed _ _
    rw [Φ.speed_eq (hb s hs'), hr s hs']

end NormalChart
end CausalRegion
