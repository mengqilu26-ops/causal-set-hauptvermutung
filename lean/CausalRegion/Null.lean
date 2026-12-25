import CausalRegion.Chart

/-!
# The volume estimate for every causal pair

`G2_of_chart` covers timelike endpoints. A null endpoint `w` is a limit of the timelike endpoints
`w + δ e`, whose diamonds contain that of `w`; so its diamond has volume zero, and the estimate holds
for all future causal `w`.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume

namespace CausalRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- a causal curve in the coordinates as a curve with velocities -/
theorem causalCurve_iff {e : E} {D : E → E →L[ℝ] E} {c c' : ℝ → E} {a b : ℝ} :
    CausalCurve e D c c' a b ↔ CurveOn (fun z u => Fut e (D z u)) c c' a b :=
  ⟨fun h => ⟨h.cont, fun s hs => hasVel_iff.2 (h.deriv s hs), h.fut⟩,
    fun h => ⟨h.cont, fun s hs => hasVel_iff.1 (h.vel s hs), h.prop⟩⟩

theorem fut_smul {e u : E} (h : Fut e u) {l : ℝ} (hl : 0 < l) : Fut e (l • u) := by
  refine ⟨?_, ?_⟩
  · rw [mink_smul_left, mink_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hl.le (mul_nonpos_of_nonneg_of_nonpos hl.le h.1)
  · rw [real_inner_smul_right]; exact mul_nonneg hl.le h.2

/-- Diamonds grow when the endpoint moves up. -/
theorem diamond_mono {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {w : E} {δ : ℝ} (hδ : 0 < δ) (hw : ‖w‖ + δ < ρ) :
    Diamond e D ρ w ⊆ Diamond e D ρ (w + δ • e) := by
  rintro x ⟨c, c', hc, h0, h1, hb, r, hr, rfl⟩
  have two : (0:ℝ) < 2 := by norm_num
  have a0 : (2:ℝ) * 0 + 0 = 0 := by norm_num
  have a1 : (2:ℝ) * (1 / 2) + 0 = 1 := by norm_num
  have half0 : (0:ℝ) ≤ 1 / 2 := by norm_num
  have half1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hP : ∀ x u : E, Fut e (D x u) → Fut e (D x ((2:ℝ) • u)) := fun x u hu => by
    rw [map_smul]; exact fut_smul hu two
  have c1 := CurveOn.affine (P := fun z u => Fut e (D z u)) (c := c) (v := c') (a := 0) (b := 1 / 2)
    (l := 2) (m := 0) two hP (by rw [a0, a1]; exact causalCurve_iff.1 hc)
  have hn : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ‖w + ((2 * s - 1) * δ) • e‖ < ρ := fun s hs => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hs.1])]
    nlinarith [hs.2]
  have c2 : CurveOn (fun z u => Fut e (D z u)) (fun s : ℝ => w + ((2 * s - 1) * δ) • e)
      (fun _ => (2 * δ) • e) (1 / 2) 1 := by
    refine causalCurve_iff.1 ⟨by fun_prop, fun s _ => ?_, fun s hs => ?_⟩
    · have h2 : HasDerivAt (fun s : ℝ => (2 * s - 1) * δ) (2 * δ) s := by
        simpa using (((hasDerivAt_id s).const_mul 2).sub_const 1).mul_const δ
      exact ((h2.smul_const e).const_add w).hasDerivWithinAt
    · rw [map_smul]
      refine fut_smul ?_ (by positivity)
      have h3 := C.near _ (hn s (Ico_subset_Icc_self hs)) e
      rw [he, mul_one] at h3
      have h4 : FutS e (D (w + ((2 * s - 1) * δ) • e) e) :=
        futS_of_near he (β := 1) (by rw [one_smul]; linarith)
      exact ⟨h4.1.le, h4.2.le⟩
  have j : c (2 * (1 / 2) + 0) = w + ((2 * (1 / 2) - 1) * δ) • e := by
    rw [a1, h1]; norm_num
  have g := CurveOn.glue (c₁ := fun s => c (2 * s + 0))
    (c₂ := fun s : ℝ => w + ((2 * s - 1) * δ) • e) half0 half1 j c1 c2
  refine ⟨_, _, causalCurve_iff.2 g, ?_, ?_, fun s hs => ?_, r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  · rw [glue_left j half0]; simp only [a0, h0]
  · rw [glue_right half1]; norm_num
  · rcases le_total s (1 / 2) with h | h
    · rw [glue_left j h]
      exact hb _ ⟨by linarith [hs.1], by linarith⟩
    · rw [glue_right h]; exact hn s ⟨h, hs.2⟩
  · rw [glue_left j (by linarith [hr.2])]
    exact congrArg c (by ring)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The diamond of a null endpoint has volume zero.** -/
theorem null_volume {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    (hρ : 0 < ρ) {w : E} (hw : Fut e w) (h0 : mink e w w = 0) (hwρ : 4 * ⟪e, w⟫ < ρ) :
    diamondVol e D ρ w = 0 := by
  set a := ⟪e, w⟫ with ha
  have hwn : ‖w‖ ≤ 2 * a := (norm_le_two_time he (u := w) (v := w) (by simp) hw).2
  have hd : finrank ℝ E ≠ 0 := by
    have : Nontrivial E := ⟨e, 0, fun h => by simp [h] at he⟩
    exact (finrank_pos (R := ℝ) (M := E)).ne'
  set B : ℝ := (1 + 8 * 4 ^ finrank ℝ E) * flatConst e with hB
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (B * √(2 * δ * a + δ ^ 2) ^ finrank ℝ E))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun δ : ℝ => ENNReal.ofReal (B * √(2 * δ * a + δ ^ 2) ^ finrank ℝ E) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hd] using h2
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  have h5 : (0:ℝ) < (ρ - 4 * a) / 4 := by linarith
  filter_upwards [Ioo_mem_nhdsGT h5] with δ hδ
  have hm : mink e (w + δ • e) (w + δ • e) = -(2 * δ * a + δ ^ 2) := by
    rw [mink_add_smul_e he, h0]; ring
  have hi : ⟪e, w + δ • e⟫ = a + δ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have ha0 : 0 ≤ a := hw.2
  have hpos : 0 < 2 * δ * a + δ ^ 2 := by have := hδ.1; positivity
  obtain ⟨g1, g2⟩ := G2_of_chart he C hΛ (w := w + δ • e)
    ⟨by rw [hm]; linarith, by rw [hi]; linarith [hδ.1]⟩ (by rw [hi]; linarith [hδ.2])
  refine (lintegral_mono_set (diamond_mono he C hδ.1 (by linarith [hδ.2]))).trans ?_
  change diamondVol e D ρ (w + δ • e) ≤ _
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  rw [ENNReal.le_ofReal_iff_toReal_le g1 (mul_nonneg hB0 (by positivity))]
  have g3 := (abs_le.1 g2).2
  rw [hm, hi, neg_neg] at g3
  have hF : 0 ≤ flatConst e * √(2 * δ * a + δ ^ 2) ^ finrank ℝ E :=
    mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hk1 : k * (a + δ) ^ 2 ≤ 1 := by
    have : (a + δ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by linarith [hδ.1]) (by linarith [hδ.2]) 2
    exact (mul_le_mul_of_nonneg_left this C.k_nonneg).trans C.small
  have h7 : 8 * 4 ^ finrank ℝ E * k * (a + δ) ^ 2 ≤ 8 * 4 ^ finrank ℝ E := by
    have : (0:ℝ) ≤ 8 * 4 ^ finrank ℝ E := by positivity
    calc _ = 8 * 4 ^ finrank ℝ E * (k * (a + δ) ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_right this hk1
  have h8 := mul_le_mul_of_nonneg_right h7 hF
  rw [hB]
  linarith

/-- (G2) in the coordinates for every future causal endpoint. -/
theorem G2_fut {e : E} (he : ‖e‖ = 1) {D : E → E →L[ℝ] E} {ρ k : ℝ} (C : Chart e D ρ k)
    {Λ : ℝ} (hΛ : ∀ z z', ‖z‖ ≤ ρ / 2 → ‖z'‖ ≤ ρ / 2 → ‖D z - D z'‖ ≤ Λ * ‖z - z'‖)
    (hρ : 0 < ρ) {w : E} (hw : Fut e w) (hwρ : 4 * ⟪e, w⟫ < ρ) :
    |(diamondVol e D ρ w).toReal - flatConst e * √(-mink e w w) ^ finrank ℝ E| ≤
      8 * 4 ^ finrank ℝ E * k * ⟪e, w⟫ ^ 2 * (flatConst e * √(-mink e w w) ^ finrank ℝ E) := by
  rcases hw.1.lt_or_eq with h | h
  · refine (G2_of_chart he C hΛ ⟨h, lt_of_le_of_ne hw.2 fun h0 => ?_⟩ hwρ).2
    have := norm_nonneg w
    have h2 := (norm_le_two_time he (u := w) (v := w) (by simp) hw).2
    rw [← h0, mul_zero] at h2
    rw [norm_le_zero_iff.1 h2] at h
    simp [mink] at h
  · have hd : finrank ℝ E ≠ 0 := by
      have : Nontrivial E := ⟨e, 0, fun h => by simp [h] at he⟩
      exact (finrank_pos (R := ℝ) (M := E)).ne'
    rw [null_volume he C hΛ hρ hw h hwρ, h]
    simp [hd]

namespace NormalChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Spacetime E M} {b : OrthonormalBasis ι ℝ E}
  {e : E} {ρ k κ : ℝ} {p : M} (Φ : NormalChart S b e ρ k κ p)
  (he : ‖e‖ = 1) (hk : 0 ≤ k) (hkρ : k * ρ ^ 2 ≤ 1)
include Φ he hk hkρ

/-- the causal diamond in the spacetime is the image of the diamond in the coordinates -/
theorem diamond_eq [T2Space M] (hκ : 0 < κ) (hρ : 0 < ρ) {w : E} (hw : ‖w‖ < ρ)
    (hh : 8 * (S.t (Φ.exp w) - S.t p) ≤ κ * ρ) :
    S.diamond p (Φ.exp w) = Φ.exp '' Diamond e Φ.D ρ w := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨c, v, h1, h2, h3, h4⟩ := Spacetime.exists_through hx hx'
    have hr : (S.t (c 1) - S.t p) / κ ≤ ρ / 8 := by
      rw [div_le_iff₀ hκ, h3]; linarith
    have hU := Φ.localize he hk hkρ hκ hρ h2 h1 (by linarith)
    obtain ⟨c1, c2⟩ := Φ.coord_curve hκ h1 hU
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    refine ⟨Φ.log (c (1 / 2)), ⟨_, _, c2, ?_, ?_, fun s hs => (c1 s hs).1, 1 / 2, hhalf, rfl⟩, ?_⟩
    · simp only [h2, Φ.log_p hρ]
    · simp only [h3, Φ.log_exp w hw]
    · rw [(c1 _ hhalf).2, h4]
  · rintro ⟨_, ⟨c, c', hc, h0, h1, hb, r, hr, rfl⟩, rfl⟩
    have := Φ.push_curve hκ hc hb
    have e0 : Φ.exp (c 0) = p := by rw [h0, Φ.exp_zero]
    constructor
    · have h2 := Spacetime.le_of_Icc (c := fun s => Φ.exp (c s)) hr.1 (this.mono le_rfl hr.2)
      simp only [e0] at h2
      exact h2
    · rw [← h1]
      exact Spacetime.le_of_Icc (c := fun s => Φ.exp (c s)) hr.2 (this.mono hr.1 le_rfl)

/-- **(G2) on the manifold**, for a pair of small height whose diamond is closed. -/
theorem G2_manifold [T2Space M] (hκ : 0 < κ) (hρ : 0 < ρ) {w : E} (hw : Fut e w)
    (hwρ : 4 * ⟪e, w⟫ < ρ)
    (hh : 8 * (S.t (Φ.exp w) - S.t p) ≤ κ * ρ) (hcl : IsClosed (S.diamond p (Φ.exp w))) :
    |(S.vol (S.diamond p (Φ.exp w))).toReal - flatConst e * √(-mink e w w) ^ finrank ℝ E| ≤
      8 * 4 ^ finrank ℝ E * k * ⟪e, w⟫ ^ 2 * (flatConst e * √(-mink e w w) ^ finrank ℝ E) := by
  have C := Φ.estimates he hk hkρ
  obtain ⟨Λ, hΛ⟩ := Φ.lipschitz hρ
  have hwn : ‖w‖ < ρ := by
    have := (norm_le_two_time he (u := w) (v := w) (by simp) hw).2
    linarith [norm_nonneg w]
  have hD := Φ.diamond_eq he hk hkρ hκ hρ hwn hh
  have hsub : Diamond e Φ.D ρ w ⊆ Metric.closedBall 0 (ρ / 2) := by
    rintro x ⟨c, c', hc, h0, h1, hb, r, hr, rfl⟩
    have := norm_le_time he C hc h0 hb hr
    rw [h1] at this
    rw [mem_closedBall_zero_iff]; linarith
  have hball : Metric.closedBall (0:E) (ρ / 2) ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (by linarith)
  have hset : Diamond e Φ.D ρ w =
      Metric.closedBall 0 (ρ / 2) ∩ Φ.exp ⁻¹' S.diamond p (Φ.exp w) := by
    ext z
    constructor
    · exact fun hz => ⟨hsub hz, by rw [mem_preimage, hD]; exact mem_image_of_mem _ hz⟩
    · rintro ⟨hz, hz'⟩
      rw [mem_preimage, hD] at hz'
      obtain ⟨z', h1, h2⟩ := hz'
      have h3 := congrArg Φ.log h2
      rw [Φ.log_exp _ (by simpa using hball (hsub h1)), Φ.log_exp _ (by simpa using hball hz)] at h3
      rwa [← h3]
  have hmeas : MeasurableSet (Diamond e Φ.D ρ w) := by
    rw [hset]
    refine (ContinuousOn.preimage_isClosed_of_isClosed (fun z hz => ?_) Metric.isClosed_closedBall
      hcl).measurableSet
    exact (Φ.exp_deriv z (by simpa using hball hz)).continuousAt.continuousWithinAt
  have hvol : S.vol (S.diamond p (Φ.exp w)) = diamondVol e Φ.D ρ w := by
    rw [hD, Φ.vol_eq _ hmeas (hsub.trans hball), ← CausalVolume.vol_eq b he Φ.normal, CausalVolume.vol,
      J_eq_diamond Φ.normal]
  rw [hvol]
  exact G2_fut he C hΛ hρ hw hwρ

end NormalChart
end CausalRegion
