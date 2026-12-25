import CausalRegion.Curve

/-!
# Spacetimes, causal order and Lorentzian distance

`Spacetime E M` is a manifold `M` modelled on `E`, with a metric `g`, a time function `t` and a volume
measure. The causal order is given by future directed causal curves, the distance by their lengths.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory

namespace CausalRegion

/-- A manifold with a metric `g`, a differentiable function `t` that orients time, and a measure. -/
structure Spacetime (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [MeasurableSpace M] where
  /-- the metric; `E` is the tangent space at every point -/
  g : M → E →L[ℝ] E →L[ℝ] ℝ
  /-- the time function -/
  t : M → ℝ
  /-- its differential -/
  dt : M → E →L[ℝ] ℝ
  t_deriv : ∀ x, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) t x (dt x)
  /-- the volume measure; `NormalChart.vol_eq` ties it to `g` -/
  vol : Measure M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [MeasurableSpace M]

namespace Spacetime
variable (S : Spacetime E M)

/-- `v` is future directed causal at `x` (or zero) -/
def Future (x : M) (v : E) : Prop := S.g x v v ≤ 0 ∧ 0 ≤ S.dt x v

/-- `√(-g(v, v))` -/
noncomputable def speed (x : M) (v : E) : ℝ := √(-S.g x v v)

/-- the causal relation `p ≤ q`: there is a future directed causal curve from `p` to `q` -/
def le (p q : M) : Prop :=
  ∃ (c : ℝ → M) (v : ℝ → E), CurveOn S.Future c v 0 1 ∧ c 0 = p ∧ c 1 = q

/-- lengths of future directed causal curves from `p` to `q` -/
def lengths (p q : M) : Set ℝ :=
  {L | ∃ (c : ℝ → M) (v : ℝ → E) (ℓ : ℝ → ℝ), CurveOn S.Future c v 0 1 ∧ c 0 = p ∧ c 1 = q ∧
    ContinuousOn ℓ (Icc 0 1) ∧
    (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt ℓ (S.speed (c s) (v s)) (Ici s) s) ∧ L = ℓ 1 - ℓ 0}

/-- Lorentzian distance: the supremum of the lengths (`0` if there is no curve) -/
noncomputable def dist (p q : M) : ℝ := sSup (S.lengths p q)

/-- the causal diamond `J(p, q)` -/
def diamond (p q : M) : Set M := {x | S.le p x ∧ S.le x q}

/-! ### Curves with a cost -/

/-- A causal curve from `p` to `q` with a function `ℓ` whose right derivative is related to the
velocity by `N`. Auxiliary; covers lengths and lower bounds for lengths. -/
def Cost (N : M → E → ℝ → Prop) (p q : M) (L : ℝ) : Prop :=
  ∃ (c : ℝ → M) (v : ℝ → E) (ℓ ℓ' : ℝ → ℝ), CurveOn S.Future c v 0 1 ∧ c 0 = p ∧ c 1 = q ∧
    ContinuousOn ℓ (Icc 0 1) ∧ (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt ℓ (ℓ' s) (Ici s) s) ∧
    (∀ s ∈ Ico (0:ℝ) 1, N (c s) (v s) (ℓ' s)) ∧ L = ℓ 1 - ℓ 0

/-- the rate is the speed -/
def EqSpeed (x : M) (v : E) (a : ℝ) : Prop := a = S.speed x v
/-- the rate is at most the speed -/
def LeSpeed (x : M) (v : E) (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ S.speed x v

/-- compatible with positive rescaling -/
def Homog (N : M → E → ℝ → Prop) : Prop := ∀ x v a l, 0 < l → N x v a → N x (l • v) (l * a)

variable {S}

theorem Future.smul {x : M} {v : E} (h : S.Future x v) {l : ℝ} (hl : 0 < l) : S.Future x (l • v) := by
  refine ⟨?_, ?_⟩
  · have h1 : S.g x (l • v) (l • v) = l * (l * S.g x v v) := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos hl.le (mul_nonpos_of_nonneg_of_nonpos hl.le h.1)
  · rw [map_smul, smul_eq_mul]; exact mul_nonneg hl.le h.2

theorem speed_smul (x : M) (v : E) {l : ℝ} (hl : 0 < l) : S.speed x (l • v) = l * S.speed x v := by
  have h1 : -S.g x (l • v) (l • v) = l ^ 2 * -S.g x v v := by
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
  rw [speed, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le, speed]

theorem homog_eq : Homog S.EqSpeed := fun x v a l hl h => by
  unfold EqSpeed at *; rw [speed_smul x v hl, h]

theorem homog_le : Homog S.LeSpeed := fun x v a l hl h =>
  ⟨mul_nonneg hl.le h.1, by rw [speed_smul x v hl]; exact mul_le_mul_of_nonneg_left h.2 hl.le⟩

theorem mem_lengths {p q : M} {L : ℝ} : L ∈ S.lengths p q ↔ S.Cost S.EqSpeed p q L := by
  constructor
  · rintro ⟨c, v, ℓ, h1, h2, h3, h4, h5, h6⟩
    exact ⟨c, v, ℓ, fun s => S.speed (c s) (v s), h1, h2, h3, h4, h5, fun _ _ => rfl, h6⟩
  · rintro ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨c, v, ℓ, h1, h2, h3, h4, fun s hs => (h6 s hs) ▸ h5 s hs, h7⟩

theorem Cost.weaken {p q : M} {L : ℝ} (h : S.Cost S.EqSpeed p q L) : S.Cost S.LeSpeed p q L := by
  obtain ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, fun s hs =>
    ⟨by rw [h6 s hs]; exact Real.sqrt_nonneg _, (h6 s hs).le⟩, h7⟩

theorem Cost.le {N : M → E → ℝ → Prop} {p q : M} {L : ℝ} (h : S.Cost N p q L) : S.le p q := by
  obtain ⟨c, v, ℓ, ℓ', h1, h2, h3, -⟩ := h
  exact ⟨c, v, h1, h2, h3⟩

theorem le.cost {p q : M} (h : S.le p q) : S.Cost S.LeSpeed p q 0 := by
  obtain ⟨c, v, h1, h2, h3⟩ := h
  exact ⟨c, v, fun _ => 0, fun _ => 0, h1, h2, h3, continuousOn_const,
    fun _ _ => hasDerivWithinAt_const _ _ _, fun _ _ => ⟨le_rfl, Real.sqrt_nonneg _⟩, by simp⟩

/-- the constant curve -/
theorem cost_refl {N : M → E → ℝ → Prop} (p : M) (hN : N p 0 0) : S.Cost N p p 0 := by
  refine ⟨fun _ => p, fun _ => 0, fun _ => 0, fun _ => 0, ⟨continuousOn_const, fun s _ => ?_,
    fun s _ => ⟨by simp, by simp⟩⟩, rfl, rfl, continuousOn_const,
    fun _ _ => hasDerivWithinAt_const _ _ _, fun _ _ => hN, by simp⟩
  have h1 := hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (c := p) (s := Ici s) (x := s)
  have h2 : (0 : ℝ →L[ℝ] E) = ContinuousLinearMap.toSpanSingleton ℝ (0:E) := by ext; simp
  exact HasMFDerivWithinAt.congr_mfderiv h1 h2

/-- a piece of a curve on any interval -/
theorem cost_of_Icc {N : M → E → ℝ → Prop} (hN : Homog N) (h0 : ∀ p, N p 0 0) {c : ℝ → M}
    {v : ℝ → E} {ℓ ℓ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h1 : CurveOn S.Future c v a b)
    (h2 : ContinuousOn ℓ (Icc a b)) (h3 : ∀ s ∈ Ico a b, HasDerivWithinAt ℓ (ℓ' s) (Ici s) s)
    (h4 : ∀ s ∈ Ico a b, N (c s) (v s) (ℓ' s)) : S.Cost N (c a) (c b) (ℓ b - ℓ a) := by
  rcases hab.eq_or_lt with h | h
  · subst h
    rw [sub_self]; exact cost_refl _ (h0 _)
  · have hl : 0 < b - a := sub_pos.2 h
    have e0 : (b - a) * 0 + a = a := by ring
    have e1 : (b - a) * 1 + a = b := by ring
    have hI : ∀ s ∈ Ico (0:ℝ) 1, (b - a) * s + a ∈ Ico a b := fun s hs =>
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    refine ⟨fun r => c ((b - a) * r + a), fun r => (b - a) • v ((b - a) * r + a),
      fun r => ℓ ((b - a) * r + a), fun r => (b - a) * ℓ' ((b - a) * r + a),
      CurveOn.affine hl (fun x u hu => hu.smul hl) (by rw [e0, e1]; exact h1), by simp only [e0],
      by simp only [e1], h2.comp (by fun_prop) (fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩),
      deriv_affine hl (by rw [e0, e1]; exact h3), fun s hs => hN _ _ _ _ hl (h4 _ (hI s hs)), ?_⟩
    simp only [e0, e1]

theorem le_of_Icc {c : ℝ → M} {v : ℝ → E} {a b : ℝ} (hab : a ≤ b) (h1 : CurveOn S.Future c v a b) :
    S.le (c a) (c b) :=
  (cost_of_Icc (S := S) (N := S.LeSpeed) homog_le (fun _ => ⟨le_rfl, Real.sqrt_nonneg _⟩) (ℓ := fun _ => 0)
    (ℓ' := fun _ => 0) hab h1 continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    fun _ _ => ⟨le_rfl, Real.sqrt_nonneg _⟩).le

/-- Joining two curves; the joint is at parameter `1/2`. -/
theorem Cost.join {N : M → E → ℝ → Prop} (hN : Homog N) {p x q : M} {L L' : ℝ}
    (h : S.Cost N p x L) (h' : S.Cost N x q L') :
    ∃ (c : ℝ → M) (v : ℝ → E) (ℓ ℓ' : ℝ → ℝ), CurveOn S.Future c v 0 1 ∧ c 0 = p ∧ c 1 = q ∧
    ContinuousOn ℓ (Icc 0 1) ∧ (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt ℓ (ℓ' s) (Ici s) s) ∧
    (∀ s ∈ Ico (0:ℝ) 1, N (c s) (v s) (ℓ' s)) ∧ L + L' = ℓ 1 - ℓ 0 ∧ c (1 / 2) = x := by
  obtain ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨c₂, v₂, m, m', k1, k2, k3, k4, k5, k6, k7⟩ := h'
  have two : (0:ℝ) < 2 := by norm_num
  have a0 : (2:ℝ) * 0 + 0 = 0 := by norm_num
  have a1 : (2:ℝ) * (1 / 2) + 0 = 1 := by norm_num
  have b0 : (2:ℝ) * (1 / 2) + -1 = 0 := by norm_num
  have b1 : (2:ℝ) * 1 + -1 = 1 := by norm_num
  have hF : ∀ (x : M) (u : E), S.Future x u → S.Future x ((2:ℝ) • u) := fun x u hu => hu.smul two
  have c1 := CurveOn.affine (P := S.Future) (c := c) (v := v) (a := 0) (b := 1 / 2) (l := 2) (m := 0)
    two hF (by rw [a0, a1]; exact h1)
  have c2 := CurveOn.affine (P := S.Future) (c := c₂) (v := v₂) (a := 1 / 2) (b := 1) (l := 2)
    (m := -1) two hF (by rw [b0, b1]; exact k1)
  have d1 := deriv_affine (a := 0) (b := 1 / 2) (l := 2) (m := 0) (f := ℓ) (f' := ℓ') two
    (by rw [a0, a1]; exact h5)
  have d2 := deriv_affine (a := 1 / 2) (b := 1) (l := 2) (m := -1)
    (f := fun s => m s + (ℓ 1 - m 0)) (f' := m') two
    (by rw [b0, b1]; exact fun s hs => (k5 s hs).add_const _)
  have half0 : (0:ℝ) ≤ 1 / 2 := by norm_num
  have half1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have j1 : c (2 * (1 / 2) + 0) = c₂ (2 * (1 / 2) + -1) := by rw [a1, b0, h3, k2]
  have j2 : ℓ (2 * (1 / 2) + 0) = m (2 * (1 / 2) + -1) + (ℓ 1 - m 0) := by rw [a1, b0]; ring
  refine ⟨_, _, _, _, CurveOn.glue (c₁ := fun r => c (2 * r + 0))
    (c₂ := fun r => c₂ (2 * r + -1)) half0 half1 j1 c1 c2, ?_, ?_,
    glue_cont (f₁ := fun r => ℓ (2 * r + 0)) (f₂ := fun r => m (2 * r + -1) + (ℓ 1 - m 0))
      half0 half1 j2 ?_ ?_, glue_deriv j2 d1 d2, fun s hs => ?_, ?_, ?_⟩
  · rw [glue_left j1 half0]; simp only [a0, h2]
  · rw [glue_right half1]; simp only [b1, k3]
  · exact h4.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact (k4.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).add
      continuousOn_const
  · rcases lt_or_ge s (1 / 2) with hsb | hsb
    · simp only [glue, hsb, ite_true]
      exact hN _ _ _ _ two (h6 _ ⟨by linarith [hs.1], by linarith⟩)
    · simp only [glue, not_lt.2 hsb, ite_false]
      exact hN _ _ _ _ two (k6 _ ⟨by linarith, by linarith [hs.2]⟩)
  · rw [glue_left (f₁ := fun r => ℓ (2 * r + 0)) (f₂ := fun r => m (2 * r + -1) + (ℓ 1 - m 0)) j2 half0,
      glue_right half1]
    simp only [a0, b1, h7, k7]; ring
  · rw [glue_left j1 le_rfl]; simp only [a1, h3]

theorem Cost.trans {N : M → E → ℝ → Prop} (hN : Homog N) {p x q : M} {L L' : ℝ}
    (h : S.Cost N p x L) (h' : S.Cost N x q L') : S.Cost N p q (L + L') := by
  obtain ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, h6, h7, -⟩ := h.join hN h'
  exact ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, h6, h7⟩

theorem le_refl (p : M) : S.le p p :=
  (cost_refl (S := S) (N := S.LeSpeed) p ⟨le_rfl, Real.sqrt_nonneg _⟩).le

theorem le_trans {p x q : M} (h : S.le p x) (h' : S.le x q) : S.le p q :=
  (h.cost.trans homog_le h'.cost).le

/-- a causal curve from `p` to `q` through a given point of the diamond -/
theorem exists_through {p x q : M} (h : S.le p x) (h' : S.le x q) :
    ∃ (c : ℝ → M) (v : ℝ → E), CurveOn S.Future c v 0 1 ∧ c 0 = p ∧ c 1 = q ∧ c (1 / 2) = x := by
  obtain ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.cost.join homog_le h'.cost
  exact ⟨c, v, h1, h2, h3, h8⟩

theorem t_curve {c : ℝ → M} {v : ℝ → E} {a b : ℝ} (h : CurveOn S.Future c v a b) :
    ContinuousOn (fun s => S.t (c s)) (Icc a b) ∧
    ∀ s ∈ Ico a b, HasDerivWithinAt (fun s => S.t (c s)) (S.dt (c s) (v s)) (Ici s) s :=
  ⟨fun s hs => ((S.t_deriv (c s)).continuousAt.comp_continuousWithinAt (h.cont s hs)),
    fun s hs => (h.vel s hs).comp (S.t_deriv (c s))⟩

/-- time increases along causal curves -/
theorem t_mono_curve {c : ℝ → M} {v : ℝ → E} {a b : ℝ} (h : CurveOn S.Future c v a b) {r s : ℝ}
    (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) : S.t (c r) ≤ S.t (c s) := by
  obtain ⟨h1, h2⟩ := t_curve (h.mono hr hs)
  exact image_le_of_deriv_right_le_deriv_boundary (f := fun _ => S.t (c r)) (f' := fun _ => 0)
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) le_rfl h1 h2
    (fun x hx => (h.prop x ⟨hr.trans hx.1, hx.2.trans_le hs⟩).2) (right_mem_Icc.2 hrs)

theorem t_mono {p q : M} (h : S.le p q) : S.t p ≤ S.t q := by
  obtain ⟨c, v, h1, rfl, rfl⟩ := h
  exact t_mono_curve h1 le_rfl zero_le_one le_rfl

end Spacetime
end CausalRegion
