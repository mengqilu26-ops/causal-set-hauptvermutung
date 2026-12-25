import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Minkowski algebra and the boost bound (step 1)

`E` is a real inner product space with a unit vector `e`, the time direction. The inner product is
the Euclidean one of the frame, and `mink e u v = ⟪u, v⟫ - 2 ⟪e, u⟫ ⟪e, v⟫` is the Minkowski form,
with signature `(-, +, ..., +)`.
-/

open scoped RealInnerProductSpace

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski form with time direction `e` -/
noncomputable def mink (e u v : E) : ℝ := ⟪u, v⟫ - 2 * ⟪e, u⟫ * ⟪e, v⟫

/-- spatial part -/
noncomputable def sp (e u : E) : E := u - ⟪e, u⟫ • e

/-- closed future cone -/
def Fut (e u : E) : Prop := mink e u u ≤ 0 ∧ 0 ≤ ⟪e, u⟫

/-- open future cone -/
def FutS (e u : E) : Prop := mink e u u < 0 ∧ 0 < ⟪e, u⟫

theorem mink_comm (e u v : E) : mink e u v = mink e v u := by
  simp only [mink, real_inner_comm u v]; ring

theorem mink_add_left (e u v w : E) : mink e (u + v) w = mink e u w + mink e v w := by
  simp only [mink, inner_add_left, inner_add_right]; ring

theorem mink_add_right (e u v w : E) : mink e u (v + w) = mink e u v + mink e u w := by
  simp only [mink, inner_add_right]; ring

theorem mink_sub_left (e u v w : E) : mink e (u - v) w = mink e u w - mink e v w := by
  simp only [mink, inner_sub_left, inner_sub_right]; ring

theorem mink_sub_right (e u v w : E) : mink e u (v - w) = mink e u v - mink e u w := by
  simp only [mink, inner_sub_right]; ring

theorem mink_smul_left (e u v : E) (a : ℝ) : mink e (a • u) v = a * mink e u v := by
  simp only [mink, real_inner_smul_left, real_inner_smul_right]; ring

theorem mink_smul_right (e u v : E) (a : ℝ) : mink e u (a • v) = a * mink e u v := by
  simp only [mink, real_inner_smul_right]; ring

theorem mink_neg_left (e u v : E) : mink e (-u) v = -mink e u v := by
  simp only [mink, inner_neg_left, inner_neg_right]; ring

theorem mink_neg_right (e u v : E) : mink e u (-v) = -mink e u v := by
  simp only [mink, inner_neg_right]; ring

theorem mink_e_left {e : E} (he : ‖e‖ = 1) (v : E) : mink e e v = -⟪e, v⟫ := by
  simp only [mink, real_inner_self_eq_norm_sq, he]; ring

theorem continuous_mink (e : E) : Continuous fun p : E × E => mink e p.1 p.2 := by
  unfold mink; fun_prop

theorem norm_sq_eq_mink (e u : E) : ‖u‖ ^ 2 = mink e u u + 2 * ⟪e, u⟫ ^ 2 := by
  simp only [mink, real_inner_self_eq_norm_sq]; ring

theorem inner_sp {e : E} (he : ‖e‖ = 1) (u v : E) : ⟪sp e u, sp e v⟫ = ⟪u, v⟫ - ⟪e, u⟫ * ⟪e, v⟫ := by
  simp only [sp, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, real_inner_comm e u]
  ring

theorem norm_sp_sq {e : E} (he : ‖e‖ = 1) (u : E) : ‖sp e u‖ ^ 2 = ‖u‖ ^ 2 - ⟪e, u⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sp he, real_inner_self_eq_norm_sq]; ring

theorem mink_eq_sp {e : E} (he : ‖e‖ = 1) (u v : E) :
    mink e u v = ⟪sp e u, sp e v⟫ - ⟪e, u⟫ * ⟪e, v⟫ := by
  rw [inner_sp he, mink]; ring

theorem inner_e_sp {e : E} (he : ‖e‖ = 1) (u : E) : ⟪e, sp e u⟫ = 0 := by
  simp [sp, inner_sub_right, real_inner_smul_right, he]

theorem abs_mink_le {e : E} (he : ‖e‖ = 1) (u v : E) : |mink e u v| ≤ ‖u‖ * ‖v‖ := by
  -- `mink e u v = ⟪u - 2⟪e,u⟫e, v⟫`, and the reflection is an isometry
  have h1 : mink e u v = ⟪u - (2 * ⟪e, u⟫) • e, v⟫ := by
    simp only [mink, inner_sub_left, real_inner_smul_left]
  have h2 : ‖u - (2 * ⟪e, u⟫) • e‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, he, real_inner_comm e u]
    ring
  rw [h1, ← h2]
  exact abs_real_inner_le_norm _ _

theorem fut_iff {e : E} (he : ‖e‖ = 1) (u : E) : Fut e u ↔ ‖sp e u‖ ≤ ⟪e, u⟫ := by
  have h := mink_eq_sp he u u
  rw [real_inner_self_eq_norm_sq] at h
  constructor
  · rintro ⟨h1, h2⟩
    refine abs_le_of_sq_le_sq' ?_ h2 |>.2
    nlinarith
  · intro h1
    have h0 := norm_nonneg (sp e u)
    exact ⟨by nlinarith, by linarith⟩

theorem futS_iff {e : E} (he : ‖e‖ = 1) (u : E) : FutS e u ↔ ‖sp e u‖ < ⟪e, u⟫ := by
  have h := mink_eq_sp he u u
  rw [real_inner_self_eq_norm_sq] at h
  constructor
  · rintro ⟨h1, h2⟩
    refine abs_lt_of_sq_lt_sq' ?_ h2.le |>.2
    nlinarith
  · intro h1
    have h0 := norm_nonneg (sp e u)
    exact ⟨by nlinarith, by linarith⟩

theorem FutS.fut {e u : E} (h : FutS e u) : Fut e u := ⟨h.1.le, h.2.le⟩

theorem sp_add (e u v : E) : sp e (u + v) = sp e u + sp e v := by
  simp only [sp, inner_add_right, add_smul]; abel

theorem sp_sub (e u v : E) : sp e (u - v) = sp e u - sp e v := by
  simp only [sp, inner_sub_right, sub_smul]; abel

theorem sp_smul (e u : E) (a : ℝ) : sp e (a • u) = a • sp e u := by
  simp only [sp, real_inner_smul_right, smul_sub, smul_smul]

theorem sp_self {e : E} (he : ‖e‖ = 1) : sp e e = 0 := by
  simp [sp, he]

/-- Two future causal vectors have nonpositive product. -/
theorem Fut.mink_nonpos {e u v : E} (he : ‖e‖ = 1) (hu : Fut e u) (hv : Fut e v) :
    mink e u v ≤ 0 := by
  rw [fut_iff he] at hu hv
  rw [mink_eq_sp he]
  have h1 := real_inner_le_norm (sp e u) (sp e v)
  have h2 : ‖sp e u‖ * ‖sp e v‖ ≤ ⟪e, u⟫ * ⟪e, v⟫ :=
    mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  linarith

theorem Fut.add_futS {e u v : E} (he : ‖e‖ = 1) (hu : Fut e u) (hv : FutS e v) :
    FutS e (u + v) := by
  rw [fut_iff he] at hu
  rw [futS_iff he] at hv ⊢
  rw [sp_add, inner_add_right]
  linarith [norm_add_le (sp e u) (sp e v)]

/-- A causal vector whose product with a timelike future vector is nonpositive is future. -/
theorem fut_of_mink_nonpos {e u f : E} (he : ‖e‖ = 1) (hf : FutS e f) (hu : mink e u u ≤ 0)
    (h : mink e u f ≤ 0) : Fut e u := by
  refine ⟨hu, ?_⟩
  by_contra hneg
  push Not at hneg
  have h1 : Fut e (-u) := ⟨by simpa [mink_neg_left, mink_neg_right] using hu, by
    rw [inner_neg_right]; linarith⟩
  rw [fut_iff he] at h1
  rw [futS_iff he] at hf
  have h2 : mink e (-u) f < 0 := by
    rw [mink_eq_sp he]
    have h3 := real_inner_le_norm (sp e (-u)) (sp e f)
    have h4 : 0 < ⟪e, -u⟫ := by rw [inner_neg_right]; linarith
    have h5 : ‖sp e (-u)‖ * ‖sp e f‖ ≤ ⟪e, -u⟫ * ‖sp e f‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h6 : ⟪e, -u⟫ * ‖sp e f‖ < ⟪e, -u⟫ * ⟪e, f⟫ := mul_lt_mul_of_pos_left hf h4
    linarith
  rw [mink_neg_left] at h2
  linarith

/-! ## The Lorentz map exchanging `e` and `f` -/

/-- `f` is a unit future timelike vector -/
def UnitFut (e f : E) : Prop := mink e f f = -1 ∧ 0 < ⟪e, f⟫

theorem UnitFut.futS {e f : E} (h : UnitFut e f) : FutS e f := ⟨by rw [h.1]; norm_num, h.2⟩

/-- The Lorentz involution exchanging `e` and `f`: minus the reflection in `e + f`. -/
noncomputable def lor (e f : E) : E →L[ℝ] E :=
  -ContinuousLinearMap.id ℝ E -
    (1 + ⟪e, f⟫)⁻¹ • ((innerSL ℝ (e + f) - (2 * ⟪e, e + f⟫) • innerSL ℝ e).smulRight (e + f))

theorem lor_apply (e f x : E) :
    lor e f x = -x - ((1 + ⟪e, f⟫)⁻¹ * mink e x (e + f)) • (e + f) := by
  simp only [lor, sub_apply, neg_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, mink, smul_eq_mul]
  congr 3
  rw [real_inner_comm x (e + f)]; ring

section lor
variable {e f : E} (he : ‖e‖ = 1) (hf : UnitFut e f)
include he hf

theorem mink_n_n : mink e (e + f) (e + f) = -2 * (1 + ⟪e, f⟫) := by
  rw [mink_add_left, mink_add_right, mink_add_right, mink_comm e f e, mink_e_left he,
    mink_e_left he, hf.1, real_inner_self_eq_norm_sq, he]
  ring

theorem lor_mink (x y : E) : mink e (lor e f x) (lor e f y) = mink e x y := by
  have hN : (1 + ⟪e, f⟫) ≠ 0 := by have := hf.2; positivity
  simp only [lor_apply, mink_sub_left, mink_sub_right, mink_neg_left, mink_neg_right,
    mink_smul_left, mink_smul_right, mink_n_n he hf, mink_comm e (e + f) y]
  field_simp
  ring

theorem lor_lor (x : E) : lor e f (lor e f x) = x := by
  have hN : (1 + ⟪e, f⟫) ≠ 0 := by have := hf.2; positivity
  rw [lor_apply, lor_apply e f x]
  simp only [mink_sub_left, mink_neg_left, mink_smul_left, mink_n_n he hf]
  have : (1 + ⟪e, f⟫)⁻¹ * (-mink e x (e + f) - (1 + ⟪e, f⟫)⁻¹ * mink e x (e + f) *
      (-2 * (1 + ⟪e, f⟫))) = (1 + ⟪e, f⟫)⁻¹ * mink e x (e + f) := by
    field_simp; ring
  rw [this]
  abel

theorem lor_e : lor e f e = f := by
  have hN : (1 + ⟪e, f⟫) ≠ 0 := by have := hf.2; positivity
  have : (1 + ⟪e, f⟫)⁻¹ * mink e e (e + f) = -1 := by
    rw [mink_e_left he, inner_add_right, real_inner_self_eq_norm_sq, he]
    field_simp
  rw [lor_apply, this]
  simp

theorem lor_f : lor e f f = e := by
  have h := lor_lor he hf e
  rwa [lor_e he hf] at h

theorem lor_mink_left (x y : E) : mink e (lor e f x) y = mink e x (lor e f y) := by
  rw [← lor_mink he hf x, lor_lor he hf]

theorem lor_time (x : E) : ⟪e, lor e f x⟫ = -mink e f x := by
  have := mink_e_left he (lor e f x)
  rw [← lor_mink_left he hf, lor_e he hf] at this
  linarith

theorem lor_norm_sq (x : E) : ‖lor e f x‖ ^ 2 = mink e x x + 2 * mink e f x ^ 2 := by
  rw [norm_sq_eq_mink e, lor_mink he hf, lor_time he hf]; ring

omit he in
theorem unit_norm_sq : ‖f‖ ^ 2 = 2 * ⟪e, f⟫ ^ 2 - 1 := by
  rw [norm_sq_eq_mink e, hf.1]; ring

/-- A boost with factor `γ` stretches vectors by at most `2γ`. -/
theorem lor_norm_le (x : E) : ‖lor e f x‖ ≤ 2 * ⟪e, f⟫ * ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by have := hf.2; positivity) |>.2
  rw [lor_norm_sq he hf]
  have h1 := abs_mink_le he f x
  have h2 : mink e f x ^ 2 ≤ (‖f‖ * ‖x‖) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  rw [mul_pow, unit_norm_sq hf] at h2
  have h3 : mink e x x ≤ ‖x‖ ^ 2 := by rw [norm_sq_eq_mink e x]; nlinarith [sq_nonneg ⟪e, x⟫]
  nlinarith [sq_nonneg ‖x‖]

theorem lor_fut {u : E} (hu : Fut e u) : Fut e (lor e f u) := by
  refine fut_of_mink_nonpos he hf.futS (by rw [lor_mink he hf]; exact hu.1) ?_
  rw [lor_mink_left he hf, lor_f he hf]
  rw [mink_comm, mink_e_left he]
  linarith [hu.2]

theorem lor_fut_iff {u : E} : Fut e (lor e f u) ↔ Fut e u :=
  ⟨fun h => by simpa [lor_lor he hf] using lor_fut he hf h, lor_fut he hf⟩

end lor

/-! ## Area of a parallelogram, that is the norm of a simple bivector -/

/-- squared norm of `x ∧ y` -/
noncomputable def area2 (x y : E) : ℝ := ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2

/-- norm of `x ∧ y` -/
noncomputable def area (x y : E) : ℝ := √(area2 x y)

theorem area2_nonneg (x y : E) : 0 ≤ area2 x y := by
  have h := abs_real_inner_le_norm x y
  have : ⟪x, y⟫ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  unfold area2; nlinarith

theorem area_self (x : E) : area x x = 0 := by
  unfold area area2
  rw [real_inner_self_eq_norm_sq, Real.sqrt_eq_zero'];  nlinarith

theorem area_le (x y : E) : area x y ≤ ‖x‖ * ‖y‖ := by
  unfold area area2
  apply Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg ⟪x, y⟫]⟩

/-- `|⟪φ,x⟫ y - ⟪φ,y⟫ x| ≤ |φ| |x ∧ y|` -/
theorem contraction_le (φ x y : E) :
    ‖⟪φ, x⟫ • y - ⟪φ, y⟫ • x‖ ^ 2 ≤ ‖φ‖ ^ 2 * area2 x y := by
  set w := ⟪φ, x⟫ • y - ⟪φ, y⟫ • x with hw
  set v := ⟪w, y⟫ • x - ⟪w, x⟫ • y with hv
  have h1 : ‖w‖ ^ 2 = ⟪φ, v⟫ := by
    rw [hv, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      ← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hw]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hw, real_inner_comm w y,
      real_inner_comm w x]
    ring
  have h2 : ‖v‖ ^ 2 = area2 x y * ‖w‖ ^ 2 := by
    rw [hv, hw, area2]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm x y]
    ring
  have h3 : (‖w‖ ^ 2) ^ 2 ≤ ‖φ‖ ^ 2 * area2 x y * ‖w‖ ^ 2 := by
    have h4 := abs_real_inner_le_norm φ v
    have h5 : ⟪φ, v⟫ ^ 2 ≤ (‖φ‖ * ‖v‖) ^ 2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    rw [h1]
    rw [mul_pow, h2, h1] at h5
    linarith
  rcases (sq_nonneg ‖w‖).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (sq_nonneg _) (area2_nonneg _ _)
  · nlinarith

theorem area2_eq (e x y : E) : area2 x y = mink e x x * mink e y y - mink e x y ^ 2 +
    2 * mink e (⟪e, x⟫ • y - ⟪e, y⟫ • x) (⟪e, x⟫ • y - ⟪e, y⟫ • x) := by
  simp only [area2, norm_sq_eq_mink e, mink_sub_left, mink_sub_right, mink_smul_left,
    mink_smul_right, mink_comm e y x]
  have : ⟪x, y⟫ = mink e x y + 2 * ⟪e, x⟫ * ⟪e, y⟫ := by unfold mink; ring
  rw [this]; ring

/-- **Step 1.** On (simple) bivectors a boost with factor `γ` has norm at most `2γ`, not `(2γ)²`. -/
theorem lor_area_le {e f : E} (he : ‖e‖ = 1) (hf : UnitFut e f) (x y : E) :
    area (lor e f x) (lor e f y) ≤ 2 * ⟪e, f⟫ * area x y := by
  have hγ := hf.2
  set γ := ⟪e, f⟫ with hγd
  unfold area
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (area2_nonneg _ _)]
  -- the electric part, the magnetic part
  set z := mink e f x • y - mink e f y • x with hz
  have h1 : area2 (lor e f x) (lor e f y) = mink e x x * mink e y y - mink e x y ^ 2 +
      2 * mink e z z := by
    rw [area2_eq e, lor_mink he hf, lor_mink he hf, lor_mink he hf, lor_time he hf,
      lor_time he hf]
    have : (-mink e f x) • lor e f y - (-mink e f y) • lor e f x = lor e f (-z) := by
      rw [hz, map_neg, map_sub, map_smul, map_smul]; module
    rw [this, lor_mink he hf, mink_neg_left, mink_neg_right, neg_neg]
  set X := sp e x with hX
  set Y := sp e y with hY
  set a := ⟪e, x⟫ with ha
  set b := ⟪e, y⟫ with hb
  set φ := sp e f with hφ
  set El := a • Y - b • X with hEl
  set Bv := ⟪φ, X⟫ • Y - ⟪φ, Y⟫ • X with hBv
  have hB : ‖Bv‖ ^ 2 ≤ (γ ^ 2 - 1) * area2 X Y := by
    have := contraction_le φ X Y
    rwa [hφ, norm_sp_sq he, unit_norm_sq hf, ← hφ, ← hγd,
      show 2 * γ ^ 2 - 1 - γ ^ 2 = γ ^ 2 - 1 by ring] at this
  have hsz : sp e z = Bv - γ • El := by
    rw [hz, sp_sub, sp_smul, sp_smul, mink_eq_sp he f x, mink_eq_sp he f y, hBv, hEl]
    module
  have hz2 : mink e z z ≤ 2 * ‖Bv‖ ^ 2 + 2 * γ ^ 2 * ‖El‖ ^ 2 := by
    rw [mink_eq_sp he, real_inner_self_eq_norm_sq, hsz]
    have h2 : ‖Bv - γ • El‖ ≤ ‖Bv‖ + γ * ‖El‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    have h3 : ‖Bv - γ • El‖ ^ 2 ≤ (‖Bv‖ + γ * ‖El‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖Bv‖ - γ * ‖El‖), mul_self_nonneg ⟪e, z⟫]
  have hQ : mink e x x * mink e y y - mink e x y ^ 2 = area2 X Y - ‖El‖ ^ 2 := by
    simp only [mink_eq_sp he, ← hX, ← hY, ← ha, ← hb, hEl, area2]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm X Y]
    ring
  have hA : area2 x y = area2 X Y + ‖El‖ ^ 2 := by
    simp only [hEl, area2, hX, hY]
    rw [← real_inner_self_eq_norm_sq (a • sp e y - b • sp e x)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    simp only [inner_sp he, norm_sp_sq he, real_inner_self_eq_norm_sq, real_inner_comm x y, ← ha,
      ← hb]
    ring
  rw [h1, hQ, hA]
  nlinarith [area2_nonneg X Y, sq_nonneg ‖El‖]

end CausalVolume
