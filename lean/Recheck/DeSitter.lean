import Recheck.Stumpff
import CausalRegion.Flat
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A curved example: de Sitter space satisfies every hypothesis

`dS b e` is `E` with the metric `-dt² + e^{2t} |dx|²` (flat slicing of de Sitter space of curvature `1`), in any
dimension. This file builds normal coordinates at every point (`dsChart`), with curvature exactly `1`,
and shows that causal diamonds of any height are a `CompactRegion`.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume CausalRegion

namespace Recheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Linear algebra -/

/-- projection to space, as a continuous linear map -/
noncomputable def spL (e : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e

theorem spL_apply (e u : E) : spL e u = sp e u := rfl

/-- `u ↦ ⟪e,u⟫ e + a (spatial part)` -/
noncomputable def stretch (e : E) (a : ℝ) : E →L[ℝ] E := (innerSL ℝ e).smulRight e + a • spL e

theorem stretch_apply (e : E) (a : ℝ) (u : E) : stretch e a u = ⟪e, u⟫ • e + a • sp e u := rfl

theorem inner_sp_e {e : E} (he : ‖e‖ = 1) (u : E) : ⟪sp e u, e⟫ = 0 := by
  rw [real_inner_comm]; exact inner_e_sp he u

/-- Minkowski product of vectors given by their time and space parts -/
theorem mink_parts {e : E} (he : ‖e‖ = 1) (a b : ℝ) {x y : E} (hx : ⟪e, x⟫ = 0) (hy : ⟪e, y⟫ = 0) :
    mink e (a • e + x) (b • e + y) = -(a * b) + ⟪x, y⟫ := by
  have hx' : ⟪x, e⟫ = 0 := by rw [real_inner_comm]; exact hx
  simp only [mink, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, hx, hy, hx']
  ring

/-- the metric `-dt² + e^{2t} |dx|²` at the point `x` -/
noncomputable def gdS (e x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (minkL e).bilinearComp (stretch e (Real.exp ⟪e, x⟫)) (stretch e (Real.exp ⟪e, x⟫))

theorem gdS_eq (e x u v : E) : gdS e x u v =
    mink e (stretch e (Real.exp ⟪e, x⟫) u) (stretch e (Real.exp ⟪e, x⟫) v) := minkL_apply e _ _

/-- the metric in the usual form -/
theorem gdS_apply {e : E} (he : ‖e‖ = 1) (x u v : E) :
    gdS e x u v = -(⟪e, u⟫ * ⟪e, v⟫) + Real.exp (2 * ⟪e, x⟫) * ⟪sp e u, sp e v⟫ := by
  rw [gdS_eq, stretch_apply, stretch_apply, mink_parts he]
  · rw [real_inner_smul_left, real_inner_smul_right, two_mul, Real.exp_add]; ring
  · rw [real_inner_smul_right, inner_e_sp he, mul_zero]
  · rw [real_inner_smul_right, inner_e_sp he, mul_zero]

section spacetime
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- de Sitter space in the flat slicing. The volume is `√|det g| dx`. -/
noncomputable def dS (b : OrthonormalBasis ι ℝ E) (e : E) : Spacetime E E where
  g := gdS e
  t x := ⟪e, x⟫
  dt _ := innerL E e
  t_deriv _ := hasMFDerivAt_iff_hasFDerivAt.2 (innerL E e).hasFDerivAt
  vol := volume.withDensity fun x => ENNReal.ofReal (sqrtDet b (gdS e x))

end spacetime

/-! ## The exponential map -/

/-- the quadratic form -/
noncomputable def qf (e z : E) : ℝ := mink e z z

/-- `e^{t}` at the point `exp z` (for the base point at `t = 0`) -/
noncomputable def Fz (e z : E) : ℝ := st 0 (qf e z) + st 1 (qf e z) * ⟪e, z⟫

/-- the exponential map at `p`, in the frame `e, e^{-t(p)} e_i` -/
noncomputable def ex (e p z : E) : E :=
  p + (Real.log (Fz e z) • e + (Real.exp (-⟪e, p⟫) * (st 1 (qf e z) / Fz e z)) • sp e z)

/-- the differential of a function of `qf` -/
noncomputable def dqf (e z : E) (a : ℝ) : E →L[ℝ] ℝ := (2 * a) • minkL e z

theorem dqf_apply (e z : E) (a : ℝ) (u : E) : dqf e z a u = 2 * a * mink e z u := by
  simp [dqf, minkL_apply]

theorem qf_hasFDerivAt (e z : E) : HasFDerivAt (qf e) ((2:ℝ) • minkL e z) z := by
  have h : qf e = fun z => minkL e z z := funext fun z => (minkL_apply e z z).symm
  rw [h]
  refine ((minkL e).hasFDerivAt.clm_apply (hasFDerivAt_id z)).congr_fderiv ?_
  ext u
  simp [minkL_apply, mink_comm e u z, two_mul]

theorem comp_qf {f : ℝ → ℝ} {f' : ℝ} (e z : E) (h : HasDerivAt f f' (qf e z)) :
    HasFDerivAt (fun z => f (qf e z)) (dqf e z f') z := by
  refine (h.comp_hasFDerivAt z (qf_hasFDerivAt e z)).congr_fderiv ?_
  rw [dqf, smul_smul, mul_comm]

/-- derivative of `c_n` -/
noncomputable def st' (n : ℕ) (x : ℝ) : ℝ := (n * st (n + 2) x - st (n + 1) x) / 2

theorem st_qf (n : ℕ) (e z : E) : HasFDerivAt (fun z => st n (qf e z)) (dqf e z (st' n (qf e z))) z :=
  comp_qf e z (st_hasDerivAt n _)

noncomputable def dF (e z : E) : E →L[ℝ] ℝ :=
  dqf e z (st' 0 (qf e z)) + (st 1 (qf e z) • innerSL ℝ e + ⟪e, z⟫ • dqf e z (st' 1 (qf e z)))

theorem Fz_hasFDerivAt (e z : E) : HasFDerivAt (Fz e) (dF e z) z :=
  (st_qf 0 e z).add ((st_qf 1 e z).mul (innerSL ℝ e).hasFDerivAt)

theorem dF_apply (e z u : E) : dF e z u =
    -(st 1 (qf e z) * mink e z u) + st 1 (qf e z) * ⟪e, u⟫ +
      ⟪e, z⟫ * (st 3 (qf e z) - st 2 (qf e z)) * mink e z u := by
  simp [dF, dqf_apply, st']
  ring

/-- the differential of `ex` -/
noncomputable def dex (e p z : E) : E →L[ℝ] E :=
  ((Fz e z)⁻¹ • dF e z).smulRight e +
    Real.exp (-⟪e, p⟫) • ((st 1 (qf e z) / Fz e z) • spL e +
      ((Fz e z)⁻¹ • dqf e z (st' 1 (qf e z)) - (st 1 (qf e z) / Fz e z ^ 2) • dF e z).smulRight (sp e z))

theorem ex_hasFDerivAt (e p : E) {z : E} (hF : 0 < Fz e z) : HasFDerivAt (ex e p) (dex e p z) z := by
  have h1 := (Fz_hasFDerivAt e z).log hF.ne'
  have h2 : HasFDerivAt (fun z => st 1 (qf e z) / Fz e z)
      ((Fz e z)⁻¹ • dqf e z (st' 1 (qf e z)) - (st 1 (qf e z) / Fz e z ^ 2) • dF e z) z := by
    have h := (st_qf 1 e z).mul ((hasDerivAt_inv hF.ne').comp_hasFDerivAt z (Fz_hasFDerivAt e z))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv]
    · ext u
      simp
      field_simp
      ring
  have h3 := (h1.smul_const e).add
    ((h2.smul (spL e).hasFDerivAt).const_smul (Real.exp (-⟪e, p⟫)))
  refine ((h3.const_add p).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp only [ex, Pi.add_apply, Pi.smul_apply, Pi.smul_apply', spL_apply, smul_smul]
  · rfl

/-- `dex` followed by the frame at `ex z`: independent of `p` -/
theorem stretch_dex {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hF : 0 < Fz e z) (u : E) :
    stretch e (Real.exp ⟪e, ex e p z⟫) (dex e p z u) =
      (dF e z u / Fz e z) • e + (st 1 (qf e z) • sp e u +
        ((st 3 (qf e z) - st 2 (qf e z)) * mink e z u - st 1 (qf e z) * (dF e z u / Fz e z)) • sp e z) := by
  have h1 : ⟪e, ex e p z⟫ = ⟪e, p⟫ + Real.log (Fz e z) := by
    simp only [ex, inner_add_right, real_inner_smul_right, inner_e_sp he, real_inner_self_eq_norm_sq, he]
    ring
  have h2 : dex e p z u = (dF e z u / Fz e z) • e + Real.exp (-⟪e, p⟫) • ((st 1 (qf e z) / Fz e z) • sp e u +
      ((st 3 (qf e z) - st 2 (qf e z)) * mink e z u / Fz e z - st 1 (qf e z) / Fz e z ^ 2 * dF e z u) • sp e z) := by
    simp [dex, spL_apply, dqf_apply, st']
    congr 2 <;> ring_nf
  have h3 : ⟪e, dex e p z u⟫ = dF e z u / Fz e z := by
    rw [h2]
    simp only [inner_add_right, real_inner_smul_right, inner_e_sp he, real_inner_self_eq_norm_sq, he]
    ring
  have h4 : sp e (dex e p z u) = Real.exp (-⟪e, p⟫) • ((st 1 (qf e z) / Fz e z) • sp e u +
      ((st 3 (qf e z) - st 2 (qf e z)) * mink e z u / Fz e z - st 1 (qf e z) / Fz e z ^ 2 * dF e z u) • sp e z) := by
    rw [sp, h3, h2, add_sub_cancel_left]
  rw [stretch_apply, h3, h4, h1, Real.exp_add, Real.exp_log hF, smul_smul]
  congr 1
  have h5 : Real.exp ⟪e, p⟫ * Fz e z * Real.exp (-⟪e, p⟫) = Fz e z := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h5, smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp

/-! ## The coframe -/

/-- `B z w u = mink z u • w` -/
noncomputable def Bm (e : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).comp (minkL e)

theorem Bm_apply (e z w u : E) : Bm e z w u = mink e z u • w := by
  simp [Bm, minkL_apply]

/-- the parallel coframe: `u ↦ c₁ u + c₃ (z·u) z` -/
noncomputable def Dz (e z : E) : E →L[ℝ] E :=
  st 1 (qf e z) • ContinuousLinearMap.id ℝ E + st 3 (qf e z) • Bm e z z

theorem Dz_apply (e z u : E) : Dz e z u = st 1 (qf e z) • u + (st 3 (qf e z) * mink e z u) • z := by
  simp [Dz, Bm_apply, smul_smul]

noncomputable def Dz' (e z : E) : E →L[ℝ] E →L[ℝ] E :=
  (dqf e z (st' 1 (qf e z))).smulRight (ContinuousLinearMap.id ℝ E) +
    (st 3 (qf e z) • (Bm e z + (Bm e).flip z) + (dqf e z (st' 3 (qf e z))).smulRight (Bm e z z))

theorem Dz_hasFDerivAt (e z : E) : HasFDerivAt (Dz e) (Dz' e z) z := by
  have h1 := (st_qf 1 e z).smul_const (ContinuousLinearMap.id ℝ E)
  have h2 := (st_qf 3 e z).smul ((Bm e).hasFDerivAt.clm_apply (hasFDerivAt_id z))
  refine (h1.add h2).congr_fderiv ?_
  ext x u
  simp [Dz']

theorem Dz'_apply (e z x u : E) : Dz' e z x u =
    ((st 3 (qf e z) - st 2 (qf e z)) * mink e z x) • u +
    (st 3 (qf e z) • (mink e z u • x + mink e x u • z) +
      ((3 * st 5 (qf e z) - st 4 (qf e z)) * mink e z x * mink e z u) • z) := by
  simp [Dz', dqf_apply, Bm_apply, st', smul_smul]
  congr 2 <;> ring_nf

/-- recursion relations, written out -/
theorem st_rels (x : ℝ) : st 0 x = 1 - x * st 2 x ∧ st 1 x = 1 - x * st 3 x ∧
    st 2 x = 1 / 2 - x * st 4 x ∧ st 3 x = 1 / 6 - x * st 5 x := by
  have r0 := st_rec 0 x
  have r1 := st_rec 1 x
  have r2 := st_rec 2 x
  have r3 := st_rec 3 x
  norm_num [Nat.factorial] at r0 r1 r2 r3
  exact ⟨r0, r1, r2, r3⟩

theorem mink_D (e z u v : E) : mink e (Dz e z u) (Dz e z v) =
    st 1 (qf e z) ^ 2 * mink e u v + st 3 (qf e z) * (1 + st 1 (qf e z)) * mink e z u * mink e z v := by
  obtain ⟨-, r1, -, -⟩ := st_rels (qf e z)
  rw [Dz_apply, Dz_apply]
  simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_comm e u z]
  rw [show mink e z z = qf e z from rfl]
  linear_combination (st 3 (qf e z) * mink e z u * mink e z v) * r1

/-- **The pulled back metric is `mink (D u) (D v)`.** -/
theorem pull_dS {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hF : 0 < Fz e z) (u v : E) :
    gdS e (ex e p z) (dex e p z u) (dex e p z v) = mink e (Dz e z u) (Dz e z v) := by
  rw [gdS_eq, stretch_dex he p hF, stretch_dex he p hF, mink_D]
  have hs : ∀ (a : ℝ) (b : ℝ) (x y : E), ⟪e, a • sp e x + b • sp e y⟫ = 0 := fun a b x y => by
    simp only [inner_add_right, real_inner_smul_right, inner_e_sp he]; ring
  rw [mink_parts he _ _ (hs _ _ _ _) (hs _ _ _ _)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have hsp : ∀ x y : E, ⟪sp e x, sp e y⟫ = mink e x y + ⟪e, x⟫ * ⟪e, y⟫ := fun x y => by
    rw [mink_eq_sp he]; ring
  simp only [hsp, mink_comm e u z]
  rw [show mink e z z = qf e z from rfl]
  obtain ⟨r0, r1, -, -⟩ := st_rels (qf e z)
  have hp := st_pyth (qf e z)
  have hP := st_P1 (qf e z)
  have hu := dF_apply e z u
  have hv := dF_apply e z v
  have hFz : Fz e z = st 0 (qf e z) + st 1 (qf e z) * ⟪e, z⟫ := rfl
  obtain ⟨a, ha⟩ : ∃ a, a = dF e z u / Fz e z := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = dF e z v / Fz e z := ⟨_, rfl⟩
  have ha' : a * Fz e z = dF e z u := by rw [ha]; field_simp
  have hb' : b * Fz e z = dF e z v := by rw [hb]; field_simp
  rw [← ha, ← hb]
  rw [hu, hFz] at ha'
  rw [hv, hFz] at hb'
  generalize st 0 (qf e z) = c0 at *
  generalize st 1 (qf e z) = c1 at *
  generalize st 2 (qf e z) = c2 at *
  generalize st 3 (qf e z) = c3 at *
  generalize qf e z = q at *
  generalize mink e z u = mu at *
  generalize mink e z v = mv at *
  generalize mink e u v = uv at *
  generalize ⟪e, z⟫ = z0 at *
  generalize ⟪e, u⟫ = u0 at *
  generalize ⟪e, v⟫ = v0 at *
  -- `X⁻ = c0 - c1 z0` and its derivative
  have i1 : (c0 + c1 * z0) * (c0 - c1 * z0) = 1 - c1 ^ 2 * (q + z0 * z0) := by linear_combination hp
  have i2 : ∀ m w : ℝ, -2 * (c1 ^ 2 * (m + z0 * w) + c1 * (c3 - c2) * m * (q + z0 * z0)) =
      (c0 + c1 * z0) * (-(c1 * m) - z0 * (c3 - c2) * m - c1 * w) +
      (c0 - c1 * z0) * (-(c1 * m) + c1 * w + z0 * (c3 - c2) * m) := fun m w => by
    linear_combination (2 * c1 * m) * r0 - (2 * c1 * m) * r1
  have j1 := i2 mu u0
  have j2 := i2 mv v0
  linear_combination a * b * i1 + b / 2 * j1 + a / 2 * j2 +
    (1 / 2 * (-(c1 * mv) - z0 * (c3 - c2) * mv - c1 * v0) - 1 / 2 * (c0 - c1 * z0) * b) * ha' +
    (1 / 2 * (-(c1 * mu) - z0 * (c3 - c2) * mu - c1 * u0) - 1 / 2 * (c0 - c1 * z0) * a) * hb' +
    mu * mv * (hP + (c3 - 2 * c2) * r1 + c2 * r0)

end Recheck

/-!
## De Sitter space: Christoffel symbols and curvature in normal coordinates

`dS_normal` and `dS_curv` are the fields `normal` and `curv` of `NormalChart`, with curvature bound `1`.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume CausalRegion

namespace Recheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the three coefficients of the Christoffel symbols, as functions of `q = z·z` -/
noncomputable def al (x : ℝ) : ℝ := (st 3 x - st 2 x) / st 1 x
noncomputable def be (x : ℝ) : ℝ := st 3 x + st 1 x * st 2 x
noncomputable def ga (x : ℝ) : ℝ :=
  (3 * st 5 x - st 4 x + st 3 x ^ 2 + st 2 x * st 3 x * (1 + st 1 x)) / st 1 x

/-- Christoffel symbols: `α((z·x)u + (z·u)x) + β(x·u)z + γ(z·x)(z·u)z` -/
noncomputable def Gam (e z : E) : E →L[ℝ] E →L[ℝ] E :=
  al (qf e z) • ((Bm e z).flip + Bm e z) + be (qf e z) • (Bm e).flip z +
    ga (qf e z) • (minkL e z).smulRight ((minkL e z).smulRight z)

theorem Gam_apply (e z x u : E) : Gam e z x u =
    al (qf e z) • (mink e z x • u + mink e z u • x) + (be (qf e z) * mink e x u) • z +
      (ga (qf e z) * mink e z x * mink e z u) • z := by
  simp [Gam, Bm_apply, minkL_apply, smul_smul, mul_assoc]

theorem st_contDiffAt (n : ℕ) (x : ℝ) : ContDiffAt ℝ 2 (st n) x := (st_contDiff 2 n).contDiffAt

theorem al_contDiffAt {x : ℝ} (h : st 1 x ≠ 0) : ContDiffAt ℝ 2 al x :=
  ((st_contDiffAt 3 x).sub (st_contDiffAt 2 x)).div (st_contDiffAt 1 x) h

theorem be_contDiffAt (x : ℝ) : ContDiffAt ℝ 2 be x :=
  (st_contDiffAt 3 x).add ((st_contDiffAt 1 x).mul (st_contDiffAt 2 x))

theorem ga_contDiffAt {x : ℝ} (h : st 1 x ≠ 0) : ContDiffAt ℝ 2 ga x :=
  ((((contDiffAt_const.mul (st_contDiffAt 5 x)).sub (st_contDiffAt 4 x)).add
    ((st_contDiffAt 3 x).pow 2)).add (((st_contDiffAt 2 x).mul (st_contDiffAt 3 x)).mul
      (contDiffAt_const.add (st_contDiffAt 1 x)))).div (st_contDiffAt 1 x) h

theorem al_deriv {x : ℝ} (h : st 1 x ≠ 0) : HasDerivAt al
    ((((3 * st 5 x - st 4 x) / 2 - (2 * st 4 x - st 3 x) / 2) * st 1 x -
      (st 3 x - st 2 x) * ((st 3 x - st 2 x) / 2)) / st 1 x ^ 2) x := by
  have h1 := st_hasDerivAt 1 x
  have h2 := st_hasDerivAt 2 x
  have h3 := st_hasDerivAt 3 x
  norm_num at h1 h2 h3
  exact (h3.sub h2).div h1 h

theorem be_deriv (x : ℝ) : HasDerivAt be ((3 * st 5 x - st 4 x) / 2 +
    ((st 3 x - st 2 x) / 2 * st 2 x + st 1 x * ((2 * st 4 x - st 3 x) / 2))) x := by
  have h1 := st_hasDerivAt 1 x
  have h2 := st_hasDerivAt 2 x
  have h3 := st_hasDerivAt 3 x
  norm_num at h1 h2 h3
  exact h3.add (h1.mul h2)

theorem mink_hasFDerivAt (e y z : E) : HasFDerivAt (fun z => mink e z y) (minkL e y) z := by
  have h : (fun z => mink e z y) = fun z => minkL e y z :=
    funext fun z => by rw [minkL_apply, mink_comm]
  rw [h]; exact (minkL e y).hasFDerivAt

theorem mink_contDiff (e y : E) : ContDiff ℝ 2 (fun z => mink e z y) := by
  have h : (fun z => mink e z y) = fun z => minkL e y z :=
    funext fun z => by rw [minkL_apply, mink_comm]
  rw [h]; exact (minkL e y).contDiff

theorem qf_contDiff (e : E) : ContDiff ℝ 2 (qf e) := by
  have h : qf e = fun z => minkL e z z := funext fun z => (minkL_apply e z z).symm
  rw [h]
  exact (minkL e).contDiff.clm_apply contDiff_id

/-- the derivatives of `al` and `be`, written out -/
noncomputable def al' (x : ℝ) : ℝ := (((3 * st 5 x - st 4 x) / 2 - (2 * st 4 x - st 3 x) / 2) * st 1 x -
  (st 3 x - st 2 x) * ((st 3 x - st 2 x) / 2)) / st 1 x ^ 2
noncomputable def be' (x : ℝ) : ℝ := (3 * st 5 x - st 4 x) / 2 +
    ((st 3 x - st 2 x) / 2 * st 2 x + st 1 x * ((2 * st 4 x - st 3 x) / 2))

/-- derivative of the Christoffel symbols with fixed arguments `y, v` in the direction `x` -/
theorem Gam_deriv_apply (e : E) {z : E} (h : st 1 (qf e z) ≠ 0) {G' : E →L[ℝ] E →L[ℝ] E →L[ℝ] E}
    (hG : HasFDerivAt (Gam e) G' z) (x y v : E) : G' x y v =
        (2 * al' (qf e z) * mink e z x) • (mink e z y • v + mink e z v • y) +
        al (qf e z) • (mink e y x • v + mink e v x • y) +
        (2 * be' (qf e z) * mink e z x * mink e y v) • z + (be (qf e z) * mink e y v) • x +
        (2 * deriv ga (qf e z) * mink e z x * mink e z y * mink e z v) • z +
        (ga (qf e z) * (mink e y x * mink e z v + mink e z y * mink e v x)) • z +
        (ga (qf e z) * mink e z y * mink e z v) • x := by
  have ha : HasDerivAt al (al' (qf e z)) (qf e z) := al_deriv h
  have hb : HasDerivAt be (be' (qf e z)) (qf e z) := be_deriv _
  have hg := ((ga_contDiffAt h).differentiableAt (by norm_num)).hasDerivAt
  have a1 := comp_qf e z ha
  have b1 := comp_qf e z hb
  have g1 := comp_qf e z hg
  have my := mink_hasFDerivAt e y z
  have mv := mink_hasFDerivAt e v z
  have t1 := a1.smul ((my.smul_const v).add (mv.smul_const y))
  have t2 := (b1.mul_const (mink e y v)).smul (hasFDerivAt_id z)
  have t3 := ((g1.mul my).mul mv).smul (hasFDerivAt_id z)
  have t4 := ((t1.add t2).add t3).congr_of_eventuallyEq (f₁ := fun w => Gam e w y v)
    (Eventually.of_forall fun w => by
      change Gam e w y v = _
      rw [Gam_apply]; rfl)
  have t5 := (((ContinuousLinearMap.apply ℝ E v).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) y)).hasFDerivAt).comp z hG
  have t6 := congrArg (fun L : E →L[ℝ] E => L x) (t5.unique t4)
  have t7 : G' x y v = _ := t6
  rw [t7]
  simp [dqf_apply, minkL_apply]
  module

/-- **De Sitter space has constant curvature `1`.** -/
theorem riem_dS (e : E) {z : E} (h : st 1 (qf e z) ≠ 0) {G' : E →L[ℝ] E →L[ℝ] E →L[ℝ] E}
    (hG : HasFDerivAt (Gam e) G' z) (x y v : E) :
    riem (Gam e z) G' x y v = mink e (Dz e z y) (Dz e z v) • x - mink e (Dz e z x) (Dz e z v) • y := by
  obtain ⟨-, r1, r2, r3⟩ := st_rels (qf e z)
  have hP := st_P2 (qf e z)
  have R1 : be (qf e z) - al (qf e z) + al (qf e z) * be (qf e z) * qf e z = st 1 (qf e z) ^ 2 :=
    dS_R1 r1 r2 r3 h hP
  have R2 : ga (qf e z) - 2 * al' (qf e z) + al (qf e z) ^ 2 + al (qf e z) * ga (qf e z) * qf e z =
      st 3 (qf e z) * (1 + st 1 (qf e z)) := dS_R2 r1 r2 r3 h hP
  have R3 : 2 * be' (qf e z) - ga (qf e z) + be (qf e z) ^ 2 + ga (qf e z) * be (qf e z) * qf e z = 0 :=
    dS_R3 r1 r2 r3 h hP
  have key : riem (Gam e z) G' x y v =
      ((be (qf e z) - al (qf e z) + al (qf e z) * be (qf e z) * qf e z) * mink e y v +
        (ga (qf e z) - 2 * al' (qf e z) + al (qf e z) ^ 2 + al (qf e z) * ga (qf e z) * qf e z) *
          (mink e z y * mink e z v)) • x -
      ((be (qf e z) - al (qf e z) + al (qf e z) * be (qf e z) * qf e z) * mink e x v +
        (ga (qf e z) - 2 * al' (qf e z) + al (qf e z) ^ 2 + al (qf e z) * ga (qf e z) * qf e z) *
          (mink e z x * mink e z v)) • y +
      ((2 * be' (qf e z) - ga (qf e z) + be (qf e z) ^ 2 + ga (qf e z) * be (qf e z) * qf e z) *
        (mink e z x * mink e y v - mink e z y * mink e x v)) • z := by
    unfold riem
    rw [Gam_deriv_apply e h hG, Gam_deriv_apply e h hG]
    simp only [Gam_apply, mink_add_right, mink_smul_right, mink_comm e v x, mink_comm e v y,
      mink_comm e y x, mink_comm e x z, mink_comm e y z]
    rw [show mink e z z = qf e z from rfl]
    module
  rw [key, R1, R2, R3, mink_D, mink_D]
  module

end Recheck

/-! ## De Sitter space: the fields `normal`, `curv` and `time` of `NormalChart` -/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume CausalRegion

namespace Recheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Bounds on the ball of radius `1/4` -/

theorem abs_qf {e : E} (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ < 1 / 4) : |qf e z| ≤ 1 / 16 := by
  refine (abs_mink_le he z z).trans ?_
  nlinarith [norm_nonneg z]

theorem abs_time_lt {e : E} (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ < 1 / 4) : |⟪e, z⟫| ≤ 1 / 4 := by
  refine (abs_real_inner_le_norm e z).trans ?_
  rw [he]; linarith

theorem st1_bd {e : E} (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ < 1 / 4) :
    59 / 60 ≤ st 1 (qf e z) ∧ st 1 (qf e z) ≤ 61 / 60 := by
  have := abs_le.1 (st_bounds (abs_qf he hz)).2.1
  constructor <;> linarith [this.1, this.2]

theorem st1_ne {e : E} (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ < 1 / 4) : st 1 (qf e z) ≠ 0 := by
  have := (st1_bd he hz).1
  intro h; rw [h] at this; norm_num at this

/-- `1/2 < e^t < 13/10` on the ball -/
theorem Fz_bd {e : E} (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ < 1 / 4) : 1 / 2 < Fz e z ∧ Fz e z < 13 / 10 := by
  have h0 := abs_le.1 (st_bounds (abs_qf he hz)).1
  obtain ⟨h1, h2⟩ := st1_bd he hz
  have h3 : |st 1 (qf e z) * ⟪e, z⟫| ≤ 61 / 60 * (1 / 4) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ st 1 (qf e z))]
    exact mul_le_mul h2 (abs_time_lt he hz) (abs_nonneg _) (by norm_num)
  have h4 := abs_le.1 h3
  unfold Fz
  constructor <;> linarith [h0.1, h0.2, h4.1, h4.2]

theorem Fz_pos {e : E} (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ < 1 / 4) : 0 < Fz e z := by
  linarith [(Fz_bd he hz).1]

omit [InnerProductSpace ℝ E] in
theorem ball_nhds {z : E} (hz : ‖z‖ < 1 / 4) : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 / 4 :=
  (isOpen_lt continuous_norm continuous_const).mem_nhds hz

/-- Gauss lemma for the coframe -/
theorem mink_z_D (e z u : E) : mink e z (Dz e z u) = mink e z u := by
  obtain ⟨-, r1, -, -⟩ := st_rels (qf e z)
  rw [Dz_apply, mink_add_right, mink_smul_right, mink_smul_right, show mink e z z = qf e z from rfl]
  linear_combination (mink e z u) * r1

/-- derivative of the coframe: covariant derivative plus an infinitesimal rotation -/
theorem Dz'_eq {e z : E} (h : st 1 (qf e z) ≠ 0) (x u : E) :
    Dz' e z x u = Dz e z (Gam e z x u) +
      st 2 (qf e z) • (mink e z (Dz e z u) • x - mink e x (Dz e z u) • z) := by
  obtain ⟨-, r1, r2, r3⟩ := st_rels (qf e z)
  have R5 := dS_R5 r1 r2 r3 h
  have h1 : st 1 (qf e z) * al (qf e z) = st 3 (qf e z) - st 2 (qf e z) := by
    unfold al; field_simp
  rw [mink_z_D, Dz_apply e z u, Dz_apply, Gam_apply, Dz'_apply]
  simp only [mink_add_right, mink_smul_right, mink_comm e x z]
  rw [show mink e z z = qf e z from rfl]
  change _ - ga (qf e z) - 2 * st 3 (qf e z) * al (qf e z) = _ at R5
  have key : ∀ (A B C D : ℝ), A = 0 → B = 0 → C = 0 → D = 0 →
      ((A * mink e z x) • u + (B * mink e z u) • x + (C * mink e x u + D * (mink e z x * mink e z u)) • z
        = 0) := by
    intro A B C D hA hB hC hD; simp [hA, hB, hC, hD]
  have k := key (st 3 (qf e z) - st 2 (qf e z) - st 1 (qf e z) * al (qf e z))
    (st 3 (qf e z) - st 2 (qf e z) - st 1 (qf e z) * al (qf e z))
    (st 3 (qf e z) - (st 1 (qf e z) + st 3 (qf e z) * qf e z) * be (qf e z) + st 1 (qf e z) * st 2 (qf e z))
    (3 * st 5 (qf e z) - st 4 (qf e z) - (st 1 (qf e z) + st 3 (qf e z) * qf e z) * ga (qf e z) -
      2 * st 3 (qf e z) * al (qf e z) + st 2 (qf e z) * st 3 (qf e z))
    (by rw [h1]; ring) (by rw [h1]; ring) (by
      unfold be
      linear_combination -(st 3 (qf e z) + st 1 (qf e z) * st 2 (qf e z)) * r1)
    (by linear_combination R5 - ga (qf e z) * r1)
  rw [← sub_eq_zero, ← k]
  module

theorem Dz_zero (e u : E) : Dz e 0 u = u := by
  have h : qf e 0 = 0 := by simp [qf, mink]
  rw [Dz_apply, h, st_zero]; simp

section
variable [FiniteDimensional ℝ E]

theorem contDiffAt_clm {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → F →L[ℝ] G} {x : H} {n : WithTop ℕ∞}
    (h : ∀ y, ContDiffAt ℝ n (fun x => f x y) x) : ContDiffAt ℝ n f x :=
  contDiffWithinAt_clm_apply.2 h

theorem Gam_contDiffAt (e : E) {z : E} (h : st 1 (qf e z) ≠ 0) : ContDiffAt ℝ 2 (Gam e) z := by
  refine contDiffAt_clm fun x => contDiffAt_clm fun u => ?_
  have hq := (qf_contDiff e).contDiffAt (x := z)
  have a := (al_contDiffAt h).comp z hq
  have b := (be_contDiffAt (qf e z)).comp z hq
  have g := (ga_contDiffAt h).comp z hq
  have mx := (mink_contDiff e x).contDiffAt (x := z)
  have mu := (mink_contDiff e u).contDiffAt (x := z)
  have t := ((a.smul ((mx.smul (contDiffAt_const (c := u))).add (mu.smul (contDiffAt_const (c := x))))).add
    ((b.mul (contDiffAt_const (c := mink e x u))).smul contDiffAt_id)).add
    (((g.mul mx).mul mu).smul contDiffAt_id)
  refine t.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  change Gam e w x u = _
  rw [Gam_apply]; rfl

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pull_eq_D (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) (p : E) {z : E}
    (hz : ‖z‖ < 1 / 4) (u v : E) :
    pull (dS b e) (ex e p) (dex e p) z u v = mink e (Dz e z u) (Dz e z v) :=
  pull_dS he p (Fz_pos he hz) u v

theorem dS_normal (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) (p : E) :
    NormalCoords e (1 / 4) (pull (dS b e) (ex e p) (dex e p)) (Gam e) (fderiv ℝ (Gam e)) (Dz e)
      (Dz' e) where
  g_zero u v := by rw [pull_eq_D b he p (by simp), Dz_zero, Dz_zero]
  Γ_symm z _ u v := by
    rw [Gam_apply, Gam_apply, mink_comm e v u, mul_right_comm (ga _)]
    module
  compat z hz := by
    -- the metric is differentiable because all its components are
    have hD : ∀ u, ContDiffAt ℝ 1 (fun z => Dz e z u) z := fun u => by
      have h1 := ((st_contDiffAt 1 (qf e z)).comp z (qf_contDiff e).contDiffAt).smul
        (contDiffAt_const (c := u))
      have h2 := (((st_contDiffAt 3 (qf e z)).comp z (qf_contDiff e).contDiffAt).mul
        (mink_contDiff e u).contDiffAt).smul contDiffAt_id
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).of_le (by norm_num)
      rw [Dz_apply]; rfl
    have hg : ContDiffAt ℝ 1 (pull (dS b e) (ex e p) (dex e p)) z := by
      refine contDiffAt_clm fun u => contDiffAt_clm fun v => ?_
      have h1 : ContDiffAt ℝ 1 (fun z => minkL e (Dz e z u) (Dz e z v)) z :=
        ((minkL e).contDiff.contDiffAt.comp z (hD u)).clm_apply (hD v)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [ball_nhds hz] with w hw
      rw [pull_eq_D b he p hw, minkL_apply]
    refine ⟨_, (hg.differentiableAt (by norm_num)).hasFDerivAt, fun x u v => ?_⟩
    have h1 := (((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).hasFDerivAt).comp z
        (hg.differentiableAt (by norm_num)).hasFDerivAt
    have hDu : ∀ u, HasFDerivAt (fun z => Dz e z u) ((ContinuousLinearMap.apply ℝ E u).comp (Dz' e z)) z :=
      fun u => ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt).comp z (Dz_hasFDerivAt e z)
    have h2 := (((minkL e).hasFDerivAt.comp z (hDu u)).clm_apply (hDu v)).congr_of_eventuallyEq
      (f₁ := (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u) ∘
        pull (dS b e) (ex e p) (dex e p)) (by
        filter_upwards [ball_nhds hz] with w hw
        change pull (dS b e) (ex e p) (dex e p) w u v = minkL e (Dz e w u) (Dz e w v)
        rw [pull_eq_D b he p hw, minkL_apply])
    have h3 := congrArg (fun L : E →L[ℝ] ℝ => L x) (h1.unique h2)
    have h4 : fderiv ℝ (pull (dS b e) (ex e p) (dex e p)) z x u v =
        mink e (Dz e z u) (Dz' e z x v) + mink e (Dz' e z x u) (Dz e z v) := by
      refine Eq.trans h3 ?_
      simp [minkL_apply]
    rw [h4, pull_eq_D b he p hz, pull_eq_D b he p hz, Dz'_eq (st1_ne he hz), Dz'_eq (st1_ne he hz)]
    simp only [mink_add_left, mink_add_right, mink_sub_left, mink_sub_right, mink_smul_left,
      mink_smul_right, mink_comm e (Dz e z u) x, mink_comm e (Dz e z u) z,
      mink_comm e (Dz e z u) (Dz e z (Gam e z x v))]
    ring
  Γ_deriv z hz := ((Gam_contDiffAt e (st1_ne he hz)).differentiableAt (by norm_num)).hasFDerivAt
  geodesic z hz s hs := by
    have h := st1_ne he (ray_mem hz hs)
    obtain ⟨-, r1, r2, r3⟩ := st_rels (qf e (s • z))
    have R4 : 2 * al (qf e (s • z)) + be (qf e (s • z)) + ga (qf e (s • z)) * qf e (s • z) = 0 :=
      dS_R4 r1 r2 r3 h
    have hq : qf e (s • z) = s ^ 2 * mink e z z := by
      rw [qf, mink_smul_left, mink_smul_right]; ring
    have h0 : Gam e (s • z) z z = (s * mink e z z * (2 * al (qf e (s • z)) + be (qf e (s • z)) +
        ga (qf e (s • z)) * (s ^ 2 * mink e z z))) • z := by
      rw [Gam_apply, mink_smul_left]
      module
    rw [h0, ← hq, R4, mul_zero, zero_smul]
  D_zero := Dz_zero e
  D_deriv z _ := Dz_hasFDerivAt e z
  D_parallel z hz s hs u := by
    rw [Dz'_eq (st1_ne he (ray_mem hz hs)), mink_smul_left, smul_smul, mul_comm s, sub_self, smul_zero,
      add_zero]

end

/-- the determinant bound for the curvature form of constant curvature, Euclidean version -/
theorem wedge_le' (a b c d : E) : |⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫| ≤ area a b * area c d := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [area]; positivity
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  set b' := b - (⟪a, b⟫ / ‖a‖ ^ 2) • a with hb'
  have h1 : ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ = ⟪b', ⟪a, c⟫ • d - ⟪a, d⟫ • c⟫ := by
    simp only [hb', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ‖a‖ * ‖b'‖ = area a b := by
    have h3 : ‖b'‖ ^ 2 = ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 / ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hb']
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm a b]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      field_simp
      ring
    have h4 : area2 a b = (‖a‖ * ‖b'‖) ^ 2 := by
      rw [mul_pow, h3, area2]; field_simp
    rw [area, h4, Real.sqrt_sq (by positivity)]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h4 : ‖⟪a, c⟫ • d - ⟪a, d⟫ • c‖ ≤ ‖a‖ * area c d := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, area, Real.sq_sqrt (area2_nonneg _ _)]
    exact contraction_le a c d
  calc _ ≤ ‖b'‖ * (‖a‖ * area c d) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = _ := by rw [← h2]; ring

theorem wedge_le {e : E} (he : ‖e‖ = 1) (a b c d : E) :
    |mink e a c * mink e b d - mink e a d * mink e b c| ≤ area a b * area c d := by
  have h : ∀ u x : E, mink e u x = ⟪u, x - (2 * ⟪e, x⟫) • e⟫ := fun u x => by
    simp only [mink, inner_sub_right, real_inner_smul_right, real_inner_comm e u]; ring
  have h2 : ∀ x y : E, ⟪x - (2 * ⟪e, x⟫) • e, y - (2 * ⟪e, y⟫) • e⟫ = ⟪x, y⟫ := fun x y => by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, real_inner_comm e x]
    ring
  rw [h, h, h, h]
  refine (wedge_le' _ _ _ _).trans (le_of_eq ?_)
  congr 1
  unfold area area2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h2, h2, h2,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem dS_curv [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1) :
    CurvBound e (1 / 4) 1 (Gam e) (fderiv ℝ (Gam e)) (Dz e) := by
  intro z hz x y u v
  have h := st1_ne he hz
  rw [riem_dS e h ((Gam_contDiffAt e h).differentiableAt (by norm_num)).hasFDerivAt, map_sub, map_smul,
    map_smul, mink_sub_left, mink_smul_left, mink_smul_left, one_mul, abs_sub_comm]
  refine le_trans (le_of_eq ?_) (wedge_le he (Dz e z x) (Dz e z y) (Dz e z u) v)
  congr 1
  ring

/-! ## The time function -/

theorem inner_e_dex {e : E} (he : ‖e‖ = 1) (p z u : E) : ⟪e, dex e p z u⟫ = dF e z u / Fz e z := by
  simp only [dex, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, spL_apply, inner_add_right,
    real_inner_smul_right, inner_e_sp he, real_inner_self_eq_norm_sq, he, smul_eq_mul]
  ring

/-- in the direction of future vectors, `t` grows at least at the rate `1/4` -/
theorem dS_time {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hz : ‖z‖ < 1 / 4) (u : E)
    (hu : Fut e (Dz e z u)) : 1 / 4 * ⟪e, Dz e z u⟫ ≤ ⟪e, dex e p z u⟫ := by
  obtain ⟨hF1, hF2⟩ := Fz_bd he hz
  obtain ⟨h1, h1'⟩ := st1_bd he hz
  have h2 := (st_bounds (abs_qf he hz)).2.2.1
  set w := Dz e z u with hw
  have h0 : 0 ≤ ⟪e, w⟫ := hu.2
  have e1 : dF e z u = ⟪e, w⟫ - mink e z w * (st 1 (qf e z) + st 2 (qf e z) * ⟪e, z⟫) := by
    rw [hw, mink_z_D, dF_apply, Dz_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have e2 : ‖w‖ ≤ 3 / 2 * ⟪e, w⟫ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := norm_sq_eq_mink e w
    nlinarith [hu.1]
  have e3 : |mink e z w| ≤ 1 / 4 * (3 / 2 * ⟪e, w⟫) :=
    (abs_mink_le he z w).trans (mul_le_mul hz.le e2 (norm_nonneg _) (by norm_num))
  have e4 : |st 1 (qf e z) + st 2 (qf e z) * ⟪e, z⟫| ≤ 5 / 4 := by
    have h3 : |st 2 (qf e z) * ⟪e, z⟫| ≤ 3 / 5 * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul h2 (abs_time_lt he hz) (abs_nonneg _) (by norm_num)
    have h4 := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith [h4.1, h4.2]
  have e5 : |mink e z w * (st 1 (qf e z) + st 2 (qf e z) * ⟪e, z⟫)| ≤
      1 / 4 * (3 / 2 * ⟪e, w⟫) * (5 / 4) := by
    rw [abs_mul]; exact mul_le_mul e3 e4 (abs_nonneg _) (by positivity)
  have e6 := (abs_le.1 e5).2
  rw [inner_e_dex he, le_div_iff₀ (by linarith), e1]
  nlinarith

end Recheck

/-!
## De Sitter space satisfies every hypothesis of the main theorem

`dsRegion`: the causal diamond of any height `T` in de Sitter space of any dimension `d ≥ 2` is a
`CompactRegion`, with curvature bound `k = 1`, chart radius `ρ = 1/4` and time rate `κ = 1/4`.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume CausalRegion

namespace Recheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Injectivity and regularity of the exponential map -/

theorem inner_e_ex {e : E} (he : ‖e‖ = 1) (p z : E) : ⟪e, ex e p z⟫ = ⟪e, p⟫ + Real.log (Fz e z) := by
  simp only [ex, inner_add_right, real_inner_smul_right, inner_e_sp he, real_inner_self_eq_norm_sq, he]
  ring

theorem sp_ex {e : E} (he : ‖e‖ = 1) (p z : E) : sp e (ex e p z) =
    sp e p + (Real.exp (-⟪e, p⟫) * (st 1 (qf e z) / Fz e z)) • sp e z := by
  have h : sp e (sp e z) = sp e z := by rw [sp, inner_e_sp he, zero_smul, sub_zero]
  rw [ex, sp_add, sp_add, sp_smul, sp_smul, sp_self he, smul_zero, zero_add, h]

theorem ex_injOn {e : E} (he : ‖e‖ = 1) (p : E) : InjOn (ex e p) (Metric.ball 0 (1 / 4)) := by
  intro z hz w hw h
  rw [mem_ball_zero_iff] at hz hw
  have hFz := Fz_pos he hz
  have hFw := Fz_pos he hw
  have h1 : Fz e z = Fz e w := by
    have := congrArg (fun x => ⟪e, x⟫) h
    simp only [inner_e_ex he] at this
    exact Real.log_injOn_pos hFz hFw (add_left_cancel this)
  have h2 : st 1 (qf e z) • sp e z = st 1 (qf e w) • sp e w := by
    have h3 := congrArg (sp e) h
    rw [sp_ex he, sp_ex he, h1] at h3
    have h4 := add_left_cancel h3
    have h5 := congrArg (fun x => (Real.exp (-⟪e, p⟫) * (1 / Fz e w))⁻¹ • x) h4
    have h6 : ∀ c, (Real.exp (-⟪e, p⟫) * (1 / Fz e w))⁻¹ * (Real.exp (-⟪e, p⟫) * (c / Fz e w)) = c := by
      intro c
      have := Real.exp_pos (-⟪e, p⟫)
      field_simp
    simpa only [smul_smul, h6] using h5
  -- `(c₀ + c₁ t)(c₀ - c₁ t) = 1 - |c₁ x|²`
  have h3 : ∀ y : E, Fz e y * (st 0 (qf e y) - st 1 (qf e y) * ⟪e, y⟫) =
      1 - ‖st 1 (qf e y) • sp e y‖ ^ 2 := fun y => by
    have hq : ‖sp e y‖ ^ 2 = qf e y + ⟪e, y⟫ ^ 2 := by
      rw [norm_sp_sq he, norm_sq_eq_mink e y, qf]; ring
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hq, Fz]
    linear_combination st_pyth (qf e y)
  have h4 : st 0 (qf e z) - st 1 (qf e z) * ⟪e, z⟫ = st 0 (qf e w) - st 1 (qf e w) * ⟪e, w⟫ := by
    have := (h3 z).trans ((by rw [h2]) : _ = 1 - ‖st 1 (qf e w) • sp e w‖ ^ 2)
    rw [← h3 w, h1] at this
    exact mul_left_cancel₀ hFw.ne' this
  have h5 : st 0 (qf e z) = st 0 (qf e w) := by
    unfold Fz at h1; linarith
  have h6 : qf e z = qf e w := st0_inj (abs_qf he hz) (abs_qf he hw) h5
  have h7 : ⟪e, z⟫ = ⟪e, w⟫ := by
    rw [h6] at h4
    exact mul_left_cancel₀ (st1_ne he hw) (by linarith)
  have h8 : sp e z = sp e w := by
    rw [h6] at h2
    exact smul_right_injective E (st1_ne he hw) h2
  have h9 : ∀ y : E, y = sp e y + ⟪e, y⟫ • e := fun y => by rw [sp, sub_add_cancel]
  rw [h9 z, h9 w, h7, h8]

theorem Fz_contDiff (e : E) : ContDiff ℝ 2 (Fz e) :=
  ((st_contDiff 2 0).comp (qf_contDiff e)).add
    (((st_contDiff 2 1).comp (qf_contDiff e)).mul (innerSL ℝ e).contDiff)

theorem ex_contDiffAt (e p : E) {z : E} (hF : 0 < Fz e z) : ContDiffAt ℝ 2 (ex e p) z := by
  have h1 := ((Fz_contDiff e).contDiffAt (x := z)).log hF.ne'
  have h2 := ((st_contDiff 2 1).comp (qf_contDiff e)).contDiffAt (x := z)
  have h3 := (contDiffAt_const (c := Real.exp (-⟪e, p⟫))).mul
    (h2.div (Fz_contDiff e).contDiffAt hF.ne')
  exact (contDiffAt_const (c := p)).add
    ((h1.smul (contDiffAt_const (c := e))).add (h3.smul (spL e).contDiff.contDiffAt))

theorem Dz_near {e : E} (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ < 1 / 4) (u : E) :
    ‖Dz e z u - u‖ ≤ 1 / 2 * ‖u‖ := by
  obtain ⟨-, h1, -, h3⟩ := st_bounds (abs_qf he hz)
  have e1 : Dz e z u - u = (st 1 (qf e z) - 1) • u + (st 3 (qf e z) * mink e z u) • z := by
    rw [Dz_apply]; module
  have hu := norm_nonneg u
  have h4 : |mink e z u| ≤ 1 / 4 * ‖u‖ :=
    (abs_mink_le he z u).trans (mul_le_mul_of_nonneg_right hz.le hu)
  have h5 : |st 3 (qf e z) * mink e z u| ≤ 1 / 4 * (1 / 4 * ‖u‖) := by
    rw [abs_mul]; exact mul_le_mul h3 h4 (abs_nonneg _) (by norm_num)
  have h6 : |st 3 (qf e z) * mink e z u| * ‖z‖ ≤ 1 / 4 * (1 / 4 * ‖u‖) * (1 / 4) :=
    mul_le_mul h5 hz.le (norm_nonneg _) (by positivity)
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right h1 hu]

section
variable [FiniteDimensional ℝ E]

theorem dex_injective {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hz : ‖z‖ < 1 / 4) :
    Function.Injective (dex e p z : E →ₗ[ℝ] E) := by
  have hD : ∀ u, Dz e z u = 0 → u = 0 := fun u hu => by
    have := Dz_near he hz u
    rw [hu, zero_sub, norm_neg] at this
    exact norm_le_zero_iff.1 (by linarith)
  have hinj : Function.Injective (Dz e z : E →ₗ[ℝ] E) :=
    (injective_iff_map_eq_zero _).2 hD
  refine (injective_iff_map_eq_zero _).2 fun u hu => hD u ?_
  have hu' : dex e p z u = 0 := hu
  obtain ⟨y, -, hy⟩ := exists_refl he (Dz e z u)
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj y
  have hv' : Dz e z v = y := hv
  have h := pull_dS he p (Fz_pos he hz) u v
  rw [hu', map_zero, zero_apply, hv', hy, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h.symm)

theorem dex_equiv {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hz : ‖z‖ < 1 / 4) :
    ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = dex e p z :=
  ⟨(LinearEquiv.ofInjectiveEndo _ (dex_injective he p hz)).toContinuousLinearEquiv, by ext u; rfl⟩

omit [FiniteDimensional ℝ E] in
theorem ex_strict {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hz : ‖z‖ < 1 / 4) :
    HasStrictFDerivAt (ex e p) (dex e p z) z :=
  (ex_contDiffAt e p (Fz_pos he hz)).hasStrictFDerivAt (ex_hasFDerivAt e p (Fz_pos he hz))
    two_ne_zero

theorem ex_map_nhds {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hz : ‖z‖ < 1 / 4) :
    map (ex e p) (𝓝 z) = 𝓝 (ex e p z) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hL⟩ := dex_equiv he p hz
  have h := ex_strict he p hz
  rw [← hL] at h
  exact h.map_nhds_eq_of_equiv

/-- the inverse of the exponential map -/
noncomputable def lg (e p : E) : E → E := Function.invFunOn (ex e p) (Metric.ball 0 (1 / 4))

omit [FiniteDimensional ℝ E] in
theorem lg_ex {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hz : ‖z‖ < 1 / 4) : lg e p (ex e p z) = z :=
  (ex_injOn he p).leftInvOn_invFunOn (by simpa using hz)

theorem lg_hasFDerivAt {e : E} (he : ‖e‖ = 1) (p : E) {z : E} (hz : ‖z‖ < 1 / 4) :
    HasFDerivAt (lg e p) (ContinuousLinearMap.inverse (dex e p z)) (ex e p z) := by
  obtain ⟨L, hL⟩ := dex_equiv he p hz
  have hd := ex_hasFDerivAt e p (Fz_pos he hz)
  rw [← hL] at hd ⊢
  rw [ContinuousLinearMap.inverse_equiv]
  refine HasFDerivAt.of_local_left_inverse ?_ (by rwa [lg_ex he p hz]) ?_
  · rw [ContinuousAt, lg_ex he p hz, ← ex_map_nhds he p hz, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [ball_nhds hz] with w hw
    exact (lg_ex he p hw).symm
  · rw [← ex_map_nhds he p hz, eventually_map]
    filter_upwards [ball_nhds hz] with w hw
    rw [lg_ex he p hw]

theorem Dz'_continuous (e : E) : Continuous (Dz' e) := by
  refine continuous_clm_apply.2 fun x => continuous_clm_apply.2 fun u => ?_
  simp only [Dz'_apply]
  have hs : ∀ n, Continuous fun z => st n (qf e z) := fun n =>
    (st_contDiff 2 n).continuous.comp (qf_contDiff e).continuous
  have hx := (mink_contDiff e x).continuous
  have hu := (mink_contDiff e u).continuous
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  have h5 := hs 5
  exact (((h3.sub h2).mul hx).smul continuous_const).add
    ((h3.smul ((hu.smul continuous_const).add (continuous_const.smul continuous_id))).add
      (((((continuous_const.mul h5).sub h4).mul hx).mul hu).smul continuous_id))

/-! ## Normal coordinates at every point -/

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dS_vol (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) (p : E) {A : Set E}
    (hA : MeasurableSet A) (hA' : A ⊆ Metric.ball 0 (1 / 4)) :
    (dS b e).vol (ex e p '' A) =
      ∫⁻ z in A, ENNReal.ofReal (sqrtDet b (pull (dS b e) (ex e p) (dex e p) z)) := by
  change (volume.withDensity fun x => ENNReal.ofReal (sqrtDet b (gdS e x))) (ex e p '' A) = _
  have hd : ∀ x ∈ A, HasFDerivWithinAt (ex e p) (dex e p x) A x := fun x hx =>
    (ex_hasFDerivAt e p (Fz_pos he (by simpa using hA' hx))).hasFDerivWithinAt
  rw [withDensity_apply', lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hd
    ((ex_injOn he p).mono hA')]
  refine setLIntegral_congr_fun hA fun z _ => ?_
  have h1 : sqrtDet b (gdS e (ex e p z)) = _ := sqrtDet_eq b he (gdS_eq e (ex e p z))
  have h2 : sqrtDet b (pull (dS b e) (ex e p) (dex e p) z) = _ :=
    sqrtDet_eq b he (A := (stretch e (Real.exp ⟪e, ex e p z⟫)).comp (dex e p z))
      (fun u v => gdS_eq e (ex e p z) (dex e p z u) (dex e p z v))
  rw [h1, h2, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have h3 : ((stretch e (Real.exp ⟪e, ex e p z⟫)).comp (dex e p z) : E →ₗ[ℝ] E) =
      (stretch e (Real.exp ⟪e, ex e p z⟫) : E →ₗ[ℝ] E) ∘ₗ (dex e p z : E →ₗ[ℝ] E) := rfl
  rw [h3, LinearMap.det_comp, abs_mul, mul_comm]

/-- **Normal coordinates at any point of de Sitter space.** -/
noncomputable def dsChart (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) (p : E) :
    NormalChart (dS b e) b e (1 / 4) 1 (1 / 4) p where
  exp := ex e p
  log := lg e p
  dexp := dex e p
  dlog z := ContinuousLinearMap.inverse (dex e p z)
  exp_zero := by
    have h : sp e (0:E) = 0 := by simp [sp]
    have h1 : qf e 0 = 0 := by simp [qf, mink]
    have h2 : Fz e 0 = 1 := by rw [Fz, h1, st_zero, inner_zero_right]; simp
    rw [ex, h, h2]; simp
  log_exp z hz := lg_ex he p hz
  isOpen_image := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < 1 / 4 := by simpa using hz
    rw [← ex_map_nhds he p hz']
    exact image_mem_map (Metric.isOpen_ball.mem_nhds hz)
  exp_deriv z hz := hasMFDerivAt_iff_hasFDerivAt.2 (ex_hasFDerivAt e p (Fz_pos he hz))
  log_deriv z hz := hasMFDerivAt_iff_hasFDerivAt.2 (lg_hasFDerivAt he p hz)
  Γ := Gam e
  Γ' := fderiv ℝ (Gam e)
  D := Dz e
  D' := Dz' e
  normal := dS_normal b he p
  D'_cont := (Dz'_continuous e).continuousOn
  curv := dS_curv he
  time z hz u hu := dS_time he p hz u hu
  vol_eq A hA hA' := dS_vol b he p hA hA'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- the exponential map is continuous in base point and vector together -/
theorem ex_continuousAt {X : Set E} (e : E) (p : X) {z : E} (hF : 0 < Fz e z) :
    ContinuousAt (fun y : X × E => ex e y.1 y.2) (p, z) := by
  have h1 : ContinuousAt (fun y : X × E => Real.log (Fz e y.2)) (p, z) :=
    ((Fz_contDiff e).continuous.comp continuous_snd).continuousAt.log hF.ne'
  have h2 : ContinuousAt (fun y : X × E => st 1 (qf e y.2) / Fz e y.2) (p, z) :=
    (((st_contDiff 2 1).continuous.comp (qf_contDiff e).continuous).comp continuous_snd).continuousAt.div
      ((Fz_contDiff e).continuous.comp continuous_snd).continuousAt hF.ne'
  have h3 : ContinuousAt (fun y : X × E => Real.exp (-⟪e, (y.1 : E)⟫)) (p, z) := by fun_prop
  have h4 : ContinuousAt (fun y : X × E => sp e y.2) (p, z) :=
    ((spL e).continuous.comp continuous_snd).continuousAt
  have h5 : ContinuousAt (fun y : X × E => (y.1 : E)) (p, z) := by fun_prop
  exact h5.add ((h1.smul continuousAt_const).add ((h3.mul h2).smul h4))

/-! ## A causal diamond -/

/-- the causal diamond between the origin and `T e`: `|x| ≤ 1 - e^{-t}` and `|x| ≤ e^{-t} - e^{-T}` -/
def dsDiamond (e : E) (T : ℝ) : Set E :=
  {x | ‖sp e x‖ ≤ 1 - Real.exp (-⟪e, x⟫) ∧ ‖sp e x‖ ≤ Real.exp (-⟪e, x⟫) - Real.exp (-T)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dsDiamond_t {e : E} {T : ℝ} {x : E} (hx : x ∈ dsDiamond e T) : 0 ≤ ⟪e, x⟫ ∧ ⟪e, x⟫ ≤ T := by
  have h := norm_nonneg (sp e x)
  have h1 : Real.exp (-⟪e, x⟫) ≤ Real.exp 0 := by rw [Real.exp_zero]; linarith [hx.1]
  have h2 : Real.exp (-T) ≤ Real.exp (-⟪e, x⟫) := by linarith [hx.2]
  rw [Real.exp_le_exp] at h1 h2
  constructor <;> linarith

/-- null cones: `|x_q - x_p| ≤ e^{-t(p)} - e^{-t(q)}` if `p ≤ q` -/
theorem dS_le (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) {p q : E} (h : (dS b e).le p q) :
    ‖sp e q - sp e p‖ ≤ Real.exp (-⟪e, p⟫) - Real.exp (-⟪e, q⟫) := by
  obtain ⟨c, v, hc, rfl, rfl⟩ := h
  obtain ⟨t1, t2⟩ := Spacetime.t_curve hc
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
    (f := fun s => sp e (c s) - sp e (c 0)) (f' := fun s => sp e (v s))
    (B := fun s => Real.exp (-⟪e, c 0⟫) - Real.exp (-⟪e, c s⟫))
    (B' := fun s => Real.exp (-⟪e, c s⟫) * ⟪e, v s⟫)
    (((spL e).continuous.comp_continuousOn hc.cont).sub continuousOn_const)
    (fun s hs => (HasDerivWithinAt.sp e (hasVel_iff.1 (hc.vel s hs))).sub_const _) (by simp)
    (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn t1.neg))
    (fun s hs => by
      have h1 : HasDerivWithinAt (fun s => ⟪e, c s⟫) ⟪e, v s⟫ (Ici s) s := t2 s hs
      refine (h1.neg.exp.const_sub _).congr_deriv ?_
      change -(Real.exp (-⟪e, c s⟫) * -⟪e, v s⟫) = _
      ring)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := hc.prop s hs
      have h1' : gdS e (c s) (v s) (v s) ≤ 0 := h1
      have h2' : 0 ≤ ⟪e, v s⟫ := h2
      rw [gdS_apply he, real_inner_self_eq_norm_sq] at h1'
      refine le_of_sq_le_sq ?_ (by positivity)
      have h3 : Real.exp (-⟪e, c s⟫) ^ 2 * Real.exp (2 * ⟪e, c s⟫) = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
      have h4 := mul_nonneg (sq_nonneg (Real.exp (-⟪e, c s⟫))) (neg_nonneg.2 h1')
      rw [mul_pow]
      linear_combination h4 - ‖sp e (v s)‖ ^ 2 * h3)
  exact key (right_mem_Icc.2 zero_le_one)

/-- **De Sitter space satisfies the hypotheses of the main theorem**, for causal diamonds of any height. -/
noncomputable def dsRegion (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1)
    (hd : 2 ≤ finrank ℝ E) {T : ℝ} (hT : 0 < T) :
    CompactRegion (dS b e) b e (dsDiamond e T) (1 / 4) 1 (1 / 4) T
      (min T ((1 / 2) ^ finrank ℝ E / 32)) where
  isCompact := by
    refine (isCompact_closedBall (0:E) (T + 1)).of_isClosed_subset ?_ fun x hx => ?_
    · have h1 : Continuous fun x => ‖sp e x‖ := continuous_norm.comp (spL e).continuous
      have h2 : Continuous fun x : E => Real.exp (-⟪e, x⟫) := by fun_prop
      exact (isClosed_le h1 (continuous_const.sub h2)).inter (isClosed_le h1 (h2.sub continuous_const))
    · rw [mem_closedBall_zero_iff]
      obtain ⟨h1, h2⟩ := dsDiamond_t hx
      have h3 : x = sp e x + ⟪e, x⟫ • e := by rw [sp, sub_add_cancel]
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg h1]
      linarith [hx.1, Real.exp_pos (-⟪e, x⟫)]
  convex p hp q hq x hx := by
    have h1 := dS_le b he hx.1
    have h2 := dS_le b he hx.2
    have h3 : ‖sp e x‖ ≤ ‖sp e x - sp e p‖ + ‖sp e p‖ := by
      simpa using norm_add_le (sp e x - sp e p) (sp e p)
    have h4 : ‖sp e x‖ ≤ ‖sp e q - sp e x‖ + ‖sp e q‖ := by
      have := norm_sub_le (sp e q) (sp e q - sp e x)
      rw [sub_sub_cancel] at this; linarith
    exact ⟨by linarith [hp.1], by linarith [hq.2]⟩
  chart p := dsChart b he p
  exp_cont p := ⟨fun _ => LinearIsometryEquiv.refl ℝ E, fun _ => rfl, fun z hz =>
    ex_continuousAt e p (Fz_pos he hz)⟩
  height p hp q hq := by
    change |⟪e, q⟫ - ⟪e, p⟫| ≤ T
    have h1 := dsDiamond_t hp
    have h2 := dsDiamond_t hq
    rw [abs_le]; constructor <;> linarith
  norm_e := he
  two_le_dim := hd
  ρ_pos := by norm_num
  κ_pos := by norm_num
  k_nonneg := zero_le_one
  k_small := by norm_num
  r₀_pos := lt_min hT (by positivity)
  r₀_le_H := min_le_left _ _
  r₀_small := by
    have h1 : ((1:ℝ) / 2) ^ finrank ℝ E ≤ (1 / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    have h2 := min_le_right T ((1 / 2) ^ finrank ℝ E / 32)
    have h3 : ((1:ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    rw [h3] at h1
    linarith
  r₀_curv := by
    have h0 : (0:ℝ) ≤ min T ((1 / 2) ^ finrank ℝ E / 32) := (lt_min hT (by positivity)).le
    have h1 := pow_le_pow_left₀ h0 (min_le_right T ((1 / 2) ^ finrank ℝ E / 32)) 2
    have h2 : (4:ℝ) ^ finrank ℝ E * ((1 / 2) ^ finrank ℝ E / 32) ^ 2 = 1 / 1024 := by
      rw [div_pow, ← pow_mul, mul_comm (finrank ℝ E) 2, pow_mul, mul_div_assoc', ← mul_pow]
      norm_num
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 4 ^ finrank ℝ E)
    rw [h2] at h3
    norm_num at h3 ⊢
    linarith

end

end Recheck

/-! ## The main theorem applied to a curved and a flat spacetime -/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume CausalRegion

namespace Recheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The example is really curved: `R(x, e) e = -x` at the centre for spatial `x`. -/
theorem dS_curved {e : E} (he : ‖e‖ = 1) {x : E} (hx : ⟪e, x⟫ = 0) :
    riem (Gam e 0) (fderiv ℝ (Gam e) 0) x e e = -x := by
  have h0 : ‖(0:E)‖ < 1 / 4 := by simp
  rw [riem_dS e (st1_ne he h0) ((Gam_contDiffAt e (st1_ne he h0)).differentiableAt (by norm_num)).hasFDerivAt,
    Dz_zero, Dz_zero, mink_e_left he, mink_comm, mink_e_left he, hx, real_inner_self_eq_norm_sq, he]
  simp

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]

/-- `r₀` may be made smaller -/
noncomputable def shrink {S : Spacetime E M} {b : OrthonormalBasis ι ℝ E} {e : E} {X : Set M}
    {ρ k κ H r₀ r₁ : ℝ} (R : CompactRegion S b e X ρ k κ H r₀) (h1 : 0 < r₁) (h2 : r₁ ≤ r₀) :
    CompactRegion S b e X ρ k κ H r₁ where
  isCompact := R.isCompact
  convex := R.convex
  chart := R.chart
  exp_cont := R.exp_cont
  height := R.height
  norm_e := R.norm_e
  two_le_dim := R.two_le_dim
  ρ_pos := R.ρ_pos
  κ_pos := R.κ_pos
  k_nonneg := R.k_nonneg
  k_small := R.k_small
  r₀_pos := h1
  r₀_le_H := h2.trans R.r₀_le_H
  r₀_small := by linarith [R.r₀_small]
  r₀_curv := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h2 2)
    (mul_nonneg (by positivity) R.k_nonneg)) R.r₀_curv

/-- **An instance of the main theorem.** If a causal set embeds faithfully both in a causal diamond of height
`T` of de Sitter space and in the diamond of height `T` of Minkowski space, then all distances agree up to the
stated error. -/
theorem dS_vs_flat (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) (hd : 2 ≤ finrank ℝ E) {T : ℝ}
    (hT : 0 < T) {C : Type*} [Fintype C] [PartialOrder C]
    {f₁ : C → Points (dS b e) (dsDiamond e T)} {f₂ : C → Points (flatSpace e) (flatDiamond e T)}
    {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 1 ≤ Λ)
    (h₁ : CausalSet.Faithful (intervalVol (dS b e) (dsDiamond e T)) ρ Λ f₁)
    (h₂ : CausalSet.Faithful (intervalVol (flatSpace e) (flatDiamond e T)) ρ Λ f₂) (x y : C) :
    |(dS b e).dist (f₁ x).1 (f₁ y).1 - (flatSpace e).dist (f₂ x).1 (f₂ y).1| ≤
      13 * √(T / min T ((1 / 2) ^ finrank ℝ E / 32) * (T / min (1 / 4) 1) *
        CausalSet.sLen (finrank ℝ E) (flatConst e) ρ Λ) :=
  hauptvermutung_compact (dsRegion b he hd hT)
    (shrink (flatRegion b he hd hT) (lt_min hT (by positivity)) (min_le_left _ _)) hρ hΛ h₁ h₂ x y

end Recheck
