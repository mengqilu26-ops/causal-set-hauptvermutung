import CausalVolume.Volume
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From a metric in normal coordinates to the Jacobi equation

`NormalCoords` describes a metric `g` on the coordinate ball of radius `ρ`, its Christoffel symbols
`Γ`, the fact that rays from the origin are geodesics, and the frame that is parallel along them,
through its coframe `D` (so `D z u` are the frame components of the coordinate vector `u` at `z`).
From these the file PROVES that the frame is orthonormal, and that `D` solves the Jacobi equation with
the curvature tensor computed from `Γ`.
-/

open scoped RealInnerProductSpace ENNReal
open Set MeasureTheory Module

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the inner product as a continuous bilinear map -/
noncomputable def innerL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

/-- the Minkowski form as a continuous bilinear map -/
noncomputable def minkL (e : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  innerL E - (2:ℝ) • (innerSL ℝ e).smulRight (innerSL ℝ e)

theorem minkL_apply (e u v : E) : minkL e u v = mink e u v := by
  have h : minkL e u v = ⟪u, v⟫ - 2 * (⟪e, u⟫ * ⟪e, v⟫) := rfl
  rw [h, mink]; ring

/-- the Riemann tensor `R(x, y) v` of a connection with symbols `Γ` and derivative `Γ'` at a point -/
def riem (Γ : E →L[ℝ] E →L[ℝ] E) (Γ' : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (x y v : E) : E :=
  Γ' x y v - Γ' y x v + Γ x (Γ y v) - Γ y (Γ x v)

/-- A Lorentzian metric in normal coordinates on the ball of radius `ρ`, with its radially parallel
orthonormal frame. The origin is the point `p`, `e` the time direction there. -/
structure NormalCoords (e : E) (ρ : ℝ) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Γ' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (D : E → E →L[ℝ] E) (D' : E → E →L[ℝ] E →L[ℝ] E) : Prop where
  /-- at the origin the metric is the Minkowski form -/
  g_zero : ∀ u v, g 0 u v = mink e u v
  /-- `Γ` is torsion free -/
  Γ_symm : ∀ z, ‖z‖ < ρ → ∀ u v, Γ z u v = Γ z v u
  /-- `Γ` is compatible with `g`; with `Γ_symm` this says that `Γ` is the Levi-Civita connection -/
  compat : ∀ z, ‖z‖ < ρ → ∃ g' : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ, HasFDerivAt g g' z ∧
    ∀ x u v, g' x u v = g z (Γ z x u) v + g z u (Γ z x v)
  /-- `Γ` is differentiable, with derivative `Γ'` -/
  Γ_deriv : ∀ z, ‖z‖ < ρ → HasFDerivAt Γ (Γ' z) z
  /-- rays from the origin are geodesics: the coordinates are normal -/
  geodesic : ∀ z, ‖z‖ < ρ → ∀ s ∈ Icc (0:ℝ) 1, Γ (s • z) z z = 0
  /-- the frame at the origin is the given one -/
  D_zero : ∀ u, D 0 u = u
  /-- the coframe is differentiable, with derivative `D'` -/
  D_deriv : ∀ z, ‖z‖ < ρ → HasFDerivAt D (D' z) z
  /-- the frame is parallel along rays -/
  D_parallel : ∀ z, ‖z‖ < ρ → ∀ s ∈ Icc (0:ℝ) 1, ∀ u,
    D' (s • z) z u = D (s • z) (Γ (s • z) z u)

/-- The curvature operator is bounded by `k` on simple bivectors, in the parallel frame. `D z` turns
coordinate vectors into frame components. -/
def CurvBound (e : E) (ρ k : ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E) (Γ' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (D : E → E →L[ℝ] E) : Prop :=
  ∀ z, ‖z‖ < ρ → ∀ x y u v,
    |mink e (D z (riem (Γ z) (Γ' z) x y u)) v| ≤ k * area (D z x) (D z y) * area (D z u) v

section
variable {e : E} {ρ : ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {Γ' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E} {D : E → E →L[ℝ] E} {D' : E → E →L[ℝ] E →L[ℝ] E}

theorem ray_mem {z : E} (hz : ‖z‖ < ρ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ‖s • z‖ < ρ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  nlinarith [norm_nonneg z, hs.1, hs.2]

theorem ray_deriv (z : E) (s : ℝ) : HasDerivAt (fun s : ℝ => s • z) z s := by
  simpa using (hasDerivAt_id s).smul_const z

variable (N : NormalCoords e ρ g Γ Γ' D D')
include N

/-- derivative along a ray of the coframe applied to a moving vector -/
theorem D_ray {z : E} (hz : ‖z‖ < ρ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {y : ℝ → E} {y' : E}
    (hy : HasDerivAt y y' s) :
    HasDerivAt (fun s => D (s • z) (y s)) (D (s • z) (Γ (s • z) z (y s) + y')) s := by
  have h1 := (N.D_deriv _ (ray_mem hz hs)).comp_hasDerivAt s (ray_deriv z s)
  have h2 := h1.clm_apply hy
  refine h2.congr_deriv ?_
  rw [map_add, N.D_parallel z hz s hs]
  rfl

/-- the radial vector is parallel along its ray -/
theorem D_radial {z : E} (hz : ‖z‖ < ρ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : D (s • z) z = z := by
  have h : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => D (s • z) z) 0 r := fun r hr => by
    refine (D_ray N hz hr (hasDerivAt_const r z)).congr_deriv ?_
    rw [N.geodesic z hz r hr, add_zero, map_zero]
  have := constant_of_has_deriv_right_zero (f := fun s : ℝ => D (s • z) z) (a := 0) (b := 1)
    (fun r hr => (h r hr).continuousAt.continuousWithinAt)
    (fun r hr => (h r (Ico_subset_Icc_self hr)).hasDerivWithinAt) s hs
  simpa [N.D_zero] using this

/-- **The frame is orthonormal**: `g(u, v)` is the Minkowski product of the frame components. -/
theorem g_eq {z : E} (hz : ‖z‖ < ρ) (u v : E) : g z u v = mink e (D z u) (D z v) := by
  -- both sides solve the same linear equation along the ray
  let B : E →L[ℝ] E →L[ℝ] ℝ := minkL e
  have hB : ∀ u v, B u v = mink e u v := minkL_apply e
  let β : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s => B.bilinearComp (D (s • z)) (D (s • z))
  have hβ : ∀ s u v, β s u v = mink e (D (s • z) u) (D (s • z) v) := fun s u v => by simp [β, hB]
  let δ : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s => g (s • z) - β s
  have hDd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => D (s • z))
      ((D (s • z)).comp (Γ (s • z) z)) s := fun s hs => by
    refine ((N.D_deriv _ (ray_mem hz hs)).comp_hasDerivAt s (ray_deriv z s)).congr_deriv ?_
    ext x
    exact N.D_parallel z hz s hs x
  have hβd : ∀ s ∈ Icc (0:ℝ) 1, ∃ β' : E →L[ℝ] E →L[ℝ] ℝ, HasDerivAt β β' s ∧
      ∀ u v, β' u v = β s (Γ (s • z) z u) v + β s u (Γ (s • z) z v) := fun s hs => by
    let F := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv
    have h1 := (hasDerivAt_const s B).clm_comp (hDd s hs)
    have h2 := F.hasFDerivAt.comp_hasDerivAt s h1
    have h3 := h2.clm_comp (hDd s hs)
    have h4 := F.hasFDerivAt.comp_hasDerivAt s h3
    refine ⟨_, h4, fun u v => ?_⟩
    simp [F, β]
  have hδd : ∀ s ∈ Icc (0:ℝ) 1, ∃ δ' : E →L[ℝ] E →L[ℝ] ℝ, HasDerivAt δ δ' s ∧
      ∀ u v, δ' u v = δ s (Γ (s • z) z u) v + δ s u (Γ (s • z) z v) := fun s hs => by
    obtain ⟨β', h1, h2⟩ := hβd s hs
    obtain ⟨g', h3, h4⟩ := N.compat _ (ray_mem hz hs)
    refine ⟨g' z - β', (h3.comp_hasDerivAt s (ray_deriv z s)).sub h1, fun u v => ?_⟩
    simp only [δ, sub_apply, h4, h2]
    ring
  choose! δ' hδ1 hδ2 using hδd
  have hΓc : ContinuousOn (fun s : ℝ => Γ (s • z) z) (Icc 0 1) := fun s hs =>
    (((N.Γ_deriv _ (ray_mem hz hs)).comp_hasDerivAt s (ray_deriv z s)).clm_apply
      (hasDerivAt_const s z)).continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hΓc
  have hbd : ∀ s ∈ Ico (0:ℝ) 1, ‖δ' s‖ ≤ 2 * G * ‖δ s‖ + 0 := fun s hs => by
    have hs' := Ico_subset_Icc_self hs
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG s hs')
    rw [add_zero]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
    rw [hδ2 s hs']
    have hΓu : ∀ u, ‖Γ (s • z) z u‖ ≤ G * ‖u‖ := fun u =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hG s hs') (norm_nonneg _))
    have e1 : ‖δ s (Γ (s • z) z u) v‖ ≤ ‖δ s‖ * (G * ‖u‖) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by gcongr; exact hΓu u)
    have e2 : ‖δ s u (Γ (s • z) z v)‖ ≤ ‖δ s‖ * ‖u‖ * (G * ‖v‖) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by gcongr; exact hΓu v)
    refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    ring
  have hδ0 : δ 0 = 0 := by
    ext u v
    simp [δ, hβ, N.g_zero, N.D_zero]
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := δ) (f' := δ') (δ := 0)
    (fun s hs => (hδ1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hδ1 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [hδ0]) hbd 1 (by simp)
  rw [gronwallBound_ε0_δ0] at this
  have h1 : δ 1 = 0 := norm_le_zero_iff.1 this
  have h2 := congrArg (fun F : E →L[ℝ] E →L[ℝ] ℝ => F u v) h1
  simp only [δ, sub_apply, hβ, one_smul, zero_apply] at h2
  linarith

/-- In normal coordinates `(∂_u Γ)(z, z) = -2 Γ(u, z)` along the ray through `z`. -/
theorem normal_deriv {z : E} (hz : ‖z‖ < ρ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (u : E) :
    Γ' (s • z) (s • u) z z = -(2:ℝ) • Γ (s • z) u z := by
  have hzs := ray_mem hz hs
  rcases hs.1.eq_or_lt with h0 | h0
  · -- at the origin `Γ = 0`
    have hρ : 0 < ρ := (norm_nonneg z).trans_lt hz
    have h1 : ∀ x, Γ 0 x x = 0 := fun x => by
      set t : ℝ := ρ / (2 * (‖x‖ + 1)) with ht
      have hx := norm_nonneg x
      have ht0 : 0 < t := by positivity
      have h2 : ‖t • x‖ < ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        nlinarith
      have h3 := N.geodesic _ h2 0 (by simp)
      rw [zero_smul, map_smul, map_smul, smul_apply, smul_smul] at h3
      exact (smul_eq_zero.1 h3).resolve_left (by positivity)
    have h2 := h1 (u + z)
    simp only [map_add, add_apply, h1, zero_add, add_zero] at h2
    rw [N.Γ_symm 0 (by simpa using hρ) z u, ← two_smul ℝ] at h2
    rw [← h0, zero_smul, zero_smul, map_zero, neg_smul, h2]
    simp
  · have h1 : HasFDerivAt (fun y => Γ y y y) (0 : E →L[ℝ] E) (s • z) := by
      refine (hasFDerivAt_const (0:E) (s • z)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzs] with y hy
      simpa using N.geodesic y hy 1 (by simp)
    have h2 := ((N.Γ_deriv _ hzs).clm_apply (hasFDerivAt_id (s • z))).clm_apply
      (hasFDerivAt_id (s • z))
    have h3 := congrArg (fun L : E →L[ℝ] E => L u) (h2.unique h1)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, id,
      zero_apply, map_smul, smul_apply] at h3
    rw [N.Γ_symm _ hzs z u] at h3
    have h4 : s • (s • Γ' (s • z) u z z + (2:ℝ) • Γ (s • z) u z) = 0 := by
      rw [← h3]; module
    have h5 := (smul_eq_zero.1 h4).resolve_left h0.ne'
    rw [map_smul, smul_apply, smul_apply, neg_smul]
    exact eq_neg_of_add_eq_zero_left h5

/-- **The Jacobi equation.** The coframe of a metric in normal coordinates is given by Jacobi
fields of its curvature tensor. -/
theorem jacobi_of_metric {k : ℝ} (K : CurvBound e ρ k Γ Γ' D) {z : E} (hz : ‖z‖ < ρ) (u : E) :
    IsJacobi e k z u (D z u) := by
  have hy : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s • u) u s := fun s => ray_deriv u s
  refine ⟨fun s => D (s • z) (s • u), fun s => D (s • z) (Γ (s • z) z (s • u) + u),
    fun s => D (s • z) (riem (Γ (s • z)) (Γ' (s • z)) (s • u) z z),
    fun s hs => (D_ray N hz hs (hy s)).hasDerivWithinAt, fun s hs => ?_, fun s hs x => ?_,
    by simp, by simp [N.D_zero], by simp⟩
  · have hzs := ray_mem hz hs
    have h1 := (((N.Γ_deriv _ hzs).comp_hasDerivAt s (ray_deriv z s)).clm_apply
      (hasDerivAt_const s z)).clm_apply (hy s)
    have h2 := D_ray N hz hs (h1.add_const u)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [← map_neg]
    congr 1
    -- symmetry of the derivative of `Γ`
    have h3 : ∀ a b, Γ' (s • z) z a b = Γ' (s • z) z b a := fun a b => by
      have e1 := ((N.Γ_deriv _ hzs).clm_apply (hasFDerivAt_const a (s • z))).clm_apply
        (hasFDerivAt_const b (s • z))
      have e2 := ((N.Γ_deriv _ hzs).clm_apply (hasFDerivAt_const b (s • z))).clm_apply
        (hasFDerivAt_const a (s • z))
      have e3 : (fun y => Γ y b a) =ᶠ[nhds (s • z)] fun y => Γ y a b := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzs] with y hy
        exact N.Γ_symm y hy b a
      have e4 := congrArg (fun L : E →L[ℝ] E => L z) (e1.unique (e2.congr_of_eventuallyEq e3.symm))
      simpa using e4
    have h4 := normal_deriv N hz hs u
    have h5 := N.geodesic z hz s hs
    have h6 := N.Γ_symm _ hzs z u
    have h7 := h3 z u
    have h8 : riem (Γ (s • z)) (Γ' (s • z)) (s • u) z z =
        -(2:ℝ) • Γ (s • z) u z - s • Γ' (s • z) z u z - s • Γ (s • z) z (Γ (s • z) u z) := by
      unfold riem
      rw [h4, h5]
      simp only [map_smul, smul_apply, map_zero, add_zero]
    rw [h8]
    simp only [Function.comp_apply, map_smul, map_add, map_zero, add_zero, h6, h7]
    module
  · have h := K (s • z) (ray_mem hz hs) (s • u) z z x
    rwa [D_radial N hz hs] at h

end

/-! ## The volume element -/

/-- `√|det g|` in an orthonormal basis of the coordinate space, the usual volume element. -/
noncomputable def sqrtDet {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (g : E →L[ℝ] E →L[ℝ] ℝ) : ℝ := √|(Matrix.of fun i j => g (b i) (b j)).det|

theorem sqrtDet_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1) {g : E →L[ℝ] E →L[ℝ] ℝ} {A : E →L[ℝ] E}
    (h : ∀ u v, g u v = mink e (A u) (A v)) :
    sqrtDet b g = |LinearMap.det (A : E →ₗ[ℝ] E)| := by
  -- the reflection `v ↦ v - 2⟪e,v⟫e`
  set σ : E →ₗ[ℝ] E := LinearMap.transvection (innerSL ℝ e).toLinearMap (-(2:ℝ) • e) with hσ
  have hσd : LinearMap.det σ = -1 := by
    rw [hσ, LinearMap.transvection.det]
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he]
    norm_num
  have hσa : ∀ u v, mink e u v = ⟪u, σ v⟫ := fun u v => by
    simp only [hσ, LinearMap.transvection.apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_add_right, real_inner_smul_right, mink, real_inner_comm e u]
    ring
  have hM : (Matrix.of fun i j => g (b i) (b j)) =
      (LinearMap.toMatrix b.toBasis b.toBasis (A : E →ₗ[ℝ] E)).transpose *
        LinearMap.toMatrix b.toBasis b.toBasis (σ ∘ₗ (A : E →ₗ[ℝ] E)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, h, hσa, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [real_inner_comm]
  rw [sqrtDet, hM, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    LinearMap.det_toMatrix, LinearMap.det_comp, hσd]
  rw [show LinearMap.det (A : E →ₗ[ℝ] E) * (-1 * LinearMap.det (A : E →ₗ[ℝ] E)) =
    -(LinearMap.det (A : E →ₗ[ℝ] E)) ^ 2 by ring, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

end CausalVolume
