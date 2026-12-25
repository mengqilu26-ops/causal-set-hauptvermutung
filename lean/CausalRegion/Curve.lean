import CausalVolume.Length
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Curves with one-sided velocities on a manifold

`HasVel c v s`: the curve `c` has right derivative `v` at `s`. `CurveOn P c v a b`: `c` is continuous on
`[a, b]`, and at every `s < b` it has a right derivative `v s` satisfying `P (c s) (v s)`.
-/

open scoped Manifold Topology
open Set Filter

namespace CausalRegion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- `v` is the right derivative of the curve `c` at `s`. -/
def HasVel (c : ℝ → M) (v : E) (s : ℝ) : Prop :=
  HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Ici s) s (ContinuousLinearMap.toSpanSingleton ℝ v)

/-- composition with a function to a vector space -/
theorem HasVel.comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → M} {v : E} {s : ℝ}
    (h : HasVel c v s) {f : M → F} {f' : E →L[ℝ] F}
    (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (c s) f') :
    HasDerivWithinAt (fun r => f (c r)) (f' v) (Ici s) s := by
  have h1 : HasFDerivWithinAt (f ∘ c) (f'.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) (Ici s) s :=
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt).1 (hf.comp_hasMFDerivWithinAt s h)
  have h2 := h1.hasDerivWithinAt
  refine h2.congr_deriv ?_
  exact congrArg f' (one_smul ℝ v)

/-- image of a curve in the model space -/
theorem hasVel_push {z : ℝ → E} {u : E} {s : ℝ} (hz : HasDerivWithinAt z u (Ici s) s) {f : E → M}
    {f' : E →L[ℝ] E} (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (z s) f') :
    HasVel (fun r => f (z r)) (f' u) s := by
  have h1 := hf.comp_hasMFDerivWithinAt s
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hz.hasFDerivWithinAt)
  have h2 : f'.comp (ContinuousLinearMap.toSpanSingleton ℝ u) =
      ContinuousLinearMap.toSpanSingleton ℝ (f' u) := by
    ext; simp
  exact HasMFDerivWithinAt.congr_mfderiv h1 h2

theorem hasVel_iff {z : ℝ → E} {u : E} {s : ℝ} :
    HasVel z u s ↔ HasDerivWithinAt z u (Ici s) s := by
  constructor
  · intro h
    have h1 : HasFDerivWithinAt z (ContinuousLinearMap.toSpanSingleton ℝ u) (Ici s) s :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
    exact hasFDerivWithinAt_iff_hasDerivWithinAt.1 h1 |>.congr_deriv (by simp)
  · intro h
    exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h.hasFDerivWithinAt

theorem HasVel.congr {c c₁ : ℝ → M} {v : E} {s : ℝ} (h : HasVel c v s)
    (he : c₁ =ᶠ[𝓝[≥] s] c) (hs : c₁ s = c s) : HasVel c₁ v s := by
  have h1 := HasMFDerivWithinAt.congr_of_eventuallyEq h he hs
  exact HasMFDerivWithinAt.congr_mfderiv h1 rfl

/-- affine change of parameter -/
theorem HasVel.affine {c : ℝ → M} {v : E} {l m s : ℝ} (hl : 0 < l) (h : HasVel c v (l * s + m)) :
    HasVel (fun r => c (l * r + m)) (l • v) s := by
  have h0 : HasDerivWithinAt (fun r : ℝ => l * r + m) l (Ici s) s := by
    simpa using (((hasDerivAt_id s).const_mul l).add_const m).hasDerivWithinAt
  have h1 := HasMFDerivWithinAt.comp (f := fun r : ℝ => l * r + m) (g := c) (s := Ici s) s h
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h0.hasFDerivWithinAt)
    (fun r hr => by
      have : s ≤ r := hr
      change l * s + m ≤ l * r + m
      nlinarith)
  have h2 : (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.toSpanSingleton ℝ l) =
      ContinuousLinearMap.toSpanSingleton ℝ (l • v) := by
    ext; simp
  exact HasMFDerivWithinAt.congr_mfderiv h1 h2

/-- A curve on `[a, b]` whose right velocities satisfy `P`. -/
structure CurveOn (P : M → E → Prop) (c : ℝ → M) (v : ℝ → E) (a b : ℝ) : Prop where
  cont : ContinuousOn c (Icc a b)
  vel : ∀ s ∈ Ico a b, HasVel c (v s) s
  prop : ∀ s ∈ Ico a b, P (c s) (v s)

variable {P : M → E → Prop} {c c₁ c₂ : ℝ → M} {v v₁ v₂ : ℝ → E} {a b d : ℝ}

theorem CurveOn.mono {a' b' : ℝ} (h : CurveOn P c v a b) (h1 : a ≤ a') (h2 : b' ≤ b) :
    CurveOn P c v a' b' :=
  ⟨h.cont.mono (Icc_subset_Icc h1 h2), fun s hs => h.vel s ⟨h1.trans hs.1, hs.2.trans_le h2⟩,
    fun s hs => h.prop s ⟨h1.trans hs.1, hs.2.trans_le h2⟩⟩

theorem CurveOn.affine {l m : ℝ} (hl : 0 < l) (hP : ∀ x u, P x u → P x (l • u))
    (h : CurveOn P c v (l * a + m) (l * b + m)) :
    CurveOn P (fun r => c (l * r + m)) (fun r => l • v (l * r + m)) a b := by
  have hI : ∀ s ∈ Ico a b, l * s + m ∈ Ico (l * a + m) (l * b + m) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine ⟨h.cont.comp (by fun_prop) fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩,
    fun s hs => (h.vel _ (hI s hs)).affine hl, fun s hs => hP _ _ (h.prop _ (hI s hs))⟩

/-- concatenation of functions -/
noncomputable def glue {β : Type*} (b : ℝ) (f₁ f₂ : ℝ → β) (s : ℝ) : β := if s < b then f₁ s else f₂ s

theorem glue_left {β : Type*} {f₁ f₂ : ℝ → β} (h : f₁ b = f₂ b) {s : ℝ} (hs : s ≤ b) :
    glue b f₁ f₂ s = f₁ s := by
  rcases hs.eq_or_lt with h1 | h1
  · simp [glue, h1, h]
  · simp [glue, h1]

theorem glue_right {β : Type*} {f₁ f₂ : ℝ → β} {s : ℝ} (hs : b ≤ s) : glue b f₁ f₂ s = f₂ s := by
  simp [glue, not_lt.2 hs]

theorem glue_cont {β : Type*} [TopologicalSpace β] {f₁ f₂ : ℝ → β} (hab : a ≤ b) (hbd : b ≤ d)
    (h : f₁ b = f₂ b) (h1 : ContinuousOn f₁ (Icc a b)) (h2 : ContinuousOn f₂ (Icc b d)) :
    ContinuousOn (glue b f₁ f₂) (Icc a d) := by
  rw [← Icc_union_Icc_eq_Icc hab hbd]
  exact (h1.congr fun s hs => glue_left h hs.2).union_of_isClosed
    (h2.congr fun s hs => glue_right hs.1) isClosed_Icc isClosed_Icc

theorem CurveOn.glue (hab : a ≤ b) (hbd : b ≤ d) (h : c₁ b = c₂ b) (h1 : CurveOn P c₁ v₁ a b)
    (h2 : CurveOn P c₂ v₂ b d) : CurveOn P (glue b c₁ c₂) (CausalRegion.glue b v₁ v₂) a d := by
  refine ⟨glue_cont hab hbd h h1.cont h2.cont, fun s hs => ?_, fun s hs => ?_⟩
  · rcases lt_or_ge s b with hsb | hsb
    · have e1 : CausalRegion.glue b v₁ v₂ s = v₁ s := by simp [CausalRegion.glue, hsb]
      rw [e1]
      refine (h1.vel s ⟨hs.1, hsb⟩).congr ?_ (glue_left h hsb.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsb)] with r hr
      exact glue_left h (le_of_lt hr)
    · rw [glue_right hsb]
      refine (h2.vel s ⟨hsb, hs.2⟩).congr ?_ (glue_right hsb)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact glue_right (hsb.trans hr)
  · rcases lt_or_ge s b with hsb | hsb
    · have e1 : CausalRegion.glue b v₁ v₂ s = v₁ s := by simp [CausalRegion.glue, hsb]
      rw [e1, glue_left h hsb.le]
      exact h1.prop s ⟨hs.1, hsb⟩
    · rw [glue_right hsb, glue_right hsb]
      exact h2.prop s ⟨hsb, hs.2⟩

theorem glue_deriv {f₁ f₂ f₁' f₂' : ℝ → ℝ} (h : f₁ b = f₂ b)
    (h1 : ∀ s ∈ Ico a b, HasDerivWithinAt f₁ (f₁' s) (Ici s) s)
    (h2 : ∀ s ∈ Ico b d, HasDerivWithinAt f₂ (f₂' s) (Ici s) s) :
    ∀ s ∈ Ico a d, HasDerivWithinAt (glue b f₁ f₂) (glue b f₁' f₂' s) (Ici s) s := by
  intro s hs
  rcases lt_or_ge s b with hsb | hsb
  · have e1 : glue b f₁' f₂' s = f₁' s := by simp [glue, hsb]
    rw [e1]
    refine (h1 s ⟨hs.1, hsb⟩).congr_of_eventuallyEq ?_ (glue_left h hsb.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsb)] with r hr
    exact glue_left h (le_of_lt hr)
  · rw [glue_right hsb]
    refine HasDerivWithinAt.congr (h2 s ⟨hsb, hs.2⟩) (fun r hr => ?_) (glue_right hsb)
    have hr' : s ≤ r := hr
    exact glue_right (hsb.trans hr')

theorem deriv_affine {f f' : ℝ → ℝ} {l m : ℝ} (hl : 0 < l)
    (h : ∀ s ∈ Ico (l * a + m) (l * b + m), HasDerivWithinAt f (f' s) (Ici s) s) :
    ∀ s ∈ Ico a b, HasDerivWithinAt (fun r => f (l * r + m)) (l * f' (l * s + m)) (Ici s) s := by
  intro s hs
  have h0 : HasDerivWithinAt (fun r : ℝ => l * r + m) l (Ici s) s := by
    simpa using (((hasDerivAt_id s).const_mul l).add_const m).hasDerivWithinAt
  have h1 := h (l * s + m) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hm : MapsTo (fun r : ℝ => l * r + m) (Ici s) (Ici (l * s + m)) := fun r hr => by
    have : s ≤ r := hr
    change l * s + m ≤ l * r + m
    nlinarith
  have h2 := HasDerivWithinAt.comp (h := fun r : ℝ => l * r + m) (h₂ := f) s h1 h0 hm
  rw [mul_comm] at h2
  exact h2

end CausalRegion
