import CausalVolume.Minkowski
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Jacobi equation (step 2)

If `|J''| ≤ a |J|` on `[0,1]`, `J 0 = 0` and `a ≤ 1`, then `|J 1 - J' 0| ≤ (a/5) |J' 0|`.
-/

open Set

namespace CausalVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem toIci {f : ℝ → E} {f' : E} {s a b : ℝ} (hs : s ∈ Ico a b)
    (h : HasDerivWithinAt f f' (Icc a b) s) : HasDerivWithinAt f f' (Ici s) s :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)

theorem jacobi_step {J J' J'' : ℝ → E} {a B : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt J (J' s) (Icc 0 1) s)
    (h2 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt J' (J'' s) (Icc 0 1) s)
    (h3 : ∀ s ∈ Icc (0:ℝ) 1, ‖J'' s‖ ≤ a * ‖J s‖) (h0 : J 0 = 0)
    (hB : ∀ s ∈ Icc (0:ℝ) 1, ‖J s‖ ≤ B * s) :
    ∀ s ∈ Icc (0:ℝ) 1, ‖J s - s • J' 0‖ ≤ a * B * s ^ 3 / 6 := by
  have hJ' : ∀ s ∈ Icc (0:ℝ) 1, ‖J' s - J' 0‖ ≤ a * B * s ^ 2 / 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => J' s - J' 0)
      (f' := J'') (B' := fun s => a * B * s)
      (fun s hs => ((h2 s hs).continuousWithinAt).sub continuousWithinAt_const)
      (fun s hs => (toIci hs (h2 s (Ico_subset_Icc_self hs))).sub_const _) (by simp) ?_ ?_
    · intro s
      have := ((hasDerivAt_pow 2 s).const_mul (a * B)).div_const 2
      convert this using 1
      simp; ring
    · intro s hs
      have hs' := Ico_subset_Icc_self hs
      calc _ ≤ a * ‖J s‖ := h3 s hs'
        _ ≤ a * (B * s) := mul_le_mul_of_nonneg_left (hB s hs') ha
        _ = _ := by ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => J s - s • J' 0)
      (f' := fun s => J' s - J' 0) (B' := fun s => a * B * s ^ 2 / 2)
      ?_ ?_ (by simp [h0]) ?_ (fun s hs => hJ' s (Ico_subset_Icc_self hs))
  · exact fun s hs => ((h1 s hs).continuousWithinAt).sub (by fun_prop)
  · intro s hs
    have := (toIci hs (h1 s (Ico_subset_Icc_self hs))).sub
      ((hasDerivWithinAt_id s (Ici s)).smul_const (J' 0))
    exact this.congr_deriv (by simp)
  · intro s
    have := ((hasDerivAt_pow 3 s).const_mul (a * B)).div_const 6
    convert this using 1
    simp; ring

/-- **Step 2.** Deviation of a Jacobi field from the flat one. -/
theorem jacobi_est {J J' J'' : ℝ → E} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (h1 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt J (J' s) (Icc 0 1) s)
    (h2 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt J' (J'' s) (Icc 0 1) s)
    (h3 : ∀ s ∈ Icc (0:ℝ) 1, ‖J'' s‖ ≤ a * ‖J s‖) (h0 : J 0 = 0) :
    ‖J 1 - J' 0‖ ≤ a / 5 * ‖J' 0‖ := by
  set S : Set ℝ := {B | 0 ≤ B ∧ ∀ s ∈ Icc (0:ℝ) 1, ‖J s‖ ≤ B * s} with hS
  have hne : S.Nonempty := by
    obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun s hs => (h2 s hs).continuousWithinAt : ContinuousOn J' (Icc 0 1))
    refine ⟨N, (norm_nonneg _).trans (hN 0 (by simp)), fun s hs => ?_⟩
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := J) (f' := J') (C := N)
      (fun s hs => (h1 s hs).continuousWithinAt)
      (fun s hs => toIci hs (h1 s (Ico_subset_Icc_self hs)))
      (fun s hs => hN s (Ico_subset_Icc_self hs)) s hs
    simpa [h0] using this
  have hbd : BddBelow S := ⟨0, fun B hB => hB.1⟩
  set B := sInf S with hBd
  have hBS : ∀ s ∈ Icc (0:ℝ) 1, ‖J s‖ ≤ B * s := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · simp [← h, h0]
    · rw [← div_le_iff₀ h]
      exact le_csInf hne fun b hb => (div_le_iff₀ h).2 (hb.2 s hs)
  have hB0 : 0 ≤ B := le_csInf hne fun b hb => hb.1
  have hst := jacobi_step ha h1 h2 h3 h0 hBS
  have hle : B ≤ ‖J' 0‖ + a * B / 6 := by
    refine csInf_le hbd ⟨by positivity, fun s hs => ?_⟩
    have h4 := hst s hs
    have h5 : ‖J s‖ ≤ ‖J s - s • J' 0‖ + ‖s • J' 0‖ := by
      simpa using norm_add_le (J s - s • J' 0) (s • J' 0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h5
    have h6 : s ^ 3 ≤ s := by nlinarith [hs.1, hs.2, mul_nonneg hs.1 hs.1, mul_nonneg hs.1 (sub_nonneg.2 hs.2)]
    have h7 : a * B * s ^ 3 ≤ a * B * s := mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have h8 := hst 1 (by simp)
  simp only [one_smul, one_pow, mul_one] at h8
  have h9 : B ≤ 6 / 5 * ‖J' 0‖ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h9 ha]

end CausalVolume
