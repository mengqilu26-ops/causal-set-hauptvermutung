import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Stumpff functions

`st n x = ∑ (-x)^k / (2k+n)!`. For `x > 0`, `st 0 x = cos √x`, `st 1 x = sin √x / √x`; for `x < 0` the
hyperbolic versions. They make the exponential map of a space of constant curvature smooth across the light cone.
-/

open scoped Nat Topology
open Set

namespace Recheck

/-- the Stumpff function `c_n` -/
noncomputable def st (n : ℕ) (x : ℝ) : ℝ := ∑' k : ℕ, (-x) ^ k / (2 * k + n)!

theorem fact_ge (n k : ℕ) : k ! ≤ (2 * k + n)! := Nat.factorial_le (by omega)

theorem st_summable (n : ℕ) (x : ℝ) : Summable fun k : ℕ => (-x) ^ k / ((2 * k + n)! : ℝ) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun k => ?_
  rw [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_natCast]
  have h1 : (0:ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h2 : (k ! : ℝ) ≤ (2 * k + n)! := by exact_mod_cast fact_ge n k
  exact div_le_div_of_nonneg_left (by positivity) h1 h2

/-- `c_n(x) = 1/n! - x c_{n+2}(x)` -/
theorem st_rec (n : ℕ) (x : ℝ) : st n x = 1 / (n ! : ℝ) - x * st (n + 2) x := by
  unfold st
  rw [(st_summable n x).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, mul_zero, zero_add]
  rw [sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun k => ?_
  rw [show 2 * (k + 1) + n = 2 * k + (n + 2) by ring, pow_succ]
  ring

theorem st_zero (n : ℕ) : st n 0 = 1 / (n ! : ℝ) := by rw [st_rec]; ring

theorem mul_fact_le (n k : ℕ) : k * k ! ≤ (2 * k + n)! := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  · calc k * k ! ≤ (k + 1) * k ! := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1)! := (Nat.factorial_succ k).symm
      _ ≤ _ := Nat.factorial_le (by omega)

theorem st_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (st n) ((n * st (n + 2) x - st (n + 1) x) / 2) x := by
  set R : ℝ := |x| + 1 with hR
  have hR1 : 1 ≤ R := by linarith [abs_nonneg x]
  have hmem : ∀ y ∈ Ioo (-R) R, |y| ≤ R := fun y hy => abs_le.2 ⟨hy.1.le, hy.2.le⟩
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
    (g := fun (k : ℕ) (y : ℝ) => (-y) ^ k / ((2 * k + n)! : ℝ))
    (g' := fun (k : ℕ) (y : ℝ) => (k * (-y) ^ (k - 1) * (-1)) / ((2 * k + n)! : ℝ))
    (u := fun k : ℕ => R ^ k / k !) (t := Ioo (-R) R) (y₀ := 0) (y := x)
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => (HasDerivAt.pow (hasDerivAt_neg y) k).div_const _)
    (fun k y hy => ?_) ⟨by linarith, by linarith⟩ (st_summable n 0)
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  · refine key.congr_deriv ?_
    have hs : Summable fun k : ℕ => (k * (-x) ^ (k - 1) * (-1)) / ((2 * k + n)! : ℝ) := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial R) fun k => ?_
      exact deriv_term_bound k hR1 (hmem x ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩)
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    unfold st
    rw [← tsum_mul_left, ← ((st_summable (n + 2) x).mul_left (n:ℝ)).tsum_sub (st_summable (n + 1) x),
      ← tsum_div_const]
    refine tsum_congr fun k => ?_
    have e1 : 2 * (k + 1) + n = (2 * k + (n + 1)) + 1 := by ring
    have e2 : 2 * k + (n + 2) = (2 * k + (n + 1)) + 1 := by ring
    have h1 : ((2 * k + (n + 1))! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : ((2 * k + (n + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [e1, e2, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast at h2 ⊢
    field_simp
    ring
  · exact deriv_term_bound k hR1 (hmem y hy)
where
  deriv_term_bound {n : ℕ} {R y : ℝ} (k : ℕ) (hR : 1 ≤ R) (hy : |y| ≤ R) :
      ‖(k * (-y) ^ (k - 1) * (-1)) / ((2 * k + n)! : ℝ)‖ ≤ R ^ k / k ! := by
    have h0 : (0:ℝ) < (2 * k + n)! := by exact_mod_cast Nat.factorial_pos _
    have h1 : (0:ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have h2 : (k:ℝ) * k ! ≤ (2 * k + n)! := by exact_mod_cast mul_fact_le n k
    have h3 : |y| ^ (k - 1) ≤ R ^ k :=
      (pow_le_pow_left₀ (abs_nonneg _) hy _).trans (pow_le_pow_right₀ hR (Nat.sub_le _ _))
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_neg, norm_one, mul_one,
      Real.norm_natCast, Real.norm_natCast, Real.norm_eq_abs, div_le_div_iff₀ h0 h1]
    calc (k:ℝ) * |y| ^ (k - 1) * k ! = |y| ^ (k - 1) * (k * k !) := by ring
      _ ≤ R ^ k * (2 * k + n)! := mul_le_mul h3 h2 (by positivity) (by positivity)

theorem st_differentiable (n : ℕ) : Differentiable ℝ (st n) := fun x => (st_hasDerivAt n x).differentiableAt

theorem st_contDiff (m : ℕ) : ∀ n, ContDiff ℝ m (st n) := by
  induction m with
  | zero => exact fun n => contDiff_zero.2 (st_differentiable n).continuous
  | succ m ih =>
    intro n
    have h : deriv (st n) = fun x => (n * st (n + 2) x - st (n + 1) x) / 2 :=
      funext fun x => (st_hasDerivAt n x).deriv
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨st_differentiable n, fun hm => absurd hm (by simp), ?_⟩
    rw [h]
    exact ((contDiff_const.mul (ih _)).sub (ih _)).div_const _

/-- `cos² + sin² = 1` -/
theorem st_pyth (x : ℝ) : st 0 x ^ 2 + x * st 1 x ^ 2 = 1 := by
  have h : ∀ y, HasDerivAt (fun x => st 0 x ^ 2 + x * st 1 x ^ 2) 0 y := fun y => by
    have h0 := st_hasDerivAt 0 y
    have h1 := st_hasDerivAt 1 y
    refine ((HasDerivAt.pow h0 2).add ((hasDerivAt_id y).mul (HasDerivAt.pow h1 2))).congr_deriv ?_
    have r0 := st_rec 0 y
    have r1 := st_rec 1 y
    norm_num at r0 r1 ⊢
    rw [show st 0 y = 1 - y * st 2 y from r0]
    linear_combination (st 1 y) * r1
  have := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0
  rw [this, st_zero, st_zero]; norm_num

theorem cancel_x {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, x * f x = 0) (x : ℝ) : f x = 0 := by
  have h1 : EqOn f 0 {0}ᶜ := fun y hy => (mul_eq_zero.1 (h y)).resolve_left hy
  exact congrFun (hf.ext_on (dense_compl_singleton 0) continuous_const h1) x

theorem st_P1 (x : ℝ) : st 1 x ^ 2 = st 2 x * (1 + st 0 x) := by
  have hc := fun n => (st_differentiable n).continuous
  have := cancel_x (f := fun x => st 1 x ^ 2 - st 2 x * (1 + st 0 x))
    (((hc 1).pow 2).sub ((hc 2).mul (continuous_const.add (hc 0)))) (fun y => by
      have r0 := st_rec 0 y
      norm_num at r0
      linear_combination st_pyth y - (1 + st 0 y) * r0) x
  linarith

theorem st_P2 (x : ℝ) : st 2 x ^ 2 + x * st 3 x ^ 2 = 2 * (st 3 x - st 4 x) := by
  have hc := fun n => (st_differentiable n).continuous
  have := cancel_x (f := fun x => st 2 x ^ 2 + x * st 3 x ^ 2 - 2 * (st 3 x - st 4 x))
    ((((hc 2).pow 2).add (continuous_id.mul ((hc 3).pow 2))).sub
      (continuous_const.mul ((hc 3).sub (hc 4)))) (fun y => by
      have r0 := st_rec 0 y
      have r1 := st_rec 1 y
      have r2 := st_rec 2 y
      have p := st_P1 y
      norm_num [Nat.factorial] at r0 r1 r2
      rw [r1, r0] at p
      linear_combination p + 2 * r2) x
  linarith

theorem st_abs_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 16) : |st n x| ≤ 16 / 15 := by
  have h1 : HasSum (fun k : ℕ => |x| ^ k) (1 - |x|)⁻¹ :=
    hasSum_geometric_of_lt_one (abs_nonneg x) (by linarith)
  have h2 : ‖∑' k : ℕ, (-x) ^ k / ((2 * k + n)! : ℝ)‖ ≤ (1 - |x|)⁻¹ :=
    tsum_of_norm_bounded h1 fun k => by
      rw [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_natCast]
      refine div_le_self (by positivity) ?_
      exact_mod_cast Nat.factorial_pos _
  refine h2.trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- the numerical bounds that are used, for `|x| ≤ 1/16` -/
theorem st_bounds {x : ℝ} (hx : |x| ≤ 1 / 16) :
    |st 0 x - 1| ≤ 1 / 25 ∧ |st 1 x - 1| ≤ 1 / 60 ∧ |st 2 x| ≤ 3 / 5 ∧ |st 3 x| ≤ 1 / 4 := by
  have r0 := st_rec 0 x
  have r1 := st_rec 1 x
  have r2 := st_rec 2 x
  have r3 := st_rec 3 x
  norm_num [Nat.factorial] at r0 r1 r2 r3
  have m : ∀ {a b : ℝ}, |a| ≤ b → |x * a| ≤ b / 16 := fun {a b} h => by
    rw [abs_mul]
    calc |x| * |a| ≤ 1 / 16 * b := mul_le_mul hx h (abs_nonneg _) (by norm_num)
      _ = b / 16 := by ring
  have b4 := abs_le.1 (m (st_abs_le 4 hx))
  have b5 := abs_le.1 (m (st_abs_le 5 hx))
  have h2 : |st 2 x| ≤ 3 / 5 := by rw [r2, abs_le]; constructor <;> linarith [b4.1, b4.2]
  have h3 : |st 3 x| ≤ 1 / 4 := by rw [r3, abs_le]; constructor <;> linarith [b5.1, b5.2]
  have b2 := abs_le.1 (m h2)
  have b3 := abs_le.1 (m h3)
  refine ⟨?_, ?_, h2, h3⟩
  · rw [r0, abs_le]; constructor <;> linarith [b2.1, b2.2]
  · rw [r1, abs_le]; constructor <;> linarith [b3.1, b3.2]

/-- `c_0` is injective near `0` -/
theorem st0_inj {x y : ℝ} (hx : |x| ≤ 1 / 16) (hy : |y| ≤ 1 / 16) (h : st 0 x = st 0 y) : x = y := by
  have hanti : StrictAntiOn (st 0) (Icc (-(1 / 16)) (1 / 16)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (st_differentiable 0).continuous.continuousOn
      fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(st_hasDerivAt 0 z).deriv]
    have := (abs_le.1 (st_bounds (abs_le.2 ⟨hz.1.le, hz.2.le⟩)).2.1).1
    norm_num
    linarith
  exact hanti.injOn (abs_le.1 hx) (abs_le.1 hy) h

end Recheck

/-! Algebraic identities between Stumpff functions used for the curvature of de Sitter space. -/

namespace Recheck

section
variable {q c1 c2 c3 c4 c5 : ℝ} (h1 : c1 = 1 - q * c3) (h2 : c2 = 1 / 2 - q * c4)
  (h3 : c3 = 1 / 6 - q * c5) (hc : c1 ≠ 0)
include h1 h2 h3 hc

/-- geodesic equation -/
theorem dS_R4 : 2 * ((c3 - c2) / c1) + (c3 + c1 * c2) +
    (3 * c5 - c4 + c3 ^ 2 + c2 * c3 * (1 + c1)) / c1 * q = 0 := by
  field_simp
  subst h3 h2 h1
  ring

/-- the frame is parallel along rays -/
theorem dS_R5 : 3 * c5 - c4 - (3 * c5 - c4 + c3 ^ 2 + c2 * c3 * (1 + c1)) / c1 -
    2 * c3 * ((c3 - c2) / c1) = -(c2 * c3) := by
  field_simp
  subst h3 h2 h1
  ring

variable (hP : c2 ^ 2 + q * c3 ^ 2 = 2 * (c3 - c4))
include hP

theorem dS_R1 : c3 + c1 * c2 - (c3 - c2) / c1 + (c3 - c2) / c1 * (c3 + c1 * c2) * q = c1 ^ 2 := by
  field_simp
  subst h3 h2 h1
  linear_combination (-q * (1 - q * (1 / 6 - q * c5))) * hP

/-- `(n c_{n+2} - c_{n+1})/2` is the derivative of `c_n` -/
theorem dS_R2 : (3 * c5 - c4 + c3 ^ 2 + c2 * c3 * (1 + c1)) / c1 -
    2 * ((((3 * c5 - c4) / 2 - (2 * c4 - c3) / 2) * c1 - (c3 - c2) * ((c3 - c2) / 2)) / c1 ^ 2) +
    ((c3 - c2) / c1) ^ 2 +
    (c3 - c2) / c1 * ((3 * c5 - c4 + c3 ^ 2 + c2 * c3 * (1 + c1)) / c1) * q = c3 * (1 + c1) := by
  field_simp
  subst h3 h2 h1
  linear_combination ((1 - q * (1 / 6 - q * c5)) ^ 2) * hP

theorem dS_R3 : 2 * ((3 * c5 - c4) / 2 + ((c3 - c2) / 2 * c2 + c1 * ((2 * c4 - c3) / 2))) -
    (3 * c5 - c4 + c3 ^ 2 + c2 * c3 * (1 + c1)) / c1 + (c3 + c1 * c2) ^ 2 +
    (3 * c5 - c4 + c3 ^ 2 + c2 * c3 * (1 + c1)) / c1 * (c3 + c1 * c2) * q = 0 := by
  field_simp
  subst h3 h2 h1
  linear_combination (1 - q * (1 / 6 - q * c5)) * hP
end

end Recheck
