import CausalSet.Main

/-!
# Two smaller checks
* `poisson_arith`: the last step in the proof of Theorem 4. If the Poisson bounds hold for an
  inner and an outer diamond, the count satisfies the faithfulness inequality.
* `flatRegion`: a flat two-dimensional diamond satisfies every hypothesis in `Region`, so those
  hypotheses are consistent.
-/

open scoped Classical

namespace CausalSet

/-- End of the proof of Theorem 4, with `Λ = 2x + 2B`. `Nm`, `Np` are the counts in the inner and
outer diamonds, `μm`, `μp` their means. -/
theorem poisson_arith {N Nm Np μ μm μp x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hμm : 0 ≤ μm)
    (h1 : Nm ≤ N) (h2 : N ≤ Np) (m1 : μm ≤ μ) (m3 : μp ≤ μ + B) (m4 : μ - B ≤ μm)
    (c1 : |Nm - μm| ≤ √(2 * μm * x) + x) (c2 : |Np - μp| ≤ √(2 * μp * x) + x) :
    |N - μ| ≤ √((2 * x + 2 * B) * μ) + (2 * x + 2 * B) := by
  have hμ : 0 ≤ μ := hμm.trans m1
  have s1 : √(2 * μm * x) ≤ √((2 * x + 2 * B) * μ) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right m1 hx, mul_nonneg hB hμ]
  have s2 : √(2 * μp * x) ≤ √((2 * x + 2 * B) * μ) + (B + x / 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e := Real.sq_sqrt (show 0 ≤ (2 * x + 2 * B) * μ by positivity)
    have e' := Real.sqrt_nonneg ((2 * x + 2 * B) * μ)
    have : 0 ≤ √((2 * x + 2 * B) * μ) * (B + x / 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right m3 hx, mul_nonneg hB hμ, sq_nonneg (B - x / 2)]
  have a1 := (abs_le.1 c1).1
  have a2 := (abs_le.1 c2).2
  rw [abs_le]
  constructor <;> linarith

/-- The unit square in light-cone coordinates `u = t - x`, `v = t + x`: a causal diamond of
two-dimensional Minkowski space. The product order is the causal order. -/
abbrev Square := {p : ℝ × ℝ // (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1)}

theorem sqrt_superadd {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(a * b) + √(c * d) ≤ √((a + c) * (b + d)) := by
  apply Real.le_sqrt_of_sq_le
  have e1 := Real.sq_sqrt (mul_nonneg ha hb)
  have e2 := Real.sq_sqrt (mul_nonneg hc hd)
  have e3 : √(a * b) * √(c * d) = √(a * d) * √(c * b) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have e4 := Real.sq_sqrt (mul_nonneg ha hd)
  have e5 := Real.sq_sqrt (mul_nonneg hc hb)
  nlinarith [sq_nonneg (√(a * d) - √(c * b))]

/-- flat proper time -/
noncomputable def flatτ (p q : Square) : ℝ :=
  if p ≤ q then √((q.1.1 - p.1.1) * (q.1.2 - p.1.2)) else 0

/-- flat interval area: half the product of the light-cone sides -/
noncomputable def flatV (p q : Square) : ℝ :=
  if p ≤ q then (q.1.1 - p.1.1) * (q.1.2 - p.1.2) / 2 else 0

theorem sq_le {p q : Square} : p ≤ q ↔ p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2 := Iff.rfl

noncomputable def flatRegion : Region Square 2 (1 / 2) 1 1 0 where
  τ := flatτ
  V := flatV
  t := fun p => (p.1.1 + p.1.2) / 2
  two_le_d := le_rfl
  c_pos := by norm_num
  r₀_pos := by norm_num
  r₀_le_H := le_rfl
  K_nonneg := le_rfl
  K_small := by norm_num
  τ_nonneg := fun p q => by unfold flatτ; split_ifs <;> positivity
  τ_eq_zero := fun p q h => by simp [flatτ, h]
  V_nonneg := fun p q => by
    unfold flatV
    split_ifs with h
    · have := sq_le.1 h
      have h1 := sub_nonneg.2 this.1
      have h2 := sub_nonneg.2 this.2
      positivity
    · exact le_rfl
  t_mono := fun p q h => by have := sq_le.1 h; linarith [this.1, this.2]
  rev_triangle := fun p q r h1 h2 => by
    have a := sq_le.1 h1
    have b := sq_le.1 h2
    simp only [flatτ, h1, h2, h1.trans h2, ite_true]
    have := sqrt_superadd (sub_nonneg.2 a.1) (sub_nonneg.2 a.2) (sub_nonneg.2 b.1)
      (sub_nonneg.2 b.2)
    refine this.trans (le_of_eq ?_)
    congr 1; ring
  G1 := fun p q => by
    obtain ⟨p, ⟨p1, p2⟩, p3, p4⟩ := p
    obtain ⟨q, ⟨q1, q2⟩, q3, q4⟩ := q
    rw [abs_le]; dsimp only; constructor <;> linarith
  G2 := fun p q h _ => by
    have a := sq_le.1 h
    simp only [flatτ, flatV, h, ite_true]
    rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.2 a.1) (sub_nonneg.2 a.2))]
    rw [show ∀ y : ℝ, y / 2 - 1 / 2 * y = 0 by intro y; ring]
    simp
  maximizer := fun p q h hT => by
    have a := sq_le.1 h
    set T := flatτ p q with hTdef
    have hTe : T = √((q.1.1 - p.1.1) * (q.1.2 - p.1.2)) := by simp [hTdef, flatτ, h]
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := p.2
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := q.2
    have A := sub_nonneg.2 a.1
    have B := sub_nonneg.2 a.2
    -- straight segment, clamped to stay in the square for all parameters
    let k : ℝ → ℝ := fun x => max 0 (min 1 (x / T))
    have k0 : ∀ x, 0 ≤ k x := fun x => le_max_left _ _
    have k1 : ∀ x, k x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
    have kin : ∀ x, 0 ≤ x → x ≤ T → k x = x / T := fun x h0 h1 => by
      have e1 : x / T ≤ 1 := (div_le_one hT).2 h1
      have e2 : 0 ≤ x / T := div_nonneg h0 hT.le
      simp only [k, min_eq_right e1, max_eq_right e2]
    refine ⟨fun x => ⟨(p.1.1 + k x * (q.1.1 - p.1.1), p.1.2 + k x * (q.1.2 - p.1.2)),
      ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have := mul_nonneg (k0 x) A; dsimp only; linarith
    · have := mul_le_mul_of_nonneg_right (k1 x) A; dsimp only; linarith
    · have := mul_nonneg (k0 x) B; dsimp only; linarith
    · have := mul_le_mul_of_nonneg_right (k1 x) B; dsimp only; linarith
    · apply Subtype.ext
      have : k 0 = 0 := by rw [kin 0 le_rfl hT.le, zero_div]
      simp [this]
    · apply Subtype.ext
      have : k T = 1 := by rw [kin T hT.le le_rfl, div_self hT.ne']
      simp [this]
    · intro x y hx hxy hy
      have ex := kin x hx (hxy.trans hy)
      have ey := kin y (hx.trans hxy) hy
      have hk : k x ≤ k y := by rw [ex, ey]; gcongr
      have hle : (⟨(p.1.1 + k x * (q.1.1 - p.1.1), p.1.2 + k x * (q.1.2 - p.1.2)), by
            have h1 := mul_nonneg (k0 x) A
            have h2 := mul_le_mul_of_nonneg_right (k1 x) A
            have h3 := mul_nonneg (k0 x) B
            have h4 := mul_le_mul_of_nonneg_right (k1 x) B
            dsimp only
            exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩ : Square) ≤
          ⟨(p.1.1 + k y * (q.1.1 - p.1.1), p.1.2 + k y * (q.1.2 - p.1.2)), by
            have h1 := mul_nonneg (k0 y) A
            have h2 := mul_le_mul_of_nonneg_right (k1 y) A
            have h3 := mul_nonneg (k0 y) B
            have h4 := mul_le_mul_of_nonneg_right (k1 y) B
            dsimp only
            exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩ := by
        rw [sq_le]
        have h1 := mul_le_mul_of_nonneg_right hk A
        have h2 := mul_le_mul_of_nonneg_right hk B
        dsimp only
        constructor <;> linarith
      refine ⟨hle, ?_⟩
      simp only [flatτ, hle, ite_true]
      rw [show (p.1.1 + k y * (q.1.1 - p.1.1) - (p.1.1 + k x * (q.1.1 - p.1.1))) *
          (p.1.2 + k y * (q.1.2 - p.1.2) - (p.1.2 + k x * (q.1.2 - p.1.2)))
          = (k y - k x) ^ 2 * ((q.1.1 - p.1.1) * (q.1.2 - p.1.2)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.2 hk), ← hTe, ex, ey]
      field_simp

end CausalSet
