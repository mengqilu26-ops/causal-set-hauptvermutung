import CausalSet.Main

/-! # The dimension is determined (Proposition 10 in version 3 of the paper) -/

open Finset
open scoped Classical

namespace CausalSet

theorem eps_count {x : ℝ} (hx : 4000000 ≤ x) : √x + 1 ≤ x / 1000 := by
  have : √x ≤ x / 2000 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- Equal counts turn a volume ratio in `X₁` into nearly the same ratio in `X₂`. -/
theorem count_ratio {a at' b bt N Nt κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1)
    (ha : 5000000 ≤ a) (hat : 5000000 ≤ at') (hbt0 : 0 ≤ bt)
    (hr : κ * at' ≤ a)
    (h1 : |N - a| ≤ √a + 1) (h2 : |N - b| ≤ √b + 1)
    (h3 : |Nt - at'| ≤ √at' + 1) (h4 : |Nt - bt| ≤ √bt + 1) :
    4000000 ≤ b ∧ 45 / 46 * κ * bt ≤ b := by
  have h1' := (abs_le.1 h1).1
  have h2' := (abs_le.1 h2).2
  have h3' := (abs_le.1 h3).2
  have h4' := (abs_le.1 h4).1
  have e1 := eps_count (x := a) (by linarith)
  have e3 := eps_count (x := at') (by linarith)
  have hb : 4000000 ≤ b := by
    by_contra hlt
    push Not at hlt
    have : √b ≤ 2000 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  refine ⟨hb, ?_⟩
  have e2 := eps_count hb
  rcases le_or_gt 4000000 bt with hbt | hbt
  · have e4 := eps_count hbt
    have h5 : 999 * bt ≤ 1001 * at' := by linarith
    have h6 : κ * (999 * bt) ≤ κ * (1001 * at') := by gcongr
    nlinarith
  · have : κ * bt ≤ 1 * bt := by gcongr
    nlinarith

variable {C X₁ X₂ : Type*} [Fintype C] [PartialOrder C] [Preorder X₁] [Preorder X₂]
variable {d₁ d₂ : ℕ} {c₁ c₂ H r₀ K ρ Λ s : ℝ}

set_option maxHeartbeats 2000000 in
/-- The comparison on one good step. -/
theorem dim_step (R₁ : Region X₁ d₁ c₁ H r₀ K) (R₂ : Region X₂ d₂ c₂ H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) (hs : 0 < s) (hsd : c₁ * ρ * s ^ d₁ = 6 * Λ)
    {ℓ : ℝ} (hℓ : 2000000 * d₁ * s ≤ ℓ) {u z w : C} (huz : u ≤ z) (hzw : z ≤ w)
    (hr1 : R₁.t (f₁ w) - R₁.t (f₁ u) ≤ r₀ / 4) (hr2 : R₂.t (f₂ w) - R₂.t (f₂ u) ≤ r₀ / 4)
    (hτ1 : ℓ / 2 - 2 * s ≤ R₁.τ (f₁ u) (f₁ z)) (hτ2 : ℓ / 2 - 2 * s ≤ R₁.τ (f₁ z) (f₁ w))
    (hτ : R₁.τ (f₁ u) (f₁ w) ≤ ℓ) : d₂ ≤ d₁ := by
  have huw := huz.trans hzw
  have hr₀ := R₁.r₀_pos
  have hd2 : (2:ℝ) ≤ d₁ := by exact_mod_cast R₁.two_le_d
  have hc₁ := R₁.c_pos
  have hc₂ := R₂.c_pos
  have hKs : K * (r₀ / 4) ^ 2 ≤ 1 / 32 := by
    have := R₁.K_small
    nlinarith
  have hℓs : 4000000 * s ≤ ℓ := by nlinarith
  have hℓ0 : 0 < ℓ := by linarith
  -- monotonicity facts
  have o1 := (h₁.order _ _).2 huz
  have o2 := (h₁.order _ _).2 hzw
  have o3 := (h₁.order _ _).2 huw
  have q1 := (h₂.order _ _).2 huz
  have q2 := (h₂.order _ _).2 hzw
  have q3 := (h₂.order _ _).2 huw
  set P := ρ * c₁ * ℓ ^ d₁ / Λ with hP
  have hP0 : 0 < P := by positivity
  have hPs : P = 6 * (ℓ / s) ^ d₁ := by
    have : Λ = c₁ * ρ * s ^ d₁ / 6 := by linarith
    rw [hP, this, div_pow]; field_simp
  set κ : ℝ := 23 / 25 * (1 / 2) ^ d₁ with hκ
  have h2d : (0:ℝ) < (1 / 2) ^ d₁ := by positivity
  have h2d1 : ((1:ℝ) / 2) ^ d₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- lower bound for volumes in X₁
  have low : ∀ x y : C, x ≤ y → R₁.t (f₁ y) - R₁.t (f₁ x) ≤ r₀ / 4 →
      ℓ / 2 - 2 * s ≤ R₁.τ (f₁ x) (f₁ y) →
      31 / 32 * (49 / 50) * ((1 / 2) ^ d₁ * P) ≤ ρ * R₁.V (f₁ x) (f₁ y) / Λ := by
    intro x y hxy hh hT
    have hv := R₁.vol_lower ((h₁.order _ _).2 hxy) hh (by linarith)
    have hb : (49:ℝ) / 50 ≤ (1 - 4 * s / ℓ) ^ d₁ := by
      have h5 : (d₁:ℝ) * (4 * s / ℓ) ≤ 1 / 50 := by
        rw [mul_div_assoc', div_le_iff₀ hℓ0]; nlinarith
      have h6 : 4 * s / ℓ ≤ 1 := by rw [div_le_one hℓ0]; linarith
      have := one_add_mul_le_pow (a := -(4 * s / ℓ)) (by linarith) d₁
      have e : (1 + -(4 * s / ℓ)) = 1 - 4 * s / ℓ := by ring
      rw [e] at this
      linarith
    have hfac : (1 / 2) ^ d₁ * ℓ ^ d₁ * (49 / 50) ≤ R₁.τ (f₁ x) (f₁ y) ^ d₁ := by
      calc _ ≤ (1 / 2) ^ d₁ * ℓ ^ d₁ * (1 - 4 * s / ℓ) ^ d₁ := by gcongr
        _ = (ℓ / 2 - 2 * s) ^ d₁ := by
            rw [← mul_pow, ← mul_pow]; congr 1; field_simp; ring
        _ ≤ _ := pow_le_pow_left₀ (by linarith) hT _
    have h31 : (31:ℝ) / 32 ≤ 1 - K * (r₀ / 4) ^ 2 := by linarith
    have hT0 := R₁.τ_nonneg (f₁ x) (f₁ y)
    have hc0 : 0 ≤ c₁ * R₁.τ (f₁ x) (f₁ y) ^ d₁ := by positivity
    have : c₁ * ((1 / 2) ^ d₁ * ℓ ^ d₁ * (49 / 50)) * (31 / 32) ≤ R₁.V (f₁ x) (f₁ y) :=
      le_trans (by gcongr) hv
    calc _ = ρ * (c₁ * ((1 / 2) ^ d₁ * ℓ ^ d₁ * (49 / 50)) * (31 / 32)) / Λ := by
          rw [hP]; ring
      _ ≤ _ := by gcongr
  -- the volumes are large multiples of `Λ/ρ`
  have hbig : 12000000 ≤ (1 / 2) ^ d₁ * P := by
    have e : (1 / 2) ^ d₁ * P = 6 * (ℓ / s / 2) ^ d₁ := by
      rw [hPs, div_pow (ℓ / s), div_pow 1, one_pow]; ring
    have h5 : 2000000 ≤ ℓ / s / 2 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ hs]; linarith
    have h6 := le_self_pow₀ (a := ℓ / s / 2) (by linarith) (n := d₁)
      (by have := R₁.two_le_d; omega)
    rw [e]; linarith
  have hup : ρ * R₁.V (f₁ u) (f₁ w) / Λ ≤ 33 / 32 * P := by
    have hv := R₁.vol_upper o3 hr1 (by linarith)
    have h5 := pow_le_pow_left₀ (R₁.τ_nonneg _ _) hτ d₁
    have h33 : 1 + K * (r₀ / 4) ^ 2 ≤ 33 / 32 := by linarith
    have hK := R₁.K_nonneg
    have : R₁.V (f₁ u) (f₁ w) ≤ c₁ * ℓ ^ d₁ * (33 / 32) := hv.trans (by gcongr)
    calc _ ≤ ρ * (c₁ * ℓ ^ d₁ * (33 / 32)) / Λ := by gcongr
      _ = _ := by rw [hP]; ring
  have hh1 : R₁.t (f₁ z) - R₁.t (f₁ u) ≤ r₀ / 4 := by linarith [R₁.t_mono _ _ o2]
  have hh2 : R₁.t (f₁ w) - R₁.t (f₁ z) ≤ r₀ / 4 := by linarith [R₁.t_mono _ _ o1]
  have l1 := low u z huz hh1 hτ1
  have l2 := low z w hzw hh2 hτ2
  have l3 := low u w huw hr1 (hτ1.trans (R₁.τ_mono le_rfl o1 o2))
  have nonneg2 : ∀ x y, 0 ≤ ρ * R₂.V x y / Λ := fun x y => by
    have := R₂.V_nonneg x y
    positivity
  -- transfer of the ratio for either half
  have ratio : ∀ x y : C, x ≤ y →
      31 / 32 * (49 / 50) * ((1 / 2) ^ d₁ * P) ≤ ρ * R₁.V (f₁ x) (f₁ y) / Λ →
      4000000 ≤ ρ * R₂.V (f₂ x) (f₂ y) / Λ ∧
      45 / 46 * κ * (ρ * R₂.V (f₂ u) (f₂ w) / Λ) ≤ ρ * R₂.V (f₂ x) (f₂ y) / Λ := by
    intro x y hxy hl
    refine count_ratio (by positivity) (by rw [hκ]; linarith) (by linarith) (by linarith)
      (nonneg2 _ _) ?_ (h₁.count_units hΛ x y hxy) (h₂.count_units hΛ x y hxy)
      (h₁.count_units hΛ u w huw) (h₂.count_units hΛ u w huw)
    calc _ ≤ κ * (33 / 32 * P) := by gcongr
      _ ≤ 31 / 32 * (49 / 50) * ((1 / 2) ^ d₁ * P) := by rw [hκ]; nlinarith
      _ ≤ _ := hl
  -- the smaller half in X₂
  set T := R₂.τ (f₂ u) (f₂ w) with hT
  have hT0 : 0 ≤ T := R₂.τ_nonneg _ _
  set E := ρ * c₂ * T ^ d₂ / Λ with hE
  have hE0 : 0 ≤ E := by positivity
  have hhalf : ∃ x y : C, x ≤ y ∧
      31 / 32 * (49 / 50) * ((1 / 2) ^ d₁ * P) ≤ ρ * R₁.V (f₁ x) (f₁ y) / Λ ∧
      R₂.t (f₂ y) - R₂.t (f₂ x) ≤ r₀ / 4 ∧ R₂.τ (f₂ x) (f₂ y) ≤ T / 2 := by
    have htri := R₂.rev_triangle _ _ _ q1 q2
    rcases le_total (R₂.τ (f₂ u) (f₂ z)) (R₂.τ (f₂ z) (f₂ w)) with hle | hle
    · exact ⟨u, z, huz, l1, by linarith [R₂.t_mono _ _ q2], by linarith⟩
    · exact ⟨z, w, hzw, l2, by linarith [R₂.t_mono _ _ q1], by linarith⟩
  obtain ⟨x, y, hxy, hl, hth, hTh⟩ := hhalf
  obtain ⟨hpos, hrat⟩ := ratio x y hxy hl
  have hsmall : ρ * R₂.V (f₂ x) (f₂ y) / Λ ≤ 33 / 32 * ((1 / 2) ^ d₂ * E) := by
    have hv := R₂.vol_upper ((h₂.order _ _).2 hxy) hth (by linarith)
    have h5 := pow_le_pow_left₀ (R₂.τ_nonneg _ _) hTh d₂
    have h33 : 1 + K * (r₀ / 4) ^ 2 ≤ 33 / 32 := by linarith
    have hK := R₁.K_nonneg
    have : R₂.V (f₂ x) (f₂ y) ≤ c₂ * (T / 2) ^ d₂ * (33 / 32) := hv.trans (by gcongr)
    calc _ ≤ ρ * (c₂ * (T / 2) ^ d₂ * (33 / 32)) / Λ := by gcongr
      _ = _ := by rw [hE, show T / 2 = 1 / 2 * T by ring, mul_pow]; ring
  have hlarge : 31 / 32 * E ≤ ρ * R₂.V (f₂ u) (f₂ w) / Λ := by
    have hv := R₂.vol_lower q3 hr2 (by linarith)
    have h31 : (31:ℝ) / 32 ≤ 1 - K * (r₀ / 4) ^ 2 := by linarith
    have : c₂ * T ^ d₂ * (31 / 32) ≤ R₂.V (f₂ u) (f₂ w) := le_trans (by gcongr) hv
    calc _ = ρ * (c₂ * T ^ d₂ * (31 / 32)) / Λ := by rw [hE]; ring
      _ ≤ _ := by gcongr
  have hEpos : 0 < E := by
    rcases hE0.eq_or_lt with h | h
    · rw [← h] at hsmall; norm_num at hsmall; linarith
    · exact h
  -- `0.9 · 2^{-d₁} ≤ 1.07 · 2^{-d₂}`
  have hfin : 9 / 10 * (31 / 32) * (1 / 2) ^ d₁ ≤ 33 / 32 * ((1:ℝ) / 2) ^ d₂ := by
    have h5 : 45 / 46 * κ * (31 / 32 * E) ≤ 33 / 32 * ((1 / 2) ^ d₂ * E) :=
      (mul_le_mul_of_nonneg_left hlarge (by positivity)).trans (hrat.trans hsmall)
    refine le_of_mul_le_mul_right ?_ hEpos
    calc _ = 45 / 46 * κ * (31 / 32 * E) := by rw [hκ]; ring
      _ ≤ _ := h5
      _ = _ := by ring
  by_contra hlt
  push Not at hlt
  have h7 : ((1:ℝ) / 2) ^ d₂ ≤ (1 / 2) ^ (d₁ + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  rw [pow_succ] at h7
  linarith

set_option maxHeartbeats 2000000 in
/-- A long pair in `X₁` contains a step `u ≤ z ≤ w`, with `z` near the middle, whose height is at
most `r₀/4` in both regions. -/
theorem good_step (R₁ : Region X₁ d₁ c₁ H r₀ K) (R₂ : Region X₂ d₂ c₂ H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) (hs : 0 < s) (hsd : c₁ * ρ * s ^ d₁ = 6 * Λ)
    {M : ℝ} (hM : 4000000 ≤ M)
    (a b : C) (hlong : 9 * M * (H / r₀) * s ≤ R₁.τ (f₁ a) (f₁ b)) :
    ∃ (ℓ : ℝ) (u z w : C), M * s ≤ ℓ ∧ u ≤ z ∧ z ≤ w ∧
      R₁.t (f₁ w) - R₁.t (f₁ u) ≤ r₀ / 4 ∧ R₂.t (f₂ w) - R₂.t (f₂ u) ≤ r₀ / 4 ∧
      ℓ / 2 - 2 * s ≤ R₁.τ (f₁ u) (f₁ z) ∧ ℓ / 2 - 2 * s ≤ R₁.τ (f₁ z) (f₁ w) ∧
      R₁.τ (f₁ u) (f₁ w) ≤ ℓ := by
  have hr₀ := R₁.r₀_pos
  have hH := R₁.H_pos
  have hM0 : 0 < M := by linarith
  set θ := H / r₀ with hθdef
  have hθ1 : 1 ≤ θ := (one_le_div hr₀).2 R₁.r₀_le_H
  have hτ : 0 < R₁.τ (f₁ a) (f₁ b) := lt_of_lt_of_le (by positivity) hlong
  have hab1 : f₁ a ≤ f₁ b := by
    by_contra hn
    rw [R₁.τ_eq_zero _ _ hn] at hτ
    exact lt_irrefl _ hτ
  have hab : a ≤ b := (h₁.order a b).1 hab1
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := R₁.maximizer _ _ hab1 hτ
  set τ := R₁.τ (f₁ a) (f₁ b) with hτdef
  set n := ⌊8 * θ⌋₊ + 1 with hn
  have hn8 : 8 * θ < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one _
  have hn9 : (n:ℝ) ≤ 9 * θ := by
    have := Nat.floor_le (show 0 ≤ 8 * θ by linarith)
    rw [hn]; push_cast; linarith
  have hnpos : (0:ℝ) < n := by linarith
  set ℓ := τ / n with hℓdef
  have hnℓ : n * ℓ = τ := by rw [hℓdef]; field_simp
  have hℓ : M * s ≤ ℓ := by
    rw [hℓdef, le_div_iff₀ hnpos]
    calc _ ≤ M * s * (9 * θ) := by gcongr
      _ = 9 * M * θ * s := by ring
      _ ≤ _ := hlong
  have hℓs : 4000000 * s ≤ ℓ := by nlinarith
  have hℓ0 : 0 < ℓ := by linarith
  have hpos : ∀ i : ℕ, i < n → 0 ≤ (i:ℝ) * ℓ ∧ ((i:ℝ) + 1) * ℓ ≤ τ := by
    intro i hi
    have : (i:ℝ) + 1 ≤ n := by exact_mod_cast hi
    exact ⟨by positivity, by rw [← hnℓ]; gcongr⟩
  set r : ℕ → ℝ := fun i => R₁.t (γ (((i:ℝ) + 1) * ℓ)) - R₁.t (γ ((i:ℝ) * ℓ)) with hrdef
  have hr0 : ∀ i ∈ range n, 0 ≤ r i := by
    intro i hi
    obtain ⟨h1, h2⟩ := hpos i (mem_range.1 hi)
    exact R₁.height_nonneg (hγ _ _ h1 (by linarith) h2).1
  have hrsum : ∑ i ∈ range n, r i ≤ H := by
    have : ∑ i ∈ range n, r i = R₁.t (γ ((n:ℝ) * ℓ)) - R₁.t (γ (((0:ℕ):ℝ) * ℓ)) := by
      rw [← Finset.sum_range_sub (fun i : ℕ => R₁.t (γ ((i:ℝ) * ℓ)))]
      refine sum_congr rfl fun i _ => ?_
      simp only [hrdef]; push_cast; rfl
    rw [this]
    exact (le_abs_self _).trans (R₁.G1 _ _)
  set G1 := (range n).filter fun i => r i ≤ r₀ / 4 with hG1
  -- three shadowing elements on each 1-good step: near the start, the middle and the end
  have hex : ∀ i : ℕ, ∃ z : C × C × C, i ∈ G1 →
      (γ ((i:ℝ) * ℓ) ≤ f₁ z.1 ∧ f₁ z.1 ≤ γ ((i:ℝ) * ℓ + s)) ∧
      (γ ((i:ℝ) * ℓ + ℓ / 2 - s) ≤ f₁ z.2.1 ∧ f₁ z.2.1 ≤ γ ((i:ℝ) * ℓ + ℓ / 2 + s)) ∧
      (γ (((i:ℝ) + 1) * ℓ - s) ≤ f₁ z.2.2 ∧ f₁ z.2.2 ≤ γ (((i:ℝ) + 1) * ℓ)) := by
    intro i
    by_cases hi : i ∈ G1
    swap
    · exact ⟨(a, a, a), fun h => absurd h hi⟩
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 hi1)
    simp only [hrdef] at hi2
    have key : ∀ x y : ℝ, (i:ℝ) * ℓ ≤ x → x + s ≤ y → y ≤ ((i:ℝ) + 1) * ℓ →
        ∃ z, γ x ≤ f₁ z ∧ f₁ z ≤ γ y := by
      intro x y hx hxy hy
      have g1 := hγ _ x p1 hx (by linarith)
      have g2 := hγ x y (by linarith) (by linarith) (by linarith)
      have g3 := hγ y _ (by linarith) hy p2
      exact R₁.exists_element h₁ hρ hΛ hs hsd g2.1
        (by linarith [R₁.t_mono _ _ g1.1, R₁.t_mono _ _ g3.1]) (by rw [g2.2]; linarith)
    obtain ⟨u, hu⟩ := key ((i:ℝ) * ℓ) ((i:ℝ) * ℓ + s) (by linarith) (by linarith) (by linarith)
    obtain ⟨v, hv⟩ := key ((i:ℝ) * ℓ + ℓ / 2 - s) ((i:ℝ) * ℓ + ℓ / 2 + s)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨w, hw⟩ := key (((i:ℝ) + 1) * ℓ - s) (((i:ℝ) + 1) * ℓ)
      (by linarith) (by linarith) (by linarith)
    exact ⟨(u, v, w), fun _ => ⟨hu, hv, hw⟩⟩
  choose z hz using hex
  have hord : ∀ i ∈ G1, (z i).1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ (z i).2.2 := by
    intro i hi
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 (mem_filter.1 hi).1)
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hz i hi
    exact ⟨(h₁.order _ _).1
        (a2.trans ((hγ _ _ (by linarith) (by linarith) (by linarith)).1.trans b1)),
      (h₁.order _ _).1
        (b2.trans ((hγ _ _ (by linarith) (by linarith) (by linarith)).1.trans c1))⟩
  have hin : ∀ i ∈ G1, a ≤ (z i).1 ∧ (z i).1 ≤ (z i).2.2 ∧ (z i).2.2 ≤ b := by
    intro i hi
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 (mem_filter.1 hi).1)
    obtain ⟨⟨a1, a2⟩, _, ⟨c1, c2⟩⟩ := hz i hi
    refine ⟨(h₁.order _ _).1 ?_, (hord i hi).1.trans (hord i hi).2, (h₁.order _ _).1 ?_⟩
    · rw [← hγ0]
      exact (hγ 0 _ le_rfl p1 (by linarith)).1.trans a1
    · rw [← hγ1]
      exact c2.trans (hγ _ _ (by linarith) p2 le_rfl).1
  have hch : ∀ i ∈ G1, ∀ j ∈ G1, i < j → (z i).2.2 ≤ (z j).1 := by
    intro i hi j hj hij
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 (mem_filter.1 hi).1)
    obtain ⟨p1', p2'⟩ := hpos j (mem_range.1 (mem_filter.1 hj).1)
    have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    refine (h₁.order _ _).1 ((hz i hi).2.2.2.trans (le_trans ?_ (hz j hj).1.1))
    exact (hγ _ _ (by linarith) (by gcongr) (by linarith)).1
  set r' : ℕ → ℝ := fun i => R₂.t (f₂ (z i).2.2) - R₂.t (f₂ (z i).1) with hr'def
  have hr'0 : ∀ i ∈ G1, 0 ≤ r' i :=
    fun i hi => R₂.height_nonneg ((h₂.order _ _).2 (hin i hi).2.1)
  have hr'sum : ∑ i ∈ G1, r' i ≤ H :=
    (chain_sum (fun p q => R₂.t q - R₂.t p) (fun p q h => R₂.height_nonneg h)
      (fun p q r _ _ => by linarith) (fun i => f₂ (z i).1) (fun i => f₂ (z i).2.2)
      (f₂ a) G1 (f₂ b) ((h₂.order a b).2 hab)
      (fun i hi => ⟨(h₂.order _ _).2 (hin i hi).1, (h₂.order _ _).2 (hin i hi).2.1,
        (h₂.order _ _).2 (hin i hi).2.2⟩)
      (fun i hi j hj hij => (h₂.order _ _).2 (hch i hi j hj hij))).trans
      ((le_abs_self _).trans (R₂.G1 _ _))
  -- some step is good in both senses
  have hgood : ∃ i ∈ G1, r' i ≤ r₀ / 4 := by
    by_contra hne
    push Not at hne
    have hbad1 := card_bad (show 0 < r₀ / 4 by linarith) hr0 hrsum
    have hbad2 := card_bad (show 0 < r₀ / 4 by linarith) hr'0 hr'sum
    have hall : (G1.filter fun i => ¬ r' i ≤ r₀ / 4) = G1 :=
      filter_true_of_mem fun i hi => not_le.2 (hne i hi)
    rw [hall] at hbad2
    have e1 := card_filter_add_card_filter_not (s := range n) (fun i => r i ≤ r₀ / 4)
    rw [card_range] at e1
    have e1' : ((G1.card : ℕ) : ℝ) + ((range n).filter fun i => ¬ r i ≤ r₀ / 4).card = n := by
      exact_mod_cast e1
    have e4 : H / (r₀ / 4) = 4 * θ := by rw [hθdef]; field_simp
    rw [e4] at hbad1 hbad2
    linarith
  obtain ⟨i, hi, hi2⟩ := hgood
  obtain ⟨hin', hri⟩ := mem_filter.1 hi
  obtain ⟨p1, p2⟩ := hpos i (mem_range.1 hin')
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hz i hi
  have m1 := hγ ((i:ℝ) * ℓ + s) ((i:ℝ) * ℓ + ℓ / 2 - s) (by linarith) (by linarith) (by linarith)
  have m2 := hγ ((i:ℝ) * ℓ + ℓ / 2 + s) (((i:ℝ) + 1) * ℓ - s) (by linarith) (by linarith)
    (by linarith)
  have m3 := hγ ((i:ℝ) * ℓ) (((i:ℝ) + 1) * ℓ) p1 (by linarith) p2
  have t1 := R₁.τ_mono a2 m1.1 b1
  have t2 := R₁.τ_mono b2 m2.1 c1
  have t3 := R₁.τ_mono a1 ((h₁.order _ _).2 (hin i hi).2.1) c2
  rw [m1.2] at t1
  rw [m2.2] at t2
  rw [m3.2] at t3
  refine ⟨ℓ, (z i).1, (z i).2.1, (z i).2.2, hℓ, (hord i hi).1, (hord i hi).2, ?_, hi2,
    by linarith, by linarith, by linarith⟩
  simp only [hrdef] at hri
  linarith [R₁.t_mono _ _ a1, R₁.t_mono _ _ c2]

/-- The converse step: a small interval with very many elements is long in `X₂` too, and the
midpoint argument applies to it with the roles exchanged. -/
theorem dim_step_converse (R₁ : Region X₁ d₁ c₁ H r₀ K) (R₂ : Region X₂ d₂ c₂ H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hsd₁ : c₁ * ρ * s₁ ^ d₁ = 6 * Λ)
    (hs₂ : 0 < s₂) (hsd₂ : c₂ * ρ * s₂ ^ d₂ = 6 * Λ)
    {m : ℝ} (hm1 : 4000000 ≤ m) (hm2 : 6 * (2000000 * (d₂:ℝ)) ^ d₂ ≤ m) {u w : C} (huw : u ≤ w)
    (hr1 : R₁.t (f₁ w) - R₁.t (f₁ u) ≤ r₀ / 4) (hr2 : R₂.t (f₂ w) - R₂.t (f₂ u) ≤ r₀ / 4)
    (hτ : m / 4 * s₁ ≤ R₁.τ (f₁ u) (f₁ w)) : d₁ ≤ d₂ := by
  have hr₀ := R₁.r₀_pos
  have hc₁ := R₁.c_pos
  have hc₂ := R₂.c_pos
  have hK := R₁.K_nonneg
  have hd2 : (2:ℝ) ≤ d₂ := by exact_mod_cast R₂.two_le_d
  have hKs : K * (r₀ / 4) ^ 2 ≤ 1 / 32 := by
    have := R₁.K_small
    nlinarith
  have o := (h₁.order _ _).2 huw
  have q := (h₂.order _ _).2 huw
  have hm4 : 1 ≤ m / 4 := by linarith
  -- many elements
  have ha : 31 / 32 * 6 * (m / 4) ≤ ρ * R₁.V (f₁ u) (f₁ w) / Λ := by
    have hv := R₁.vol_lower o hr1 (by linarith)
    have h31 : (31:ℝ) / 32 ≤ 1 - K * (r₀ / 4) ^ 2 := by linarith
    have hT := pow_le_pow_left₀ (by positivity) hτ d₁
    have hT0 := R₁.τ_nonneg (f₁ u) (f₁ w)
    have hc0 : 0 ≤ c₁ * R₁.τ (f₁ u) (f₁ w) ^ d₁ := by positivity
    have h5 : c₁ * (m / 4 * s₁) ^ d₁ * (31 / 32) ≤ R₁.V (f₁ u) (f₁ w) :=
      le_trans (by gcongr) hv
    have h6 := le_self_pow₀ (a := m / 4) hm4 (n := d₁) (by have := R₁.two_le_d; omega)
    rw [le_div_iff₀ hΛ]
    calc _ ≤ 31 / 32 * 6 * (m / 4) ^ d₁ * Λ := by gcongr
      _ = 31 / 32 * (m / 4) ^ d₁ * (6 * Λ) := by ring
      _ = ρ * (c₁ * (m / 4 * s₁) ^ d₁ * (31 / 32)) := by rw [← hsd₁, mul_pow]; ring
      _ ≤ _ := by gcongr
  -- hence a large volume in `X₂`
  have hb0 : 0 ≤ ρ * R₂.V (f₂ u) (f₂ w) / Λ := by
    have := R₂.V_nonneg (f₂ u) (f₂ w)
    positivity
  have hcount := count_ratio (κ := 1) zero_le_one le_rfl (by linarith) (by linarith) hb0
    (one_mul _).le (h₁.count_units hΛ u w huw) (h₂.count_units hΛ u w huw)
    (h₁.count_units hΛ u w huw) (h₂.count_units hΛ u w huw)
  have hb : 11 / 10 * m < ρ * R₂.V (f₂ u) (f₂ w) / Λ := by
    have h1 := (abs_le.1 (h₁.count_units hΛ u w huw)).1
    have h2 := (abs_le.1 (h₂.count_units hΛ u w huw)).2
    have e1 := eps_count (x := ρ * R₁.V (f₁ u) (f₁ w) / Λ) (by linarith)
    have e2 := eps_count hcount.1
    linarith
  -- hence a large proper time in `X₂`
  set T := R₂.τ (f₂ u) (f₂ w) with hTdef
  have hT0 : 0 ≤ T := R₂.τ_nonneg _ _
  have hTlong : 2000000 * d₂ * s₂ ≤ T := by
    by_contra hlt
    push Not at hlt
    have hv := R₂.vol_upper q hr2 (by linarith)
    have h33 : 1 + K * (r₀ / 4) ^ 2 ≤ 33 / 32 := by linarith
    have hT := pow_le_pow_left₀ hT0 hlt.le d₂
    have h5 : R₂.V (f₂ u) (f₂ w) ≤ c₂ * (2000000 * d₂ * s₂) ^ d₂ * (33 / 32) :=
      hv.trans (by gcongr)
    have h6 : ρ * R₂.V (f₂ u) (f₂ w) / Λ ≤ 33 / 32 * (6 * (2000000 * (d₂:ℝ)) ^ d₂) := by
      rw [div_le_iff₀ hΛ]
      calc _ ≤ ρ * (c₂ * (2000000 * d₂ * s₂) ^ d₂ * (33 / 32)) := by gcongr
        _ = 33 / 32 * (2000000 * (d₂:ℝ)) ^ d₂ * (c₂ * ρ * s₂ ^ d₂) := by rw [mul_pow]; ring
        _ = _ := by rw [hsd₂]; ring
    linarith
  -- an element near the middle of the interval in `X₂`
  have hTs : 4000000 * s₂ ≤ T := by nlinarith
  have hTpos : 0 < T := by linarith
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := R₂.maximizer _ _ q hTpos
  rw [← hTdef] at hγ1 hγ
  have g1 := hγ 0 (T / 2 - s₂) le_rfl (by linarith) (by linarith)
  have g2 := hγ (T / 2 - s₂) (T / 2 + s₂) (by linarith) (by linarith) (by linarith)
  have g3 := hγ (T / 2 + s₂) T (by linarith) (by linarith) le_rfl
  rw [hγ0] at g1
  rw [hγ1] at g3
  obtain ⟨z, hz1, hz2⟩ := R₂.exists_element h₂ hρ hΛ hs₂ hsd₂ g2.1
    (by linarith [R₂.t_mono _ _ g1.1, R₂.t_mono _ _ g3.1]) (by rw [g2.2]; linarith)
  have t1 := R₂.τ_mono le_rfl g1.1 hz1
  have t2 := R₂.τ_mono hz2 g3.1 le_rfl
  rw [g1.2] at t1
  rw [g3.2] at t2
  exact dim_step R₂ R₁ h₂ h₁ hρ hΛ hs₂ hsd₂ hTlong ((h₂.order _ _).1 (g1.1.trans hz1))
    ((h₂.order _ _).1 (hz2.trans g3.1)) hr2 hr1 (by linarith) (by linarith) le_rfl

/-- An explicit admissible constant for the dimension proposition. -/
noncomputable def dimConst (d₁ d₂ : ℕ) : ℝ :=
  9 * (2000000 * d₁ + 2000000 * d₂ + 6 * (2000000 * (d₁:ℝ)) ^ d₁ + 6 * (2000000 * (d₂:ℝ)) ^ d₂)

theorem dimConst_comm (d₁ d₂ : ℕ) : dimConst d₁ d₂ = dimConst d₂ d₁ := by
  unfold dimConst; ring

theorem dimension_eq_of_long (R₁ : Region X₁ d₁ c₁ H r₀ K) (R₂ : Region X₂ d₂ c₂ H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂) (a b : C)
    (hlong : dimConst d₁ d₂ * (H / r₀) * sLen d₁ c₁ ρ Λ ≤ R₁.τ (f₁ a) (f₁ b)) : d₁ = d₂ := by
  have hd1 : (2:ℝ) ≤ d₁ := by exact_mod_cast R₁.two_le_d
  have hd2 : (2:ℝ) ≤ d₂ := by exact_mod_cast R₂.two_le_d
  have hs₁ := sLen_pos (d := d₁) R₁.c_pos hρ hΛ
  have hs₂ := sLen_pos (d := d₂) R₂.c_pos hρ hΛ
  have hsd₁ := sLen_pow (d := d₁) (by have := R₁.two_le_d; omega) R₁.c_pos hρ hΛ
  have hsd₂ := sLen_pow (d := d₂) (by have := R₂.two_le_d; omega) R₂.c_pos hρ hΛ
  set s₁ := sLen d₁ c₁ ρ Λ
  have p1 : 0 ≤ 6 * (2000000 * (d₁:ℝ)) ^ d₁ := by positivity
  have p2 : 0 ≤ 6 * (2000000 * (d₂:ℝ)) ^ d₂ := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 2000000 * (d₁:ℝ) + 2000000 * d₂ + 6 * (2000000 * (d₁:ℝ)) ^ d₁
    + 6 * (2000000 * (d₂:ℝ)) ^ d₂ := ⟨_, rfl⟩
  have hM4 : 4000000 ≤ M := by linarith
  have hlong' : 9 * M * (H / r₀) * s₁ ≤ R₁.τ (f₁ a) (f₁ b) := by
    rw [hM]; exact hlong
  obtain ⟨ℓ, u, z, w, hℓ, huz, hzw, hr1, hr2, t1, t2, t3⟩ :=
    good_step R₁ R₂ h₁ h₂ hρ hΛ hs₁ hsd₁ hM4 a b hlong'
  have hMd : 2000000 * d₁ * s₁ ≤ ℓ := by
    have : 2000000 * (d₁:ℝ) ≤ M := by linarith
    exact (mul_le_mul_of_nonneg_right this hs₁.le).trans hℓ
  have hMs : 4000000 * s₁ ≤ ℓ := (mul_le_mul_of_nonneg_right hM4 hs₁.le).trans hℓ
  apply le_antisymm
  · refine dim_step_converse R₁ R₂ h₁ h₂ hρ hΛ hs₁ hsd₁ hs₂ hsd₂ hM4 (by linarith)
      (huz.trans hzw) hr1 hr2 ?_
    have := R₁.τ_mono le_rfl ((h₁.order _ _).2 huz) ((h₁.order _ _).2 hzw)
    linarith
  · exact dim_step R₁ R₂ h₁ h₂ hρ hΛ hs₁ hsd₁ hMd huz hzw hr1 hr2 t1 t2 t3

/-- **The dimension proposition** (Proposition 10 in version 3 of the paper), conditional on the
hypotheses in `Region`: one long pair in either region is enough. -/
theorem dimension_eq (R₁ : Region X₁ d₁ c₁ H r₀ K) (R₂ : Region X₂ d₂ c₂ H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (hρ : 0 < ρ) (hΛ : 1 ≤ Λ)
    (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂) (a b : C)
    (hl : dimConst d₁ d₂ * (H / r₀) * sLen d₁ c₁ ρ Λ ≤ R₁.τ (f₁ a) (f₁ b) ∨
      dimConst d₁ d₂ * (H / r₀) * sLen d₂ c₂ ρ Λ ≤ R₂.τ (f₂ a) (f₂ b)) :
    d₁ = d₂ := by
  have hΛ0 : 0 < Λ := by linarith
  rcases hl with h | h
  · exact dimension_eq_of_long R₁ R₂ hρ hΛ0 h₁ h₂ a b h
  · rw [dimConst_comm] at h
    exact (dimension_eq_of_long R₂ R₁ hρ hΛ0 h₂ h₁ a b h).symm

end CausalSet
