import CausalSet.Region

/-! # Theorem 3 (finite-density Hauptvermutung), following Section 2 of the paper -/

open Finset
open scoped Classical

namespace CausalSet

/-- *Transfer*: equal counts give nearly equal volumes. Units of `Λ/ρ`; `x = ℓ/s`. -/
theorem transfer {a b N x : ℝ} (hx : 0 < x) (ha1 : 1 ≤ a)
    (ha : 3 * (x / 2) ^ 2 ≤ a)
    (h1 : |N - a| ≤ √a + 1) (h2 : |N - b| ≤ √b + 1) : a * (1 - 5 / x) ≤ b := by
  have h1' := (abs_le.1 h1).1
  have h2' := (abs_le.1 h2).2
  have hsa : √a ^ 2 = a := Real.sq_sqrt (by linarith)
  have hsa1 : 1 ≤ √a := Real.one_le_sqrt.2 ha1
  have hxs : 4 * x ≤ 5 * √a := by
    have : 4 / 5 * x ≤ √a := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have key : 4 * √a ≤ a * (5 / x) := by
    rw [mul_div_assoc', le_div_iff₀ hx]
    nlinarith
  rcases le_total b a with hba | hab
  · have : √b ≤ √a := Real.sqrt_le_sqrt hba
    nlinarith
  · have : 0 ≤ a * (5 / x) := by positivity
    nlinarith

/-- *Proper time in X₂*: from volume back to proper time, without taking `d`-th roots. -/
theorem root_step {T L u v w c : ℝ} {d : ℕ} (hd : 1 ≤ d) (hc : 0 < c) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : c * L ^ d * (1 - u) * (1 - w) ≤ c * T ^ d * (1 + v)) :
    L * (1 - u - w - v) ≤ T := by
  by_cases hy : 1 - u - w - v ≤ 0
  · nlinarith
  push Not at hy
  set y := 1 - u - w - v with hydef
  have hyd : y ^ d ≤ y := pow_le_of_le_one hy.le (by linarith) (by omega)
  have hfac : y * (1 + v) ≤ (1 - u) * (1 - w) := by
    rw [hydef]; nlinarith [mul_nonneg hu hw, mul_nonneg hv (add_nonneg (add_nonneg hu hw) hv)]
  have hLd : 0 ≤ L ^ d := pow_nonneg hL d
  have : (L * y) ^ d * (1 + v) ≤ T ^ d * (1 + v) := by
    have h3 : L ^ d * (y ^ d * (1 + v)) ≤ L ^ d * ((1 - u) * (1 - w)) := by
      apply mul_le_mul_of_nonneg_left _ hLd
      exact le_trans (mul_le_mul_of_nonneg_right hyd (by linarith)) hfac
    have h4 : c * (L ^ d * ((1 - u) * (1 - w))) ≤ c * (T ^ d * (1 + v)) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hc
    rw [mul_pow]; linarith
  have h6 : (L * y) ^ d ≤ T ^ d := le_of_mul_le_mul_right this (by linarith)
  exact le_of_pow_le_pow_left₀ (by omega) hT h6

variable {C X₁ X₂ : Type*} [Fintype C] [PartialOrder C] [Preorder X₁] [Preorder X₂]
variable {d : ℕ} {c H r₀ K ρ Λ s : ℝ}

/-- One mesoscopic step: the bound `τ₂ ≥ ℓ - 7s - Kℓ(r² + r'²)`. -/
theorem step_bound (R₁ : Region X₁ d c H r₀ K) (R₂ : Region X₂ d c H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) (hs : 0 < s) (hsd : c * ρ * s ^ d = 6 * Λ)
    {ℓ r r' : ℝ} (hℓ : 4 * s ≤ ℓ) {a b : C} (hab : a ≤ b)
    (hr : R₁.t (f₁ b) - R₁.t (f₁ a) ≤ r) (hr0 : r ≤ r₀)
    (hr' : R₂.t (f₂ b) - R₂.t (f₂ a) ≤ r') (hr0' : r' ≤ r₀)
    (hτ : ℓ - 2 * s ≤ R₁.τ (f₁ a) (f₁ b)) :
    ℓ - 7 * s - K * ℓ * (r ^ 2 + r' ^ 2) ≤ R₂.τ (f₂ a) (f₂ b) := by
  have hab1 := (h₁.order a b).2 hab
  have hab2 := (h₂.order a b).2 hab
  have hc := R₁.c_pos
  have hK := R₁.K_nonneg
  have hd := R₁.two_le_d
  have hrn : 0 ≤ r := (R₁.height_nonneg hab1).trans hr
  have hℓ0 : 0 < ℓ := by linarith
  have hKr := R₁.K_small' hrn hr0
  have hv1 := R₁.vol_lower hab1 hr hr0
  have hv2 := R₂.vol_upper hab2 hr' hr0'
  have hpow : (ℓ - 2 * s) ^ d ≤ R₁.τ (f₁ a) (f₁ b) ^ d :=
    pow_le_pow_left₀ (by linarith) hτ d
  have hV1 : c * (ℓ - 2 * s) ^ d * (1 - K * r ^ 2) ≤ R₁.V (f₁ a) (f₁ b) := by
    refine le_trans ?_ hv1
    have : 0 ≤ 1 - K * r ^ 2 := by linarith
    gcongr
  -- the volume in X₁ is a large multiple of `Λ/ρ`
  have hx : 0 < ℓ / s := by positivity
  have hx2 : 1 ≤ ℓ / s / 2 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hs]; linarith
  have ha : 3 * (ℓ / s / 2) ^ d ≤ ρ * R₁.V (f₁ a) (f₁ b) / Λ := by
    rw [le_div_iff₀ hΛ]
    have e : 3 * (ℓ / s / 2) ^ d * Λ = ρ * (c * (ℓ / 2) ^ d * (1 / 2)) := by
      have : Λ = c * ρ * s ^ d / 6 := by linarith
      rw [this, show ℓ / s / 2 = (ℓ / 2) / s by ring, div_pow (ℓ / 2) s]
      field_simp
      ring
    rw [e]
    have h12 : (1:ℝ) / 2 ≤ 1 - K * r ^ 2 := by linarith
    have hl2 : (ℓ / 2) ^ d ≤ (ℓ - 2 * s) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have hl0 : 0 ≤ ℓ - 2 * s := by linarith
    have : c * (ℓ / 2) ^ d * (1 / 2) ≤ c * (ℓ - 2 * s) ^ d * (1 - K * r ^ 2) := by gcongr
    exact mul_le_mul_of_nonneg_left (this.trans hV1) hρ.le
  have ha2 : 3 * (ℓ / s / 2) ^ 2 ≤ ρ * R₁.V (f₁ a) (f₁ b) / Λ := by
    have := pow_le_pow_right₀ hx2 hd
    linarith
  have ha1 : 1 ≤ ρ * R₁.V (f₁ a) (f₁ b) / Λ := by
    have := one_le_pow₀ (n := 2) hx2
    linarith
  have htr := transfer hx ha1 ha2 (h₁.count_units hΛ a b hab) (h₂.count_units hΛ a b hab)
  have hV : R₁.V (f₁ a) (f₁ b) * (1 - 5 * s / ℓ) ≤ R₂.V (f₂ a) (f₂ b) := by
    have e : 5 / (ℓ / s) = 5 * s / ℓ := by field_simp
    rw [e] at htr
    have h3 : ρ / Λ * (R₁.V (f₁ a) (f₁ b) * (1 - 5 * s / ℓ)) ≤ ρ / Λ * R₂.V (f₂ a) (f₂ b) := by
      calc _ = ρ * R₁.V (f₁ a) (f₁ b) / Λ * (1 - 5 * s / ℓ) := by ring
        _ ≤ _ := htr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hw : 0 ≤ 5 * s / ℓ := by positivity
  have hu : 0 ≤ K * r ^ 2 := by positivity
  have hv : 0 ≤ K * r' ^ 2 := by positivity
  have hL : 0 ≤ ℓ - 2 * s := by linarith
  have hT := R₂.τ_nonneg (f₂ a) (f₂ b)
  have hroot : (ℓ - 2 * s) * (1 - K * r ^ 2 - 5 * s / ℓ - K * r' ^ 2) ≤ R₂.τ (f₂ a) (f₂ b) := by
    by_cases hy : 1 - 5 * s / ℓ < 0
    · have : 1 - K * r ^ 2 - 5 * s / ℓ - K * r' ^ 2 ≤ 0 := by linarith
      nlinarith
    push Not at hy
    refine root_step (one_le_two.trans hd) hc hT hL hu hv hw ?_
    exact (mul_le_mul_of_nonneg_right hV1 hy).trans (hV.trans hv2)
  refine le_trans ?_ hroot
  have e : 5 * s / ℓ * ℓ = 5 * s := by field_simp
  have : 0 ≤ s * (K * r ^ 2 + 5 * s / ℓ + K * r' ^ 2) := by positivity
  nlinarith

set_option maxHeartbeats 2000000 in
/-- The one-sided bound, with `s` characterised by `c ρ s^d = 6 Λ`. -/
theorem one_sided (R₁ : Region X₁ d c H r₀ K) (R₂ : Region X₂ d c H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) (hs : 0 < s) (hsd : c * ρ * s ^ d = 6 * Λ)
    {D : ℝ} (hD : ∀ p q, R₁.τ p q ≤ D) (a b : C) :
    R₁.τ (f₁ a) (f₁ b) - 13 * √(H / r₀ * D * s) ≤ R₂.τ (f₂ a) (f₂ b) := by
  have hT2 := R₂.τ_nonneg (f₂ a) (f₂ b)
  have hsq0 := Real.sqrt_nonneg (H / r₀ * D * s)
  rcases (R₁.τ_nonneg (f₁ a) (f₁ b)).eq_or_lt with h0 | hτ
  · rw [← h0]; linarith
  have hab1 : f₁ a ≤ f₁ b := by
    by_contra hn
    rw [R₁.τ_eq_zero _ _ hn] at hτ
    exact lt_irrefl _ hτ
  have hab : a ≤ b := (h₁.order a b).1 hab1
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := R₁.maximizer _ _ hab1 hτ
  have hτD := hD (f₁ a) (f₁ b)
  set τ := R₁.τ (f₁ a) (f₁ b) with hτdef
  have hr₀ := R₁.r₀_pos
  have hH := R₁.H_pos
  have hK := R₁.K_nonneg
  have hD0 : 0 < D := hτ.trans_le hτD
  set θ := H / r₀ with hθdef
  have hθ1 : 1 ≤ θ := (one_le_div hr₀).2 R₁.r₀_le_H
  have hθ0 : 0 < θ := by linarith
  have hθH : θ * r₀ = H := by rw [hθdef]; field_simp
  -- Q = √(θ D s), ℓ₀ = Q / θ
  set Q := √(θ * D * s) with hQ
  have hQ2 : Q ^ 2 = θ * D * s := Real.sq_sqrt (by positivity)
  have hQ0 : 0 < Q := Real.sqrt_pos.2 (by positivity)
  set ℓ₀ := Q / θ with hℓ₀
  have hℓ₀0 : 0 < ℓ₀ := by positivity
  have hℓθ : θ * ℓ₀ = Q := by rw [hℓ₀]; field_simp
  have hℓQ : ℓ₀ * Q = D * s := by
    rw [hℓ₀, div_mul_eq_mul_div, ← sq, hQ2]; field_simp
  -- trivial cases
  by_cases hc1 : τ < ℓ₀
  · have : ℓ₀ ≤ Q := by nlinarith
    linarith
  push Not at hc1
  by_cases hc2 : ℓ₀ < 4 * s
  · have : D ≤ 4 * Q := by
      have h1 : D * s ≤ 4 * s * Q := by rw [← hℓQ]; nlinarith
      nlinarith
    linarith
  push Not at hc2
  -- subdivision
  set n := ⌊τ / ℓ₀⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 ((one_le_div hℓ₀0).2 hc1)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnle : (n:ℝ) * ℓ₀ ≤ τ := by
    rw [← le_div_iff₀ hℓ₀0]; exact Nat.floor_le (by positivity)
  have hnlt : τ < (n + 1) * ℓ₀ := by
    rw [← div_lt_iff₀ hℓ₀0]; exact Nat.lt_floor_add_one _
  set ℓ := τ / n with hℓdef
  have hnℓ : n * ℓ = τ := by rw [hℓdef]; field_simp
  have hℓlow : ℓ₀ ≤ ℓ := by rw [hℓdef, le_div_iff₀ (by linarith)]; linarith
  have hℓup : ℓ ≤ 2 * ℓ₀ := by
    rw [hℓdef, div_le_iff₀ (by linarith)]; nlinarith
  have hℓ4 : 4 * s ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  -- positions of the subdivision points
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
  -- shadowing elements for 1-good indices
  set G1 := (range n).filter fun i => r i ≤ r₀ with hG1
  have hex : ∀ i : ℕ, ∃ z : C × C, i ∈ G1 →
      γ ((i:ℝ) * ℓ) ≤ f₁ z.1 ∧ f₁ z.1 ≤ γ ((i:ℝ) * ℓ + s) ∧
      γ (((i:ℝ) + 1) * ℓ - s) ≤ f₁ z.2 ∧ f₁ z.2 ≤ γ (((i:ℝ) + 1) * ℓ) := by
    intro i
    by_cases hi : i ∈ G1
    swap
    · exact ⟨(a, a), fun h => absurd h hi⟩
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 hi1)
    simp only [hrdef] at hi2
    have g1 := hγ ((i:ℝ) * ℓ) ((i:ℝ) * ℓ + s) p1 (by linarith) (by linarith)
    have g2 := hγ ((i:ℝ) * ℓ + s) (((i:ℝ) + 1) * ℓ) (by linarith) (by linarith) p2
    have g3 := hγ ((i:ℝ) * ℓ) (((i:ℝ) + 1) * ℓ - s) p1 (by linarith) (by linarith)
    have g4 := hγ (((i:ℝ) + 1) * ℓ - s) (((i:ℝ) + 1) * ℓ) (by linarith) (by linarith) p2
    obtain ⟨z, hz1, hz2⟩ := R₁.exists_element h₁ hρ hΛ hs hsd g1.1
      (by linarith [R₁.t_mono _ _ g2.1]) (by rw [g1.2]; linarith)
    obtain ⟨w, hw1, hw2⟩ := R₁.exists_element h₁ hρ hΛ hs hsd g4.1
      (by linarith [R₁.t_mono _ _ g3.1]) (by rw [g4.2]; linarith)
    exact ⟨(z, w), fun _ => ⟨hz1, hz2, hw1, hw2⟩⟩
  choose z hz using hex
  -- the chain (5) of the paper
  have hin : ∀ i ∈ G1, a ≤ (z i).1 ∧ (z i).1 ≤ (z i).2 ∧ (z i).2 ≤ b := by
    intro i hi
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 (mem_filter.1 hi).1)
    obtain ⟨q1, q2, q3, q4⟩ := hz i hi
    refine ⟨(h₁.order _ _).1 ?_, (h₁.order _ _).1 ?_, (h₁.order _ _).1 ?_⟩
    · rw [← hγ0]
      exact (hγ 0 _ le_rfl p1 (by linarith)).1.trans q1
    · exact q2.trans ((hγ _ _ (by linarith) (by linarith) (by linarith)).1.trans q3)
    · rw [← hγ1]
      exact q4.trans (hγ _ _ (by linarith) p2 le_rfl).1
  have hch : ∀ i ∈ G1, ∀ j ∈ G1, i < j → (z i).2 ≤ (z j).1 := by
    intro i hi j hj hij
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 (mem_filter.1 hi).1)
    obtain ⟨p1', p2'⟩ := hpos j (mem_range.1 (mem_filter.1 hj).1)
    have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    refine (h₁.order _ _).1 ((hz i hi).2.2.2.trans (le_trans ?_ (hz j hj).1))
    exact (hγ _ _ (by linarith) (by gcongr) (by linarith)).1
  have hin2 : ∀ i ∈ G1, f₂ a ≤ f₂ (z i).1 ∧ f₂ (z i).1 ≤ f₂ (z i).2 ∧ f₂ (z i).2 ≤ f₂ b :=
    fun i hi => ⟨(h₂.order _ _).2 (hin i hi).1, (h₂.order _ _).2 (hin i hi).2.1,
      (h₂.order _ _).2 (hin i hi).2.2⟩
  have hch2 : ∀ i ∈ G1, ∀ j ∈ G1, i < j → f₂ (z i).2 ≤ f₂ (z j).1 :=
    fun i hi j hj hij => (h₂.order _ _).2 (hch i hi j hj hij)
  have hab2 := (h₂.order a b).2 hab
  -- heights in X₂
  set r' : ℕ → ℝ := fun i => R₂.t (f₂ (z i).2) - R₂.t (f₂ (z i).1) with hr'def
  have hr'0 : ∀ i ∈ G1, 0 ≤ r' i := fun i hi => R₂.height_nonneg (hin2 i hi).2.1
  have hr'sum : ∑ i ∈ G1, r' i ≤ H :=
    (chain_sum (fun p q => R₂.t q - R₂.t p) (fun p q h => R₂.height_nonneg h)
      (fun p q r _ _ => by linarith) (fun i => f₂ (z i).1) (fun i => f₂ (z i).2)
      (f₂ a) G1 (f₂ b) hab2 hin2 hch2).trans ((le_abs_self _).trans (R₂.G1 _ _))
  set G := G1.filter fun i => r' i ≤ r₀ with hG
  have hGG1 : G ⊆ G1 := filter_subset _ _
  -- number of good indices
  have hbad1 := card_bad hr₀ hr0 hrsum
  have hbad2 := card_bad hr₀ hr'0 hr'sum
  have hcard : (n:ℝ) - 2 * θ ≤ G.card := by
    have e1 := card_filter_add_card_filter_not (s := range n) (fun i => r i ≤ r₀)
    have e2 := card_filter_add_card_filter_not (s := G1) (fun i => r' i ≤ r₀)
    rw [card_range] at e1
    have e1' : ((G1.card : ℕ) : ℝ) + ((range n).filter fun i => ¬ r i ≤ r₀).card = n := by
      exact_mod_cast e1
    have e2' : ((G.card : ℕ) : ℝ) + (G1.filter fun i => ¬ r' i ≤ r₀).card = G1.card := by
      exact_mod_cast e2
    linarith
  have hcardn : (G.card : ℝ) ≤ n := by
    have := card_le_card (hGG1.trans (filter_subset _ (range n)))
    rw [card_range] at this
    exact_mod_cast this
  -- each good step
  have hstep : ∀ i ∈ G, ℓ - 7 * s - K * ℓ * (r₀ * r i + r₀ * r' i)
      ≤ R₂.τ (f₂ (z i).1) (f₂ (z i).2) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    obtain ⟨hin', hri⟩ := mem_filter.1 hi1
    obtain ⟨p1, p2⟩ := hpos i (mem_range.1 hin')
    obtain ⟨q1, q2, q3, q4⟩ := hz i hi1
    have gm := hγ ((i:ℝ) * ℓ + s) (((i:ℝ) + 1) * ℓ - s) (by linarith) (by linarith) (by linarith)
    have hτ1 : ℓ - 2 * s ≤ R₁.τ (f₁ (z i).1) (f₁ (z i).2) := by
      have := R₁.τ_mono q2 gm.1 q3
      rw [gm.2] at this
      linarith
    have hh1 : R₁.t (f₁ (z i).2) - R₁.t (f₁ (z i).1) ≤ r i := by
      simp only [hrdef]
      linarith [R₁.t_mono _ _ q1, R₁.t_mono _ _ q4]
    have := step_bound R₁ R₂ h₁ h₂ hρ hΛ hs hsd hℓ4 (hin i hi1).2.1 hh1 hri
      (le_refl (r' i)) hi2 hτ1
    refine le_trans ?_ this
    have b1 : r i ^ 2 ≤ r₀ * r i := by nlinarith [hr0 i hin']
    have b2 : r' i ^ 2 ≤ r₀ * r' i := by nlinarith [hr'0 i hi1]
    have : K * ℓ * (r i ^ 2 + r' i ^ 2) ≤ K * ℓ * (r₀ * r i + r₀ * r' i) := by gcongr
    linarith
  -- summation
  have hsum2 : ∑ i ∈ G, R₂.τ (f₂ (z i).1) (f₂ (z i).2) ≤ R₂.τ (f₂ a) (f₂ b) :=
    chain_sum R₂.τ (fun p q _ => R₂.τ_nonneg p q) R₂.rev_triangle (fun i => f₂ (z i).1)
      (fun i => f₂ (z i).2) (f₂ a) G (f₂ b) hab2 (fun i hi => hin2 i (hGG1 hi))
      (fun i hi j hj => hch2 i (hGG1 hi) j (hGG1 hj))
  have hrG : ∑ i ∈ G, r i ≤ H :=
    (sum_le_sum_of_subset_of_nonneg (hGG1.trans (filter_subset _ _))
      fun i hi _ => hr0 i hi).trans hrsum
  have hr'G : ∑ i ∈ G, r' i ≤ H :=
    (sum_le_sum_of_subset_of_nonneg hGG1 fun i hi _ => hr'0 i hi).trans hr'sum
  have hlow := (sum_le_sum hstep).trans hsum2
  have hexp : ∑ i ∈ G, (ℓ - 7 * s - K * ℓ * (r₀ * r i + r₀ * r' i))
      = G.card * (ℓ - 7 * s) - K * ℓ * r₀ * (∑ i ∈ G, r i + ∑ i ∈ G, r' i) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, ← mul_sum,
      ← mul_sum]
    ring
  rw [hexp] at hlow
  have hcurv : K * ℓ * r₀ * (∑ i ∈ G, r i + ∑ i ∈ G, r' i) ≤ θ * ℓ := by
    have h1 : K * ℓ * r₀ * (∑ i ∈ G, r i + ∑ i ∈ G, r' i) ≤ K * ℓ * r₀ * (H + H) := by gcongr
    have h2 : K * ℓ * r₀ * (H + H) = (K * r₀ ^ 2) * (2 * θ * ℓ) := by rw [← hθH]; ring
    have h3 : (K * r₀ ^ 2) * (2 * θ * ℓ) ≤ 1 / 2 * (2 * θ * ℓ) := by
      have := R₁.K_small
      gcongr
    linarith
  have hmain : (n:ℝ) * ℓ - 2 * θ * ℓ - 7 * s * n ≤ G.card * (ℓ - 7 * s) := by nlinarith
  have hθℓ : θ * ℓ ≤ 2 * Q := by rw [← hℓθ]; nlinarith
  have hsn : s * n ≤ Q := by
    have h1 : (n:ℝ) * ℓ₀ ≤ D := hnle.trans hτD
    have h2 : s * n * ℓ₀ ≤ ℓ₀ * Q := by rw [hℓQ]; nlinarith
    nlinarith
  linarith

/-- the discreteness length of the paper -/
noncomputable def sLen (d : ℕ) (c ρ Λ : ℝ) : ℝ := (6 * Λ / (c * ρ)) ^ ((1:ℝ) / d)

theorem sLen_pos (hc : 0 < c) (hρ : 0 < ρ) (hΛ : 0 < Λ) : 0 < sLen d c ρ Λ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem sLen_pow (hd : d ≠ 0) (hc : 0 < c) (hρ : 0 < ρ) (hΛ : 0 < Λ) :
    c * ρ * sLen d c ρ Λ ^ d = 6 * Λ := by
  have : sLen d c ρ Λ ^ d = 6 * Λ / (c * ρ) := by
    unfold sLen
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) hd
  rw [this]; field_simp

/-- **Theorem 3** of the paper, conditional on the hypotheses in `Region`. -/
theorem hauptvermutung (R₁ : Region X₁ d c H r₀ K) (R₂ : Region X₂ d c H r₀ K)
    {f₁ : C → X₁} {f₂ : C → X₂} (hρ : 0 < ρ) (hΛ : 1 ≤ Λ)
    (h₁ : Faithful R₁.V ρ Λ f₁) (h₂ : Faithful R₂.V ρ Λ f₂)
    {D : ℝ} (hD₁ : ∀ p q, R₁.τ p q ≤ D) (hD₂ : ∀ p q, R₂.τ p q ≤ D) (a b : C) :
    |R₁.τ (f₁ a) (f₁ b) - R₂.τ (f₂ a) (f₂ b)| ≤ 13 * √(H / r₀ * D * sLen d c ρ Λ) := by
  have hΛ0 : 0 < Λ := by linarith
  have hs := sLen_pos (d := d) R₁.c_pos hρ hΛ0
  have hsd := sLen_pow (d := d) (by have := R₁.two_le_d; omega) R₁.c_pos hρ hΛ0
  have u := one_sided R₁ R₂ h₁ h₂ hρ hΛ0 hs hsd hD₁ a b
  have v := one_sided R₂ R₁ h₂ h₁ hρ hΛ0 hs hsd hD₂ a b
  rw [abs_le]
  constructor <;> linarith

end CausalSet
