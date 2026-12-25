import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Hypotheses

`Region X d c H r₀ K` collects exactly the geometric facts about a controlled region that the
proofs of Theorem 3 and the dimension proposition use. They are ASSUMED here, not proved from Lorentzian
geometry. `Faithful` is Definition 2 of the paper.
-/

open Finset
open scoped Classical

namespace CausalSet

/-- What is assumed about a controlled region (Definition 1 plus standard causality theory). -/
structure Region (X : Type*) [Preorder X] (d : ℕ) (c H r₀ K : ℝ) where
  /-- Lorentzian distance -/
  τ : X → X → ℝ
  /-- volume of the causal interval -/
  V : X → X → ℝ
  /-- time function -/
  t : X → ℝ
  two_le_d : 2 ≤ d
  c_pos : 0 < c
  r₀_pos : 0 < r₀
  r₀_le_H : r₀ ≤ H
  K_nonneg : 0 ≤ K
  K_small : K * r₀ ^ 2 ≤ 1 / 2
  τ_nonneg : ∀ p q, 0 ≤ τ p q
  τ_eq_zero : ∀ p q, ¬ p ≤ q → τ p q = 0
  V_nonneg : ∀ p q, 0 ≤ V p q
  t_mono : ∀ p q, p ≤ q → t p ≤ t q
  /-- reverse triangle inequality -/
  rev_triangle : ∀ p q r, p ≤ q → q ≤ r → τ p q + τ q r ≤ τ p r
  /-- (G1) -/
  G1 : ∀ p q, |t q - t p| ≤ H
  /-- (G2) -/
  G2 : ∀ p q, p ≤ q → t q - t p ≤ r₀ →
    |V p q - c * τ p q ^ d| ≤ K * (t q - t p) ^ 2 * (c * τ p q ^ d)
  /-- existence of a maximizing curve inside the region, parametrized by proper time -/
  maximizer : ∀ p q, p ≤ q → 0 < τ p q → ∃ γ : ℝ → X, γ 0 = p ∧ γ (τ p q) = q ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ τ p q → γ a ≤ γ b ∧ τ (γ a) (γ b) = b - a

/-- `(ρ, Λ)`-faithful embedding (Definition 2). `f` is automatically injective. -/
structure Faithful {C X : Type*} [Fintype C] [PartialOrder C] [Preorder X]
    (V : X → X → ℝ) (ρ Λ : ℝ) (f : C → X) : Prop where
  order : ∀ a b, f a ≤ f b ↔ a ≤ b
  count : ∀ p q, p ≤ q →
    |((univ.filter fun z => p ≤ f z ∧ f z ≤ q).card : ℝ) - ρ * V p q|
      ≤ √(Λ * ρ * V p q) + Λ

variable {C X : Type*} [Fintype C] [PartialOrder C] [Preorder X]

theorem Faithful.injective {V : X → X → ℝ} {ρ Λ : ℝ} {f : C → X} (h : Faithful V ρ Λ f) :
    Function.Injective f := fun a b hab =>
  le_antisymm ((h.order a b).1 (hab ▸ le_refl _)) ((h.order b a).1 (hab ▸ le_refl _))

/-- number of elements of `C` in a causal interval of `C` -/
noncomputable def cnt (a b : C) : ℝ := ((univ.filter fun z : C => a ≤ z ∧ z ≤ b).card : ℝ)

/-- The count hypothesis on an interval between embedded points, in units of `Λ`. -/
theorem Faithful.count_units {V : X → X → ℝ} {ρ Λ : ℝ} {f : C → X} (h : Faithful V ρ Λ f)
    (hΛ : 0 < Λ) (a b : C) (hab : a ≤ b) :
    |cnt a b / Λ - ρ * V (f a) (f b) / Λ| ≤ √(ρ * V (f a) (f b) / Λ) + 1 := by
  have h1 := h.count (f a) (f b) ((h.order a b).2 hab)
  simp only [h.order] at h1
  have e : Λ * ρ * V (f a) (f b) = Λ ^ 2 * (ρ * V (f a) (f b) / Λ) := by field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ.le] at h1
  rw [← sub_div, abs_div, abs_of_pos hΛ, div_le_iff₀ hΛ]
  unfold cnt
  linarith

namespace Region

variable {d : ℕ} {c H r₀ K : ℝ} (R : Region X d c H r₀ K)
include R

theorem H_pos : 0 < H := lt_of_lt_of_le R.r₀_pos R.r₀_le_H

theorem height_nonneg {p q : X} (h : p ≤ q) : 0 ≤ R.t q - R.t p := by
  linarith [R.t_mono p q h]

/-- enlarging an interval does not decrease `τ` -/
theorem τ_mono {p p' q' q : X} (h1 : p ≤ p') (h2 : p' ≤ q') (h3 : q' ≤ q) :
    R.τ p' q' ≤ R.τ p q := by
  have a := R.rev_triangle p p' q' h1 h2
  have b := R.rev_triangle p q' q (h1.trans h2) h3
  linarith [R.τ_nonneg p p', R.τ_nonneg q' q]

theorem vol_lower {p q : X} {r : ℝ} (h : p ≤ q) (hr : R.t q - R.t p ≤ r) (hr0 : r ≤ r₀) :
    c * R.τ p q ^ d * (1 - K * r ^ 2) ≤ R.V p q := by
  have h2 := (abs_le.1 (R.G2 p q h (hr.trans hr0))).1
  have h0 := R.height_nonneg h
  have hc : 0 ≤ c * R.τ p q ^ d := mul_nonneg R.c_pos.le (pow_nonneg (R.τ_nonneg _ _) _)
  have : K * (R.t q - R.t p) ^ 2 * (c * R.τ p q ^ d) ≤ K * r ^ 2 * (c * R.τ p q ^ d) := by
    have := R.K_nonneg
    gcongr
  linarith

theorem vol_upper {p q : X} {r : ℝ} (h : p ≤ q) (hr : R.t q - R.t p ≤ r) (hr0 : r ≤ r₀) :
    R.V p q ≤ c * R.τ p q ^ d * (1 + K * r ^ 2) := by
  have h2 := (abs_le.1 (R.G2 p q h (hr.trans hr0))).2
  have h0 := R.height_nonneg h
  have hc : 0 ≤ c * R.τ p q ^ d := mul_nonneg R.c_pos.le (pow_nonneg (R.τ_nonneg _ _) _)
  have : K * (R.t q - R.t p) ^ 2 * (c * R.τ p q ^ d) ≤ K * r ^ 2 * (c * R.τ p q ^ d) := by
    have := R.K_nonneg
    gcongr
  linarith

theorem K_small' {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ r₀) : K * r ^ 2 ≤ 1 / 2 := by
  have : K * r ^ 2 ≤ K * r₀ ^ 2 := by
    have := R.K_nonneg
    gcongr
  linarith [R.K_small]

/-- A diamond of proper time at least `s` and small height contains an element of `C`. -/
theorem exists_element {f : C → X} {ρ Λ s : ℝ} (hf : Faithful R.V ρ Λ f)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) (hs : 0 < s) (hsd : c * ρ * s ^ d = 6 * Λ)
    {p q : X} (h : p ≤ q) (hr : R.t q - R.t p ≤ r₀) (hτ : s ≤ R.τ p q) :
    ∃ z, p ≤ f z ∧ f z ≤ q := by
  by_contra hne
  push Not at hne
  have hcard : (univ.filter fun z => p ≤ f z ∧ f z ≤ q).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro z _ hz
    exact hne z hz.1 hz.2
  have h1 := hf.count p q h
  rw [hcard, Nat.cast_zero, zero_sub, abs_neg] at h1
  have h1 := (le_abs_self _).trans h1
  have hv := R.vol_lower h hr le_rfl
  have hc := R.c_pos
  have hsp : s ^ d ≤ R.τ p q ^ d := pow_le_pow_left₀ hs.le hτ d
  have hv2 : c * s ^ d * (1 / 2) ≤ R.V p q := by
    refine le_trans ?_ hv
    have := R.K_small
    have : (1:ℝ) / 2 ≤ 1 - K * r₀ ^ 2 := by linarith
    have := R.τ_nonneg p q
    gcongr
  have hv3 : 3 * Λ ≤ ρ * R.V p q := by
    have : ρ * (c * s ^ d * (1 / 2)) ≤ ρ * R.V p q := by gcongr
    linarith
  have hsq : √(Λ * ρ * R.V p q) < ρ * R.V p q - Λ := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

end Region

/-- Sum of a superadditive function along a chain of intervals. Used for `τ` (reverse triangle
inequality) and for the height of `t`. -/
theorem chain_sum {P : Type*} [Preorder P] (F : P → P → ℝ)
    (hF0 : ∀ p q, p ≤ q → 0 ≤ F p q)
    (hF : ∀ p q r, p ≤ q → q ≤ r → F p q + F q r ≤ F p r)
    (zm zp : ℕ → P) (a : P) (S : Finset ℕ) :
    ∀ b : P, a ≤ b → (∀ i ∈ S, a ≤ zm i ∧ zm i ≤ zp i ∧ zp i ≤ b) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → zp i ≤ zm j) →
      ∑ i ∈ S, F (zm i) (zp i) ≤ F a b := by
  induction S using Finset.induction_on_max with
  | empty => intro b hab _ _; simpa using hF0 a b hab
  | insert m S hm ih =>
    intro b _ h1 h2
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    obtain ⟨ha, hz, hb⟩ := h1 m (mem_insert_self _ _)
    rw [sum_insert hmS]
    have := ih (zm m) ha
      (fun i hi => ⟨(h1 i (mem_insert_of_mem hi)).1, (h1 i (mem_insert_of_mem hi)).2.1,
        h2 i (mem_insert_of_mem hi) m (mem_insert_self _ _) (hm i hi)⟩)
      (fun i hi j hj => h2 i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    linarith [hF a (zm m) (zp m) ha hz, hF a (zp m) b (ha.trans hz) hb, hF0 (zp m) b hb]

/-- Markov-type count: at most `H / r` indices have height above `r`. -/
theorem card_bad {S : Finset ℕ} {r : ℕ → ℝ} {H b : ℝ} (hb : 0 < b)
    (h0 : ∀ i ∈ S, 0 ≤ r i) (hsum : ∑ i ∈ S, r i ≤ H) :
    ((S.filter fun i => ¬ r i ≤ b).card : ℝ) ≤ H / b := by
  rw [le_div_iff₀ hb, ← nsmul_eq_mul]
  calc _ ≤ ∑ i ∈ S.filter (fun i => ¬ r i ≤ b), r i :=
        card_nsmul_le_sum _ _ _ fun i hi => (not_le.1 (mem_filter.1 hi).2).le
    _ ≤ ∑ i ∈ S, r i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun i hi _ => h0 i hi
    _ ≤ H := hsum

end CausalSet
