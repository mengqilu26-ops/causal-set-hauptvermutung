import CausalRegion.Null

/-!
# Compact causally convex regions

`CompactRegion` lists the hypotheses on a region. From them this file proves, by a compactness
argument, that limits of causal curves are causal curves of at least the limiting length
(`limit_cost`). Consequences: causal diamonds are closed, the Lorentzian distance is attained,
the reverse triangle inequality holds, and there are maximizing curves parametrized by proper time.
-/

open scoped Manifold Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Module CausalVolume

namespace CausalRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The hypotheses on a region** `X` of a spacetime. -/
structure CompactRegion (S : Spacetime E M) (b : OrthonormalBasis ι ℝ E) (e : E) (X : Set M)
    (ρ k κ H r₀ : ℝ) where
  isCompact : IsCompact X
  /-- causal convexity -/
  convex : ∀ p ∈ X, ∀ q ∈ X, S.diamond p q ⊆ X
  /-- normal coordinates of uniform size, with uniform curvature bound, at every point -/
  chart : ∀ p : X, NormalChart S b e ρ k κ (p : M)
  /-- The coordinates depend continuously on the point, for a suitable choice of the spatial frame
  near each point. -/
  exp_cont : ∀ p : X, ∃ R : X → E ≃ₗᵢ[ℝ] E, (∀ x, R x e = e) ∧
    ∀ z, ‖z‖ < ρ → ContinuousAt (fun y : X × E => (chart y.1).exp (R y.1 y.2)) (p, z)
  /-- heights are at most `H` -/
  height : ∀ p ∈ X, ∀ q ∈ X, |S.t q - S.t p| ≤ H
  norm_e : ‖e‖ = 1
  two_le_dim : 2 ≤ finrank ℝ E
  ρ_pos : 0 < ρ
  κ_pos : 0 < κ
  k_nonneg : 0 ≤ k
  k_small : k * ρ ^ 2 ≤ 1
  r₀_pos : 0 < r₀
  r₀_le_H : r₀ ≤ H
  r₀_small : 8 * r₀ ≤ κ * ρ
  r₀_curv : 46 * 4 ^ finrank ℝ E * k * r₀ ^ 2 ≤ κ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mink_isometry {e : E} (R : E ≃ₗᵢ[ℝ] E) (hR : R e = e) (u v : E) :
    mink e (R u) (R v) = mink e u v ∧ ⟪e, R u⟫ = ⟪e, u⟫ := by
  have h : ∀ u, ⟪e, R u⟫ = ⟪e, u⟫ := fun u => by
    conv_lhs => rw [← hR]
    exact R.inner_map_map e u
  exact ⟨by unfold mink; rw [h, h, R.inner_map_map], h u⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_mink' {α : Type*} {e u v : E} {f h : α → E} {l : Filter α} (hf : Tendsto f l (𝓝 u))
    (hh : Tendsto h l (𝓝 v)) : Tendsto (fun s => mink e (f s) (h s)) l (𝓝 (mink e u v)) := by
  unfold mink
  exact (hf.inner hh).sub ((tendsto_const_nhds.mul (tendsto_const_nhds.inner hf)).mul
    (tendsto_const_nhds.inner hh))

/-- limits along ultrafilters in compact sets -/
theorem ultra_lim {α β : Type*} [TopologicalSpace β] {K : Set β} (hK : IsCompact K)
    (𝒰 : Ultrafilter α) {f : α → β} (hf : ∀ n, f n ∈ K) : ∃ x ∈ K, Tendsto f 𝒰 (𝓝 x) := by
  obtain ⟨x, hx, h⟩ := hK.ultrafilter_le_nhds (𝒰.map f)
    (by rw [le_principal_iff]; exact Filter.mem_map.2 (Filter.univ_mem' hf))
  exact ⟨x, hx, h⟩

namespace CompactRegion

variable {S : Spacetime E M} {b : OrthonormalBasis ι ℝ E} {e : E} {X : Set M} {ρ k κ H r₀ : ℝ}
  (R : CompactRegion S b e X ρ k κ H r₀)
include R

/-- causal curves between points of `X` stay in `X` -/
theorem curve_mem {c : ℝ → M} {v : ℝ → E} (h : CurveOn S.Future c v 0 1) (h0 : c 0 ∈ X)
    (h1 : c 1 ∈ X) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : c s ∈ X :=
  R.convex _ h0 _ h1 ⟨Spacetime.le_of_Icc hs.1 (h.mono le_rfl hs.2),
    Spacetime.le_of_Icc hs.2 (h.mono hs.1 le_rfl)⟩

/-- lengths are at most the height divided by `κ` -/
theorem cost_le {p q : M} (hp : p ∈ X) (hq : q ∈ X) {L : ℝ} (h : S.Cost S.LeSpeed p q L) :
    0 ≤ L ∧ L ≤ (S.t q - S.t p) / κ := by
  obtain ⟨c, v, ℓ, ℓ', h1, rfl, rfl, h4, h5, h6, rfl⟩ := h
  obtain ⟨t1, t2⟩ := Spacetime.t_curve h1
  constructor
  · have := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => ℓ 0) (f' := fun _ => 0)
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) le_rfl h4 h5
      (fun x hx => (h6 x hx).1) (right_mem_Icc.2 zero_le_one)
    simpa using this
  · have := image_le_of_deriv_right_le_deriv_boundary (f := fun s => κ * (ℓ s - ℓ 0))
      (B := fun s => S.t (c s) - S.t (c 0)) (continuousOn_const.mul (h4.sub continuousOn_const))
      (fun s hs => ((h5 s hs).sub_const _).const_mul κ) (by simp)
      (t1.sub continuousOn_const) (fun s hs => (t2 s hs).sub_const _) (fun s hs => ?_)
      (right_mem_Icc.2 zero_le_one)
    · rw [le_div_iff₀ R.κ_pos, mul_comm]; exact this
    · have hm := R.curve_mem h1 hp hq (Ico_subset_Icc_self hs)
      exact (mul_le_mul_of_nonneg_left (h6 s hs).2 R.κ_pos.le).trans
        ((R.chart ⟨_, hm⟩).speed_le R.norm_e R.κ_pos R.ρ_pos (h1.prop s hs))

/-- cutting a curve at height at most `r₀` -/
theorem cut {p q : M} (hp : p ∈ X) (hq : q ∈ X) {L r : ℝ} (hr : 0 ≤ r)
    (h : S.Cost S.LeSpeed p q L) (hL : S.t q - S.t p ≤ r₀ + r) :
    ∃ z ∈ X, ∃ L₁ L₂, S.Cost S.LeSpeed p z L₁ ∧ S.Cost S.LeSpeed z q L₂ ∧ L = L₁ + L₂ ∧
      S.t z - S.t p ≤ r₀ ∧ S.t q - S.t z ≤ r := by
  obtain ⟨c, v, ℓ, ℓ', h1, rfl, rfl, h4, h5, h6, rfl⟩ := h
  obtain ⟨t1, -⟩ := Spacetime.t_curve h1
  have hm := Spacetime.t_mono_curve h1 le_rfl zero_le_one le_rfl
  obtain ⟨s, hs, hst⟩ : min (S.t (c 0) + r₀) (S.t (c 1)) ∈ (fun s => S.t (c s)) '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one t1
      ⟨le_min (by linarith [R.r₀_pos]) hm, min_le_right _ _⟩
  simp only at hst
  have h0 : ∀ p : M, S.LeSpeed p 0 0 := fun _ => ⟨le_rfl, Real.sqrt_nonneg _⟩
  refine ⟨c s, R.curve_mem h1 hp hq hs, _, _,
    Spacetime.cost_of_Icc Spacetime.homog_le h0 hs.1 (h1.mono le_rfl hs.2)
      (h4.mono (Icc_subset_Icc le_rfl hs.2)) (fun x hx => h5 x ⟨hx.1, hx.2.trans_le hs.2⟩)
      (fun x hx => h6 x ⟨hx.1, hx.2.trans_le hs.2⟩),
    Spacetime.cost_of_Icc Spacetime.homog_le h0 hs.2 (h1.mono hs.1 le_rfl)
      (h4.mono (Icc_subset_Icc hs.1 le_rfl)) (fun x hx => h5 x ⟨hs.1.trans hx.1, hx.2⟩)
      (fun x hx => h6 x ⟨hs.1.trans hx.1, hx.2⟩), by ring, ?_, ?_⟩
  · rw [hst]; linarith [min_le_left (S.t (c 0) + r₀) (S.t (c 1))]
  · rw [hst]
    rcases min_choice (S.t (c 0) + r₀) (S.t (c 1)) with h | h <;> rw [h] <;> linarith

variable [T2Space M]

/-- limits of short causal curves -/
theorem limit_local {α : Type*} (𝒰 : Ultrafilter α) {x y : α → X} {p q : X} {L : α → ℝ} {l : ℝ}
    (hx : Tendsto x 𝒰 (𝓝 p)) (hy : Tendsto y 𝒰 (𝓝 q)) (hL : Tendsto L 𝒰 (𝓝 l))
    (h : ∀ n, S.Cost S.LeSpeed (x n : M) (y n) (L n)) (ht : ∀ n, S.t (y n) - S.t (x n) ≤ r₀) :
    ∃ l', l ≤ l' ∧ S.Cost S.EqSpeed (p : M) q l' := by
  have hrκ : r₀ / κ ≤ ρ / 8 := by
    rw [div_le_iff₀ R.κ_pos]; linarith [R.r₀_small]
  choose w w1 w2 w3 w4 w5 w6 using fun n => (R.chart (x n)).cost_coord R.norm_e R.k_nonneg R.k_small
    R.κ_pos R.ρ_pos (h n) (by linarith [ht n, R.r₀_small])
  obtain ⟨Q, hQe, hQ⟩ := R.exp_cont p
  set u : α → E := fun n => (Q (x n)).symm (w n) with hu
  have huw : ∀ n, Q (x n) (u n) = w n := fun n => (Q (x n)).apply_symm_apply _
  have hun : ∀ n, u n ∈ Metric.closedBall (0:E) (ρ / 2) := fun n => by
    rw [mem_closedBall_zero_iff, ← (Q (x n)).norm_map, huw]
    have : (S.t (y n) - S.t (x n)) / κ ≤ r₀ / κ := div_le_div_of_nonneg_right (ht n) R.κ_pos.le
    linarith [w3 n, w4 n, R.ρ_pos]
  obtain ⟨u₀, hu0, hul⟩ := ultra_lim (isCompact_closedBall (0:E) (ρ / 2)) 𝒰 hun
  rw [mem_closedBall_zero_iff] at hu0
  have hu0' : ‖u₀‖ < ρ := by linarith [R.ρ_pos]
  have h1 : Tendsto (fun n => (y n : M)) 𝒰 (𝓝 ((R.chart p).exp (Q p u₀))) := by
    have := (hQ u₀ hu0').tendsto.comp (hx.prodMk_nhds hul)
    refine this.congr fun n => ?_
    simp only [Function.comp, huw, w1]
  have h2 : (R.chart p).exp (Q p u₀) = q :=
    tendsto_nhds_unique h1 ((continuous_subtypeVal.tendsto q).comp hy)
  have hm : Tendsto (fun n => mink e (u n) (u n)) 𝒰 (𝓝 (mink e u₀ u₀)) :=
    tendsto_mink' hul hul
  have hi : Tendsto (fun n => ⟪e, u n⟫) 𝒰 (𝓝 ⟪e, u₀⟫) := tendsto_const_nhds.inner hul
  have iso := fun n => mink_isometry (Q (x n)) (hQe (x n)) (u n) (u n)
  have hF : Fut e (Q p u₀) := by
    unfold Fut
    rw [(mink_isometry (Q p) (hQe p) u₀ u₀).1, (mink_isometry (Q p) (hQe p) u₀ u₀).2]
    exact ⟨le_of_tendsto' hm fun n => by rw [← (iso n).1, huw]; exact (w2 n).1,
      ge_of_tendsto' hi fun n => by rw [← (iso n).2, huw]; exact (w2 n).2⟩
  refine ⟨√(-mink e (Q p u₀) (Q p u₀)), ?_, ?_⟩
  · rw [(mink_isometry (Q p) (hQe p) u₀ u₀).1]
    refine le_of_tendsto_of_tendsto' hL
      ((Real.continuous_sqrt.tendsto _).comp hm.neg) fun n => ?_
    simp only [Function.comp]
    rw [← (iso n).1, huw]; exact w6 n
  · rw [← h2]
    exact (R.chart p).ray_cost R.κ_pos (by rwa [(Q p).norm_map]) hF

/-- **Limits of causal curves.** If `x n → p`, `y n → q`, and there are causal curves from `x n` to `y n`
of length at least `L n → l`, there is a causal curve from `p` to `q` of length at least `l`. -/
theorem limit_cost_aux {α : Type*} (𝒰 : Ultrafilter α) (m : ℕ) : ∀ {x y : α → X} {p q : X}
    {L : α → ℝ} {l : ℝ}, Tendsto x 𝒰 (𝓝 p) → Tendsto y 𝒰 (𝓝 q) → Tendsto L 𝒰 (𝓝 l) →
    (∀ n, S.Cost S.LeSpeed (x n : M) (y n) (L n)) → (∀ n, S.t (y n) - S.t (x n) ≤ (m + 1) * r₀) →
    ∃ l', l ≤ l' ∧ S.Cost S.EqSpeed (p : M) q l' := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 R.isCompact
  induction m with
  | zero => intro x y p q L l hx hy hL h ht; exact R.limit_local 𝒰 hx hy hL h (by simpa using ht)
  | succ m ih =>
    intro x y p q L l hx hy hL h ht
    have hr := R.r₀_pos
    choose z hz L₁ L₂ h1 h2 h3 h4 h5 using fun n =>
      R.cut (r := (m + 1) * r₀) (x n).2 (y n).2 (by positivity) (h n)
        (by have := ht n; push_cast at this; linarith)
    obtain ⟨z₀, -, hz0⟩ := ultra_lim (isCompact_univ (X := X)) 𝒰
      (f := fun n => (⟨z n, hz n⟩ : X)) fun _ => mem_univ _
    obtain ⟨l₁, -, hl1⟩ := ultra_lim (isCompact_Icc (a := 0) (b := r₀ / κ)) 𝒰 (f := L₁) fun n => by
      obtain ⟨a1, a2⟩ := R.cost_le (x n).2 (hz n) (h1 n)
      exact ⟨a1, a2.trans (div_le_div_of_nonneg_right (h4 n) R.κ_pos.le)⟩
    have hl2 : Tendsto L₂ 𝒰 (𝓝 (l - l₁)) :=
      (hL.sub hl1).congr fun n => by rw [h3 n]; ring
    obtain ⟨a, ha, ha'⟩ := R.limit_local 𝒰 hx hz0 hl1 h1 h4
    obtain ⟨a₂, hb, hb'⟩ := ih hz0 hy hl2 h2 h5
    exact ⟨a + a₂, by linarith, ha'.trans Spacetime.homog_eq hb'⟩

theorem limit_cost {α : Type*} (𝒰 : Ultrafilter α) {x y : α → X} {p q : X}
    {L : α → ℝ} {l : ℝ} (hx : Tendsto x 𝒰 (𝓝 p)) (hy : Tendsto y 𝒰 (𝓝 q)) (hL : Tendsto L 𝒰 (𝓝 l))
    (h : ∀ n, S.Cost S.LeSpeed (x n : M) (y n) (L n)) :
    ∃ l', l ≤ l' ∧ S.Cost S.EqSpeed (p : M) q l' := by
  obtain ⟨m, hm⟩ := exists_nat_ge (H / r₀)
  refine R.limit_cost_aux 𝒰 m hx hy hL h fun n => ?_
  rw [div_le_iff₀ R.r₀_pos] at hm
  have := (abs_le.1 (R.height _ (x n).2 _ (y n).2)).2
  linarith [R.r₀_pos]

/-- causal diamonds are closed -/
theorem isClosed_diamond (p q : X) : IsClosed (S.diamond (p : M) q) := by
  set D : Set X := {x | S.le p x ∧ S.le x q} with hD
  have h1 : IsClosed D := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hne := mem_closure_iff_comap_neBot.1 hx
    set 𝒰 := Ultrafilter.of (comap ((↑) : D → X) (𝓝 x)) with h𝒰
    have hl : Tendsto ((↑) : D → X) 𝒰 (𝓝 x) := tendsto_comap.mono_left (Ultrafilter.of_le _)
    obtain ⟨_, -, a⟩ := R.limit_cost 𝒰 (x := fun _ => p) (L := fun _ => 0) tendsto_const_nhds hl
      tendsto_const_nhds fun n => n.2.1.cost
    obtain ⟨_, -, a'⟩ := R.limit_cost 𝒰 (y := fun _ => q) (L := fun _ => 0) hl tendsto_const_nhds
      tendsto_const_nhds fun n => n.2.2.cost
    exact ⟨a.le, a'.le⟩
  have h2 : S.diamond (p : M) q = ((↑) : X → M) '' D := by
    ext x
    constructor
    · exact fun hx => ⟨⟨x, R.convex _ p.2 _ q.2 hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [h2]
  exact R.isCompact.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ h1

omit [T2Space M] in
theorem lengths_bdd (p q : X) : BddAbove (S.lengths (p : M) q) :=
  ⟨_, fun _ hL => (R.cost_le p.2 q.2 (Spacetime.mem_lengths.1 hL).weaken).2⟩

omit [T2Space M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] R in
theorem dist_nonneg (p q : M) : 0 ≤ S.dist p q := by
  refine Real.sSup_nonneg fun L hL => ?_
  obtain ⟨c, v, ℓ, h1, h2, h3, h4, h5, rfl⟩ := hL
  have := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => ℓ 0) (f' := fun _ => 0)
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) le_rfl h4 h5
      (fun x hx => Real.sqrt_nonneg _) (right_mem_Icc.2 zero_le_one)
  simpa using this

omit [T2Space M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] R in
theorem dist_eq_zero {p q : M} (h : ¬ S.le p q) : S.dist p q = 0 := by
  have : S.lengths p q = ∅ := by
    refine eq_empty_of_forall_notMem fun L hL => h (Spacetime.mem_lengths.1 hL).le
  rw [Spacetime.dist, this, Real.sSup_empty]

/-- the distance bounds all lengths -/
theorem le_dist {p q : X} {L : ℝ} (h : S.Cost S.LeSpeed (p : M) q L) : L ≤ S.dist p q := by
  obtain ⟨l, h1, h2⟩ := R.limit_cost (Ultrafilter.of (⊤ : Filter Unit)) (x := fun _ => p)
    (y := fun _ => q) (L := fun _ => L) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    fun _ => h
  exact h1.trans (le_csSup (R.lengths_bdd p q) (Spacetime.mem_lengths.2 h2))

/-- **The Lorentzian distance is attained.** -/
theorem dist_attained {p q : X} (h : S.le (p : M) q) : S.Cost S.EqSpeed (p : M) q (S.dist p q) := by
  obtain ⟨l₀, -, h0⟩ := R.limit_cost (Ultrafilter.of (⊤ : Filter Unit)) (x := fun _ => p)
    (y := fun _ => q) (L := fun _ => 0) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    fun _ => h.cost
  have hne : (S.lengths (p : M) q).Nonempty := ⟨l₀, Spacetime.mem_lengths.2 h0⟩
  obtain ⟨L, -, hL, hm⟩ := exists_seq_tendsto_sSup hne (R.lengths_bdd p q)
  obtain ⟨l, h1, h2⟩ := R.limit_cost (Ultrafilter.of (atTop : Filter ℕ)) (x := fun _ => p)
    (y := fun _ => q) tendsto_const_nhds tendsto_const_nhds (hL.mono_left (Ultrafilter.of_le _))
    fun n => (Spacetime.mem_lengths.1 (hm n)).weaken
  have h3 : l = S.dist p q := le_antisymm (R.le_dist h2.weaken) h1
  rwa [← h3]

/-- **Reverse triangle inequality.** -/
theorem rev_triangle {p q r : X} (h : S.le (p : M) q) (h' : S.le (q : M) r) :
    S.dist (p : M) q + S.dist (q : M) r ≤ S.dist (p : M) r :=
  R.le_dist ((R.dist_attained h).trans Spacetime.homog_eq (R.dist_attained h')).weaken

/-- **Longest curves**, parametrized by proper time. -/
theorem maximizer {p q : X} (h : S.le (p : M) q) (hT : 0 < S.dist (p : M) q) :
    ∃ γ : ℝ → X, γ 0 = p ∧ γ (S.dist (p : M) q) = q ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ S.dist (p : M) q →
      S.le (γ a : M) (γ b) ∧ S.dist (γ a : M) (γ b) = b - a := by
  set T := S.dist (p : M) q with hTd
  obtain ⟨c, v, ℓ, ℓ', h1, h2, h3, h4, h5, h6, h7⟩ := R.dist_attained h
  have hsol : ∀ a ∈ Icc 0 T, ∃ s ∈ Icc (0:ℝ) 1, ℓ s - ℓ 0 = a ∧ (a = 0 → s = 0) ∧ (a = T → s = 1) := by
    intro a ha
    by_cases h0 : a = 0
    · exact ⟨0, by simp, by simp [h0], fun _ => rfl, fun h => absurd (h0 ▸ h) hT.ne⟩
    by_cases h1 : a = T
    · exact ⟨1, by simp, by rw [h1]; exact h7.symm, fun h => absurd h h0, fun _ => rfl⟩
    · obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc zero_le_one h4
        (show ℓ 0 + a ∈ Icc (ℓ 0) (ℓ 1) from ⟨by linarith [ha.1], by linarith [ha.2, h7]⟩)
      exact ⟨s, hs, by rw [hs']; ring, fun h => absurd h h0, fun h => absurd h h1⟩
  choose! s s1 s2 s3 s4 using hsol
  have hmem : ∀ a ∈ Icc 0 T, c (s a) ∈ X := fun a ha =>
    R.curve_mem h1 (by rw [h2]; exact p.2) (by rw [h3]; exact q.2) (s1 a ha)
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → ℓ x ≤ ℓ y := fun x y hx hxy hy =>
    image_le_of_deriv_right_le_deriv_boundary (f := fun _ => ℓ x) (f' := fun _ => 0)
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) le_rfl
      (h4.mono (Icc_subset_Icc hx hy)) (fun z hz => h5 z ⟨hx.trans hz.1, hz.2.trans_le hy⟩)
      (fun z hz => by rw [h6 z ⟨hx.trans hz.1, hz.2.trans_le hy⟩]; exact Real.sqrt_nonneg _)
      (right_mem_Icc.2 hxy)
  have hT0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  classical
  set γ : ℝ → X := fun a => if ha : a ∈ Icc 0 T then ⟨c (s a), hmem a ha⟩ else p with hγ
  have hγv : ∀ a ∈ Icc 0 T, (γ a : M) = c (s a) := fun a ha => by simp only [hγ, ha, dite_true]
  have g0 : γ 0 = p := Subtype.ext (by rw [hγv 0 hT0, s3 0 hT0 rfl, h2])
  have gT : γ T = q := Subtype.ext (by rw [hγv T hTT, s4 T hTT rfl, h3])
  have key : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      S.le (γ a : M) (γ b) ∧ b - a ≤ S.dist (γ a : M) (γ b) := by
    intro a b ha hab hb
    have ha' : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩
    have hb' : b ∈ Icc 0 T := ⟨ha.trans hab, hb⟩
    have hs : s a ≤ s b := by
      by_contra hn
      push Not at hn
      have h8 := hmono _ _ (s1 b hb').1 hn.le (s1 a ha').2
      have h9 : a = b := by linarith [s2 a ha', s2 b hb']
      rw [h9] at hn
      exact lt_irrefl _ hn
    have hc := Spacetime.cost_of_Icc Spacetime.homog_eq (S := S)
      (fun p => by simp [Spacetime.EqSpeed, Spacetime.speed]) hs
      (h1.mono (s1 a ha').1 (s1 b hb').2) (h4.mono (Icc_subset_Icc (s1 a ha').1 (s1 b hb').2))
      (fun x hx => h5 x ⟨(s1 a ha').1.trans hx.1, hx.2.trans_le (s1 b hb').2⟩)
      (fun x hx => h6 x ⟨(s1 a ha').1.trans hx.1, hx.2.trans_le (s1 b hb').2⟩)
    rw [← hγv a ha', ← hγv b hb'] at hc
    refine ⟨hc.le, ?_⟩
    have := R.le_dist hc.weaken
    linarith [s2 a ha', s2 b hb']
  refine ⟨γ, g0, gT, fun a b' ha hab hb => ?_⟩
  obtain ⟨k1, k2⟩ := key a b' ha hab hb
  obtain ⟨k3, k4⟩ := key 0 a le_rfl ha (hab.trans hb)
  obtain ⟨k5, k6⟩ := key b' T (ha.trans hab) hb le_rfl
  have r1 := R.rev_triangle k3 k1
  have r2 := R.rev_triangle (Spacetime.le_trans k3 k1) k5
  rw [g0, gT, ← hTd] at r2
  rw [gT] at k6
  rw [g0] at r1 k4
  exact ⟨k1, le_antisymm (by linarith) k2⟩

end CompactRegion
end CausalRegion
