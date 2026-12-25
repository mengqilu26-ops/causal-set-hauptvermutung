# Review of `frames-counterexample` (K) and `frames-proof` (P)

25 December 2026. AI review, no human has checked it. I did not write either note. I read the notes first, then rederived each step of the counterexample and tested it with my own code. I read the other proofs line by line. K*n*, P*n* are the notes' numbers; F*n* is `fixed-density`.

## Verdict

**The counterexample is correct. I found no fatal error in either note.** One proof, P(A), needs a repair, which is easy (correction 5). Matching cannot be dropped from Theorem F4, and the conjecture at the end of `fixed-density` is false. Four smaller corrections are listed too: a wrong explanation (K, "Finite regions" remark), a constant (K, d=2) and two of wording.

**Relation to referee reports 9 and 10.** I read them only after finishing my own pass. We agree on the counterexample and on all other results. Their point R1 on P(A) is right and my own reading had missed it; I then checked it and list it as correction 5. Corrections 1 and 2 are not in their reports, and correction 1 disagrees with one line of report 9 ("the constants depend on the duration, as the note says").

What this does not cover: Theorem 9 of the paper, on which P(A), P(B) and F4/F6 rest, was taken as given. The counterexample, P(C), P(D) and K's null energy theorem do not use it.

## 1. The counterexample, rebuilt

Setup: f = 1 + a cos(k x¹), g₁ = f^(2/d) η with T₁ ∥ ∂_t; g₂ = η with T₂ at boost γ along x¹; one point set.

- **Order.** g₁ and g₂ are conformal, so J(p,q) is literally the same set. Exact, nothing to estimate.
- **Bounded geometry.** g₂ is Minkowski space in its standard frame, so γ never enters its constants. g₁ does not depend on ρ or γ. Its curvature is of fixed size (computed symbolically: about ±0.05 to ±0.08 at a = 1/20, k = 1). Both are complete and globally hyperbolic. One constant is slightly off, see correction 2.
- **Counts in M₁.** The Poisson mean is ρV₁ exactly.
- **Counts in M₂.** This is the only real estimate. A diamond with axis w and proper time τ in a cell of M₂ has T₂-height τγ(w⁰−βw¹) ≤ 8r₀, and w⁰−βw¹ ≥ 1/(2χ), χ² = 1+(w¹)². So τ/χ ≤ 16r₀/γ. The wave has spatial frequency kχ in the diamond's rest frame, so its integral is ≤ C(τ/kχ)^(d/2) ≤ Cγ^(−d/2). The count error is ≤ Cρaγ^(−d/2), which is ≤ Λ once γ ≥ C(ρ/Λ)^(2/d). This holds for *all* pairs p ≤ q in the cell, including nearly null ones. K1 is the interpolated form and is also right.
- **Fluctuations, all intervals.** Grid of step ρ⁻², nested inner and outer diamonds, Bernstein: failure probability ≤ ρ⁻⁴ per cell, uniformly in γ. Null pairs (V = 0) are covered by the outer diamond.
- **Existence of the infinite set.** An unboosted unit cell meets O(γ) boosted ones and conversely, so the dependency degree is ≤ Cρ² and e·ρ⁻⁴(D+1) ≤ 1. The local lemma applies to every finite subfamily. In the limit points cannot merge (separation ρ⁻⁴) and the strict half-constants survive, for upper and lower counts.
- **Not close.** A flat pullback has zero curvature, g₁ has curvature ≥ c in every ball of fixed radius, and curvature is continuous in the 2-jet. This excludes every local diffeomorphism, not only the identity, and any choice of T_i. Statement (ii) on proper times is also right, in both directions.

**Numerics** (own code, `results.txt`). An optimiser, instead of the notes' random search, gives sup |∫cos|γ^(d/4)V^(−1/2) = 0.48, 0.37, 0.30 for d = 2, 3, 4, constant from γ = 10² to 10⁶. For sampled sets with a = 0.5 and ρ = 32000, the least Λ against *flat* volume is 546, 310, 175 (d = 2, 3, 4) in cells at rest for ∂_t, and 8.4, 7.9, 6.2 in cells at boost 4(ρ/log ρ)^(2/d). Without any wave it is 11.6, 10.9, 8.0. So the boosted flat spacetime really cannot see the wave. The notes only sampled d = 2; this adds d = 3, 4. It samples diamonds, so it supports the proof and does not replace it.

## 2. Consistency with Theorem F6(1), Lemmas F10 and F11

No contradiction.

- F6(1) assumes correct counts in Minkowski space at *all* boosts. In the example, a flat diamond at rest for ∂_t on a crest has an excess of about aρV, against an allowance √(ΛρV). The table shows the violation growing in proportion to ρ.
- F10 and F11 start from the local maps with ‖Φ*η − g₁‖ ≤ Cν. That bound comes from the matching step, which uses exactly the violated counts. In the example no such Φ exists, so F10 and F11 are never reached. They say nothing about it, and it is no evidence for or against them.
- Reverse test: if the all-boost hypothesis is imposed on the example, the diamond above with fixed size forces a ≤ Cε. That is the pair of Theorem F8(c), which F6(1) allows. So both results are sharp against each other.
- F9 is consistent too. A diamond good in both frames has volume ≤ Cγ^(−d/2) ≤ CΛ/ρ, so its 𝒩 is bounded and F9 does not apply.
- F6(2) and F6(3) do not apply: both spacetimes have infinite achronal null lines, and neither satisfies the strict null condition.

## 3. The other results

| Result | Outcome |
|---|---|
| K: general covectors; half-space variant (K, P) | Correct. The resonant case (transverse frequency cancelling k·Δ) is the dangerous one. Tested on 4 million samples, half tuned to resonance: τ/κ ≤ 1.9 a/Γ (claimed 8), κu ≥ 0.5. |
| K/P(C)(i): threshold (ρ/Λ)^(2/d), conformally flat pairs | Correct. Exponent 4/(d+4) checked, and V ≥ Λ/ρ holds at the chosen scale. |
| K cross-testing; P(C)(ii) | Correct. K's commuting-averages proof is complete, gives the better exponent, and should be the one kept. |
| K/P(D): null energy condition, conformally flat | Correct. Ricci formula verified symbolically for a general factor, d = 3, 4. |
| K: null energy condition on both sides, one conformal class | Correct. Step 1 gets each Lipschitz bound from the *lower* Ricci bound of one metric and the *upper* bound of the other, so it needs both conditions. The telescoping product in Step 4 is right, since θ_j/2 = 2θ_(j+1). |
| P(A): small power boosts | Statement holds given Theorem 9, but the proof needs correction 5. *Overlaps*: the two frames are compared through common elements in one normal neighbourhood of g₂, so A_(x')⁻¹A_x = 1 + small without any bound on the boost relative to T₂. *Injectivity*: needs γ²(s+ε^(1−δ)) ≪ ℓ, that is α < 2/(3d) for d ≥ 3 and δ small; "for small α" covers it. |
| P(B): matter on every light ray | Correct given F6(2) and Theorem 9. In the limit argument: the limit curve keeps infinite length, good pairs are stable under the convergence, (ii) and (iii) pass to the limit, and the Raychaudhuri step uses completeness in both directions, which (iii) gives. I also reread the vertical-gap claim of F6(2), used here, and found no gap. Constants are not explicit (compactness). |
| P: closed universes | Correct. |

## 4. Corrections

1. **K, remark "Finite regions, ordinary sprinklings": wrong reason.** It says the compact theorems are not contradicted "because their constants depend on the duration". But the region is a flat diamond of unit size at rest for ∂_t. In M₂ it is isometric to a unit diamond of Minkowski space, so with the time function t its constants are those of duration 1. The real reason: Definition 2 of the paper asks for (faith) for *all* p ≤ q in the region. Here the diamonds of fixed size at rest for ∂_t fail it in M₂. The conclusion (no contradiction) stands. The sentence about duration γ is true only relative to the field T₂.
2. **K, Setting: a₀ ≤ 1/20 is slightly too large for d = 2.** Class 𝓑 needs |g−η| ≤ 1/10 on unit charts. If a chart contains a crest and a trough (k ≳ π), the ratio reaches (1.05/0.95)^(2/d) − 1 = 0.105 for d = 2. Take a₀ ≤ 1/22. For d ≥ 3 the stated value is fine. P is unaffected (ε₀ "small").
3. **P, abstract:** "The relative boost must be at least of order (ρ/Λ)^(2/d)" reads as a statement about all of 𝓑. It is proved only for conformally flat pairs. In 𝓑 only the small power of (A) is known. K states this correctly as open.
4. **P, after Theorem P1:** "for any B, even B a power of ρ" is true, but the theorem lets A, K depend on B. Say that A depends only on the exponent j if B ≤ ρ^j (the union bound and the dependency count stay polynomial), and that K does not depend on B.
5. **P(A), Overlaps (found by referee report 10, R1; confirmed here).** The local maps are controlled only in C^(m+2). Interpolating the bound ε^(1−δ/2) at the sample points against finitely many derivatives does not give ε^(1−3δ/4) in C^(m+1): the loss in the exponent is of order (m+1)/K, where K is the number of controlled derivatives. *Repair:* apply F9 in C^K with K ≥ C(m+1)/δ first, and choose α after K. F9 holds for every order, and α may depend on m and δ, so the statement does not change. F4 has no such problem, since its scale is fixed and all derivatives are bounded.

**For the paper:** the sentences "we do not know whether matching is automatic in general" (Section "Infinite spacetimes at fixed density") and the conjecture in `fixed-density` are now out of date.

## 5. Still open

- Pairs in 𝓑 that both satisfy the null energy condition and are *not* assumed conformal, including vacuum. Neither note claims this.
- Whether (ρ/Λ)^(2/d) is the threshold in all of 𝓑, and whether cross-testing suffices there.
