# Theorem 9: findings (2026-12-25, AI check, no human review)

Paper read: hauptvermutung.tex, sha256 a0aea2fb... The earlier referee reports were not read.

**Verdict.** Theorem 9 holds as stated. I found a proof by a partly different route (`independent-proof.md`), and no error in the paper's proof.
Nothing fatal, and no exponent changes.

## 1. What the independent proof adds
1. **Theorems 7 and 8 are not needed.** Theorem 3 alone suffices. The paper uses Theorem 7 -> Theorem 8 -> Theorem 9. Theorem 7 has the longest proof in the paper (nine steps), so
   this removes the largest block of unreviewed argument beneath Theorem 9. Two steps replace it:
   - the local charts in X_2 are nondegenerate because the Gram matrix of a chain of d+1 elements is fixed by their mutual proper times, up to O(r^3 + r s^(1/2)) (Step 3);
   - the starting smallness of h comes from the volumes themselves: |h| <= C(l + l^-d eps) at scale l, with eps = (Lambda/rho)^(1/2) (Step 4).
2. **Theorem 8 becomes a corollary** for small Lambda/rho, since s^(d/2-) is better than s^(beta-) in every d >= 2.
3. **Dependence of constants.** Finite height H enters through the boost bound (CH/kappa_0) e^(CH), so this proof gives nothing uniform as H -> infinity.
   The number of derivatives used is about max{d(k1+1), m}/delta, k1 the finite loss in Lemma 18.
   The wave examples give a lower limit: with J derivatives the exponent is at most J/(2J+d), so J >= d/(4 delta) - d/2 is necessary. Growth like 1/delta is therefore unavoidable.
4. The second bound, d(Phi f_1 c, f_2 c) <= C (Lambda/rho)^(1/2), has no loss, as the paper says.

## 2. The paper's proof, line by line
| place | check | result |
|---|---|---|
| (vol) | counts equal by order embedding; faithfulness twice; volumes bounded in the class | correct |
| Lemma 18, parametrisation by two cones | S = (2T mu - T^2)/2 recomputed; simple root T/2; Jacobian factor k^(d-2); d=2 is a sum over two directions | correct |
| (lin) | derivative of c_d(-g(w,w))^(d/2) | correct |
| Lemma 19 | Taylor polynomial and Markov inequality; s^k <= eps for k >= d/2, as used in Step 1 | correct |
| Step 1 | W_2 o Phi_0 close to W_1 needs both Phi_0^* g_2 close to g_1 and Phi_0 f_1 a_j close to f_2 a_j. Theorem 8 gives both | correct |
| Step 2 | moving an endpoint by eps costs eps r^(d-1); pairs are s/r <= s^(1/2)-dense; k >= d suffices | correct |
| Step 3 | remainder is quadratic in h^(r) plus r times h^(r); h^(r) = h(x) + O(r ||h||_(C^(k0+1))); absorption needs h small in C^(k0), which Step 1 supplies | correct |
| Step 4 | gain per step eta_0/d - theta alpha_i >= eta_0/2d; r = eps^(eta_0/d) >= s^(1/2) for small eps; r^-d eps = eps^(1-eta_0) | correct |
| gluing, injectivity | as in Theorem 8 Step 4, where repair F2 is already in the text | correct |

Wording only: Step 3 applies the Lipschitz bound of Lemma 18 in C^(k0(0)), while the lemma asks for closeness in C^(k1). Say k0(0) >= k1.

## 3. Numerical test (`check_theorem9.py`, `results.txt`, about 1 minute)
X_1 is a flat diamond. X_2 is the same set with g_2 = (1 + a phi)^(2/d) eta, phi a random quadratic polynomial. The orders agree, so one causal set sits in both.
For d=2, f_2 is a genuinely different embedding of the same order. Phi is the map F_2^-1 o F_1 of the proofs, volumes are exact, and Lambda is the smallest value that passes 1500 test intervals in each
region. The true Lambda is at least that, so the test is stricter than the theorem. A = sup |Phi^* g_2 - g_1| on a ball.

| d | N up to | a up to | largest A/eps | largest position error/eps |
|---|---|---|---|---|
| 2 | 64000 | 0.47 | 4.4 | 0.90 |
| 3 | 64000 | 0.47 | 2.2 | 0.31 |
| 4 | 100000 | 0.56 | 4.2 | 0.46 |

- At fixed a sqrt(N) the ratio does not grow with N, for A between 0.0005 and 0.15. This is what exponent 1/2 predicts.
- Waves cos(kx) in d=2: the smallest eps that lets counts fit both regions gives A/eps = 0.93-0.96 k for k = 10 to 160. So the constant must grow with derivatives, as Theorem 29 says.

**Limits.** The two metrics are conformal, so their light cones agree exactly. The test sees the volume part of the metric error and the reconstruction of positions, not a difference in the
light cones. For d = 3, 4 also f_2 = f_1. Only C^0 is measured. The theorem's constant is not explicit, so the test can show a bounded ratio but not compare with a number.
A first run (`d` landmarks almost in one plane with the ball) failed or gave ratios up to 196: the reference points were badly placed, not a failure of the theorem. The landmarks were then moved to one time slice.
I changed the setup after seeing that result.

## 4. Results that depend on Theorem 9
| result | how it uses Theorem 9 | within hypotheses? |
|---|---|---|
| Thm 28(a), statistics Thm A | sharing a faithful set; class G_V inside G; Lambda = C log rho or c_1 rho eps^(2+delta) | yes. Lambda/rho <= eps_* is arranged by rho_0 or c_1 |
| Thm 28(b), statistics Thm C | only as a priori bound in Step 1, on X_1^kappa', image shown to contain X_2^kappa | yes. The later steps of that proof were not checked here |
| Thm 28(c), Thm 29 | show delta cannot be 0 | consistent: at fixed delta, k is bounded by the B_j |
| Thm 30 = note Thm F4, through Prop. F1 | applied to one small diamond, rescaled to unit volume in its own rest frame | yes. The rescaled diamonds lie in one class because derivatives of curvature scale as (Gamma tau)^(2+j) <= C r_0^(2+j). Definition 6 holds after the extension to R^d, (faith) is assumed on the pairs used, and the density becomes rho V |
| Thm 31 = note Thm F6 | through Prop. F1 and Thm 30; case (3) uses it in C^2 at scale l, with error l^-2 (Lambda/(rho l^d))^(1/2-delta) | yes, for that use. The global arguments were not re-derived |
| Thm 24 | uses the *proof* (Steps 2-4) in small balls, not the statement | not covered by a check of the statement. It rests on notes/metric-rate.tex and second-proof.tex, not re-read here |
| Thm 25, 26, 27 | contain Theorem 9 as a special case; separate proofs through second-proof.tex | independent of the paper's proof of Theorem 9 |
| Thm 12, Cor 13, Thm 22 | use Lemma 18 and the volume chart of Step 1, not the theorem | independent of the rate |
| Thm 3, 4, 7, 8, Prop 10, 21, Thm 23 | none | - |

So a mistake in Theorem 9 would affect Theorems 28(a), 28(b), 30 and 31. A mistake in Lemma 18 would affect nearly everything after Theorem 8.
**A human reader should start with Lemma 18, then (key), then Proposition F1.**

## 5. Suggestions for the paper
1. Add the shorter route as a remark or replace Step 1 with it, so that Theorem 9 rests on Theorem 3 only.
2. State k0(0) >= k1 in Lemma 18.
3. Add the numerical test with its limits. It is the first here with two different spacetimes and one causal set.
4. A test with different light cones is still missing. For N elements a generic change of the cones by more than about N^-2 flips some relation, so shared causal sets must be constructed rather than sampled.
