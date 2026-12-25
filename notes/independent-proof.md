# Theorem 9: an independent proof

Written before reading the paper's proof. Seen beforehand: the statement, Definitions 1, 2 and 6, the *statements* (not proofs) of Theorems 3, 7, 8,
Proposition 14 and Lemmas 16-19, and the project's memory notes, which mention two small repairs (F1, F2). So the use of volumes and of a sampling lemma was not a blind discovery.
Only **Theorem 3** is used as input, with the elementary bound Vol = c_d tau^d (1+O(r^2)) for small unboosted diamonds. Theorems 7 and 8 are not used.
"Tracked" means: what each constant depends on, and every exponent. Numerical values are given only in Step 0.

Notation. eps = Lambda/rho, s ~ eps^(1/d). V_i(c,c') = Vol_i(J(f_i c, f_i c')). "Constant" means: depends only on d, the class G
(H, u_1, r_1, B_j) and kappa, and on m, delta where said. Never on X_1, X_2, C, rho, Lambda.
The scales, in the order they are fixed:

| symbol | meaning | fixed by |
|---|---|---|
| kappa_0 | proper time from x to a far element below or above it | kappa, class |
| r | landmark scale | kappa_0, B_0, B_1, B_2; fixed, not going to 0 |
| theta r | radius of the ball on which the local map is defined | r, d |
| l = eps^(delta/2d) | scale of the test diamonds | delta |
| sigma = C eps^(1/d) | spacing of elements | class |

For eps <= eps_*: sigma << l << theta r << r << kappa_0.

## Step 0. Elementary facts

**(0.1) Volumes agree.** f_i is an order embedding, so #(f_i(C) in J(f_i c,f_i c')) = #[c,c'] for both i. By faithfulness
|V_1 - V_2| <= sqrt(eps V_1) + sqrt(eps V_2) + 2 eps. As volumes in the class at bounded height are bounded, |V_1 - V_2| <= C_1 eps^(1/2).

**(0.2) Density.** If p <= q in X_i and Vol(p,q) > ((1+sqrt5)/2)^2 eps = 2.618.. eps, then v - sqrt v - 1 > 0 with v = Vol/eps,
so J(p,q) contains an element. A diamond of proper time u about a point has volume >= c_d u^d/2 for u small, so every point whose h-ball of radius
C eps^(1/d) lies in X_i has an element within sigma = C eps^(1/d).

**(0.3) Bounded boost.** Let gamma be a maximising geodesic from b to p in X_i, tau(b,p) >= kappa_0. With E = -<gamma',T>,
|dE/dtau| = |<gamma', nabla_{gamma'} T>| <= C E^2 and dt/dtau >= E/C, so |d log E/dt| <= C. Since int E dtau <= C H and the length is
>= kappa_0, E <= CH/kappa_0 somewhere, hence E <= E_* := (CH/kappa_0) e^{CH} everywhere. This is the only place where the finite height enters
in an essential way.

**(0.4) Lipschitz.** If tau(b,x) >= kappa_0 and d_h(x,y) <= u small, |tau(b,x) - tau(b,y)| <= C u: cut the last piece of length C u off the maximiser; its
end tangent has boost <= E_*, so the cut point is <= y.

**(0.5) Growth.** If p <= q in X_i and tau(b,p) >= kappa_0 then tau(b,q) - tau(b,p) >= C^{-1} d_h(p,q). Let z be the point of the maximiser at distance a
(small constant) before p. On a ball about p, y -> tau(z,y) is smooth and its gradient is a unit timelike vector of bounded boost, so its derivative along
a causal curve is >= c times h-length. This gives the claim for d_h(p,q) <= a'. For larger distance use the first part of the curve and monotonicity;
a causal curve in X_i has h-length <= CH, so the constant only changes by a factor.
The time-reversed statements hold too.

**(0.6) Local causality.** A causal curve has h-length <= C (increase of t), so for P <= Q close together J(P,Q) lies in one chart, and "<=" may be computed there.

## Step 1. Smoothness of the volume

**Lemma.** Let Q0 be a compact set of pairs (P,Q) in R^d x R^d with Q-P future timelike for eta. For g close to eta in C^{k1} and bounded in C^{k0(j)},
(P,Q) -> Vol_g(P,Q) is bounded in C^j(Q0), and g -> Vol_g in C^0(Q0) is C^1 with Lipschitz derivative in the C^{k1} topology. For constant h,
D Vol_eta(h) = -(d/2) c_d tau^{d-2} h(w,w), w = Q-P.

*Proof.* Take (P,Q) near a fixed pair and a fixed partition of unity 1 = chi_P + chi_Q + chi_0, chi_P = 1 near P and supported away from J^-(Q)'s boundary, chi_Q likewise.
- Near P the condition z <= Q is not active: the term is int chi_P(exp_P v) Jac(v) dv over the solid cone in T_P. In a frame depending smoothly on P this is an integral over a
  fixed cone with smooth integrand. Same at Q.
- For chi_0 write z = exp_P(R(1,u omega)), 0<=u<=1, omega in S^{d-2}. The exit value R* solves sigma_g(z,Q)=0 (half squared distance).
  Its R-derivative is <z', grad sigma>, z' future causal and grad sigma null and non-zero on supp chi_0. It vanishes only if both are null and parallel, and then
  P, z, Q lie on one null geodesic, which contradicts tau(P,Q)>0. So R* is smooth in (u,omega,P,Q,g), and the term is an integral over a fixed domain.

The exponential map and sigma_g depend on g smoothly with a finite loss of derivatives, which gives k1 and k0(j). For constant metrics Vol_g = c_d (-g(w,w))^{d/2} exactly; differentiate. QED

By scaling, on pairs at separation ~u in a chart of the class, u^{-d} Vol_g(uP,uQ) is the volume for the metric g(u.), which is C u close to a constant metric in every C^k.

## Step 2. Far elements and closeness in X_2

Fix x in X_1^kappa and an element c_0 with d_h(f_1 c_0, x) <= sigma. Follow the flow of T down and up by a fixed amount inside B_h(x,kappa) and pick elements b, u
there (0.2) with tau_1(b,.), tau_1(.,u) >= 2 kappa_0 on a fixed ball B(x, r_a). By Theorem 3, |tau_1 - tau_2| <= C_2 s^{1/2} on all pairs of elements. So for eps small:

**(2.1)** if f_1 c in B(x,r_a) then tau_2(b,c), tau_2(c,u) >= kappa_0. By (0.3), (0.4) a ball of fixed radius r_b about f_2 c lies in J(f_2 b,f_2 u), so in X_2.

**(2.2)** if c, c' lie in B(x,r_a) for f_1, then d_{h2}(f_2c,f_2c') <= C(d_{h1}(f_1c,f_1c') + s^{1/2}). For c <= c': (0.5) in X_2, Theorem 3, (0.4) in X_1 give
C^{-1} d_{h2} <= tau_2(b,c')-tau_2(b,c) <= tau_1(b,c')-tau_1(b,c) + 2C_2 s^{1/2} <= C d_{h1} + 2C_2 s^{1/2}. In general go through a common lower element at
distance <= C(d_{h1}+sigma).

**(2.3)** The same with 1 and 2 exchanged, for f_2c' within a fixed distance of f_2c, using the ball in (2.1).

(2.2) is the step that rules out a relative boost. It uses the bounded height through E_*.

## Step 3. The local map

Use the class charts at f_1c_0 and f_2c_0 (metric eta at the centre). Choose elements p_0,...,p_{d-1} with
w_j := f_1c_0 - f_1p_j = (j+1) r e_0 + (r/4) e_j + O(sigma), e_j spatial for j>=1, no spatial part for j=0.
For j>i, w_j - w_i has time part (j-i)r and spatial part of length <= (sqrt2/4) r, so all d+1 points form a uniformly timelike chain.
Let w'_j be the same vectors in the chart of X_2. By (2.2) |w'_j| <= C r once s^{1/2} <= r.

On scale r both metrics are eta + O(r), so for uniformly timelike pairs tau_i^2 = -eta(w,w) + O(r^3), and by Theorem 3 the tau_i^2 of the pairs agree to O(r s^{1/2}).
(In X_2 pairs are uniformly timelike because tau_2 >= cr and |w'| <= Cr.) All differences of the chain are controlled, so by polarisation the Gram matrices satisfy

  | eta(w_i,w_j) - eta(w'_i,w'_j) | <= C (r^3 + r s^{1/2}).

|det(w'_0..w'_{d-1})|^2 = |det Gram'| >= (det W)^2 - C r^{2d+1} >= c r^{2d}: with |w'_j| <= Cr this bounds W'^{-1} by C/r. Fix r so small that this holds. This is where r depends on the class only.

Let F_i(y) = r^{-d} (Vol_i(f_i p_j, y))_{j<d}. By Step 1 these are bounded in every C^k on balls of radius ~r, and DF_i has rows proportional to eta(w_j,.), up to O(r),
hence invertible with bounded inverse, on balls B(x,3 theta r), B(f_2c_0, C theta r). By (0.1) |F_1(f_1c) - F_2(f_2c)| <= C eps^{1/2} for every element c in these balls. Define

  Phi_x := F_2^{-1} o F_1  on B(x, 2 theta r).

It is a diffeomorphism onto its image in X_2 (2.1), with Phi_x and its inverse bounded in every C^k. For elements with f_1c in the ball, (2.2) puts f_2c where F_2 is
injective, so

**(3.1)** d_{h2}(Phi_x(f_1c), f_2c) <= C_3 eps^{1/2}. There is no loss here.

## Step 4. The metric estimate

Let g = Phi_x^* g_2, h = g - g_1 on B = B(x,theta r), A = sup_B |h|. ||h||_{C^K(B)} <= C_K. For elements c, c' with f_1c, f_1c' in B at separation about l,
in directions w/l in a fixed small ball about e_0,

**(4.1)** | Vol_{g_1}(f_1c,f_1c') - Vol_g(f_1c,f_1c') | <= C eps^{1/2}
by (0.1), (3.1) and Step 1. (V_2 >= c l^d and coordinates differ by <= C l, so the pair is uniformly timelike for g also.)

*A priori bound.* With both metrics frozen at a point y, (4.1) reads c_d(-g_1(w,w))^{d/2} = c_d(-g(w,w))^{d/2} + O(l^{d+1} + eps^{1/2}). For w/l over a (sigma/l)-dense part of a ball this
determines the quadratic form: A <= C (l + l^{-d} eps^{1/2}) <= 2 C l, as l^{d+1} = eps^{delta(d+1)/2d} >= eps^{1/2} for delta <= d/(d+1); that covers delta < 1/2.

*Improvement.* Put g_t = g_1 + t h. In coordinates scaled by l about y, g_t is within C(l + A) <= C l of the constant metric g_1(y) in C^{k1}, and h is within C l ||h||_{C^{k1+1}} of h(y). By Step 1,

  l^{-d}(Vol_g - Vol_{g_1}) = D Vol_{g_1(y)}(h(y))(w/l) + O( l ||h||_{C^{k1+1}(B)} ).

The left side is <= C l^{-d} eps^{1/2} by (4.1). The main term is -(d/2)c_d tau^{d-2} h(y)(w,w)/l^2, tau ~ 1, and values of a quadratic form on a dense part of a ball of directions determine it. Hence at y, and then on all of B
(points near the boundary of B are within C l of such y, cost l ||h||_{C^1}),

**(4.2)** A <= C_4 ( l^{-d} eps^{1/2} + l ||h||_{C^{k1+1}(B)} ).

Interpolation on a ball of fixed radius: ||h||_{C^{k1+1}} <= C_K A^{1-q}, q = (k1+1)/K. So either A <= 2C_4 l^{-d} eps^{1/2}, or A^q <= 2 C_4 C_K l, that is A <= (C l)^{1/q}.
With l = eps^{delta/2d} the first is C eps^{1/2-delta/2}. The second is C eps^{delta/(2dq)} <= C eps^{1/2} if **K >= d(k1+1)/delta**. So A <= C eps^{(1-delta)/2}.
Interpolating once more, ||h||_{C^m(B)} <= C A^{1-m/K} <= C eps^{1/2-delta} if also **K >= m(1-delta)/delta**.

The bounds B_j are therefore used up to an order linear in (m + d k1)/delta, plus the fixed loss k0. This diverges as delta -> 0, as it must with this method.

## Step 5. Gluing

Cover X_1^kappa by balls B(x_a, theta r/2); by the charts the multiplicity is bounded, whatever the spatial size of X_1. On overlaps of the balls B(x_a, theta r), restricted to a ball of radius theta r/2 around any point y of the cover,
Phi_a - Phi_b (in a chart of X_2) is <= 2C_3 eps^{1/2} on a sigma-dense set and bounded in C^{K+1}. By polynomial approximation on balls of radius sigma,
sup <= C(eps^{1/2} + sigma^{K+1}) <= C eps^{1/2}, and by interpolation the C^{m+1} norm is <= C eps^{1/2-delta}.
Let Phi(y) be the Riemannian centre of mass for h_2 of the points Phi_a(y) with weights chi_a(y). It is a smooth function of the weights and points that returns Phi_a if all points coincide, so
||Phi - Phi_a||_{C^{m+1}} <= C eps^{1/2-delta}, and |Phi - Phi_a| <= C eps^{1/2}. Hence both claims of the theorem hold for Phi.

*Embedding.* D Phi is invertible with bounded inverse, so Phi is injective on balls of a fixed radius R. Suppose Phi(y)=Phi(z), d_{h1}(y,z) >= R. Take elements c, e within sigma of y, z. Then
d_{h2}(f_2c,f_2e) <= C(sigma + eps^{1/2}), and (2.3) gives d_{h1}(f_1c,f_1e) <= C s^{1/2}, a contradiction for small eps. The image is in X_2 by (2.1). QED

## Where each hypothesis is used
- Same C with both order and counts: (0.1). Order alone also in Step 2 through Theorem 3.
- Finite height H: E_* = (CH/kappa_0)e^{CH}. The constant C_* is therefore at least of this kind in H; the theorem says nothing uniform as H -> infinity.
- x in X_1^kappa: elements b, u in Step 2. Nothing is assumed about the position of f_2c in X_2; (2.1) proves it is interior.
- Bounds B_j of high order: only Step 4 and the overlap estimate.
- d >= 2 arbitrary: yes; no step needs d >= 3.
