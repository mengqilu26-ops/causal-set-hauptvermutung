# A finite-density version of the causal set Hauptvermutung

`hauptvermutung.pdf` (source: `hauptvermutung.tex`) proves one precise version of the conjecture. **Working draft, not peer reviewed.**

If one finite causal set embeds faithfully (order exact, interval counts = density x volume up to Poisson-size errors) in two compact regions of the same dimension d at the same density rho, then:

1. their Lorentzian distances agree on the causal set up to O((log rho / rho)^(1/(2d))), with explicit dependence on size and curvature scale (Theorem 3);
2. Poisson sprinklings are faithful in this sense with probability tending to 1 (Theorem 4);
3. the regions, if they have no thin parts, are close in Lorentzian Gromov-Hausdorff distortion, and isometric in the limit (Theorems 6 and 7).

Not proved: closeness of the metric tensors with a rate, non-compact spacetimes at fixed density, or embeddings of different dimension. See the last section of the paper.

`numerics/` holds sanity checks of two inputs.
