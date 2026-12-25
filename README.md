# A finite-density version of the causal set Hauptvermutung

`hauptvermutung.pdf` (source: `hauptvermutung.tex`) proves one precise version of the conjecture. **Working draft, version 2, not peer reviewed.**

If one finite causal set embeds faithfully (order exact, interval counts = density x volume up to Poisson-size errors) in two compact regions of bounded geometry at the same density rho, then, with s the discreteness length up to a logarithm:

1. the dimensions agree once both regions are long compared with s (Proposition 9);
2. Lorentzian distances agree up to O(s^(1/2)) with explicit constants (Theorem 3), and up to O(s) in d >= 4 for pairs a fixed proper time apart (Theorem 7; weaker exponents in d = 2, 3);
3. away from the boundary a diffeomorphism onto its image makes the metric tensors agree up to O(s^(1-delta)) in every C^m, for d >= 4 (Theorem 8);
4. Poisson sprinklings are faithful with probability tending to 1 (Theorem 4);
5. for regions without thin parts, equal sprinkling probabilities for all finite orders imply isometry (Corollary 12, Bombelli's conjecture for this class; for d >= 3 this seems to follow already from Braun's theorem).

Not proved: anything about whole non-compact spacetimes at fixed density, metric closeness up to the boundary, or optimal exponents. See the last section.

`numerics/` holds sanity checks of two inputs.
