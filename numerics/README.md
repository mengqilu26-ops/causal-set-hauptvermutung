`python3 check.py` (needs numpy, scipy; about 30 s) checks two inputs of the proof in a 2D conformally curved metric.

- **A.** The relative error of the diamond volume law, divided by r^2, stays bounded (max 0.082), including nearly null pairs.
- **B.** The Lambda needed for faithfulness grows slowly with density: about 8 at rho = 300 and 15 at rho = 30000 (log rho: 5.7 and 10.3). Intervals are sampled, so this is a lower estimate.

Limits: these are sanity checks, not evidence for the whole theorem. In 2D the curvature does not grow under boosts, so A does not test the boost estimate used for d >= 3.
