Sanity checks of two inputs of the proof (numpy, scipy). They do not test the theorems as a whole.

- `check_boost.py` (about 10 s): the diamond volume estimate in d = 3 and 4, for conformally flat metrics and boosts up to gamma = 333. The relative error divided by r^2 stays below 0.15 at every boost; divided by tau^2 it grows like gamma^2, as the proof predicts. Only conformally flat metrics are tested.
- `check_products_4d.py` (about 1 s): the same estimate on R x R x S^2 (d = 4), which is not conformally flat; error/r^2 stays below 0.034 up to gamma = 100.
- `check.py` (about 30 s): the same estimate in d = 2 (max 0.082), and the Lambda needed for faithfulness of sprinklings, about 8 at rho = 300 and 15 at rho = 30000. Intervals are sampled, so this is a lower estimate.
