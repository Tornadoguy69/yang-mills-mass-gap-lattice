# Yang–Mills Mass Gap: 4D Lattice Experiments vs. Formal Existence

> **Numerical evidence, not a proof.**  
> OpenAI's October 2026 Yang–Mills submission proves **existence** (constructing a relativistic Wightman QFT as a scaling limit of 4D Wilson lattice gauge theory), as evaluated in the Yang–Mills committee's [November 10, 2026 assessment (`assessment-1.pdf`)](https://raw.githubusercontent.com/yang-mills-group/YM/main/docs/assessment-1.pdf). Both the **mass gap** and the **uniqueness of the infinite-volume limit** remain open.

This repository archives standalone NumPy lattice simulation outputs comparing pure 4D `SU(2)` Yang–Mills against 4D `U(1)` electromagnetism to illustrate what a physical mass gap looks like numerically—and why strong-coupling proofs still fall short of the continuum scaling window.

![Finite-volume and continuum scaling of U(1) vs SU(2) lattice gauge theory](assets/7_gap_test.png)

## Key Observations

1. **Correlator decay & finite-volume scaling (bigger box, fixed spacing)**
   - Increasing the spatial box size $L$ causes the lowest energy of `U(1)` electromagnetism to drop toward zero right along the massless dispersion curve $2\sin(\pi/L)$ (measured up to $L=12$, i.e., $12^3 \times 24$).
   - `SU(2)` Yang–Mills does not drop toward zero—its lowest energy stays bounded away from zero across $L = 4, 6, 8$ ($\approx 1.1\text{–}1.4$ in lattice units).

2. **Continuum scaling (finer grid, $\beta = 2.3 \to 2.5$)**
   - Raising $\beta$ shrinks the physical lattice spacing $a$: the measured `SU(2)` gap in grid units drops from $\approx 1.30$ ($\beta = 2.3$) to $\approx 1.06$ ($\beta = 2.4$) to $\approx 0.86$ ($\beta = 2.5$).
   - Normalized against the confining scale $\sqrt{\sigma}$ (string tension), the dimensionless ratio $\Delta / \sqrt{\sigma}$ stays flat around $\approx 2.7$, showing the gap scales as physical mass rather than lattice noise.

3. **Why evidence is not a proof**
   - A rigorous Clay Millennium proof must show the gap remains strictly positive all the way to zero lattice spacing ($a \to 0$, $\beta \to \infty$) in an infinite box ($L \to \infty$).
   - Rigorous strong-coupling bounds only hold at tiny $\beta$ ($\beta < 0.011$), whereas the scaling behavior above occurs around $\beta = 2.3\text{–}2.5$.

## Repository Contents

| File | Description |
| :--- | :--- |
| [`assets/7_gap_test.png`](assets/7_gap_test.png) | Side-by-side summary plot: finite-volume scaling (`U(1)` vs `SU(2)`) and continuum scaling (`gap` and `gap / √σ` across $\beta = 2.3\text{–}2.5$, 1200–3000 configurations). |
| [`assets/8_gap_test.mp4`](assets/8_gap_test.mp4) | Animated walkthrough of Euclidean correlator decay, finite-volume scaling (up to $12^3 \times 24$), continuum ratio scaling, and what a full proof still requires. |
| [`assets/6_yangmills_lattice.mp4`](assets/6_yangmills_lattice.mp4) | Toy 2D `SU(2)` lattice visualization ($16\times 16 \to 128\times 128$) showing plaquette energy density and Wilson loop area-law convergence toward a continuum limit (illustrative 2D companion, distinct from the 4D runs above and OpenAI's 4D construction). |

## References

- Yang–Mills Group Assessment 1 (November 10, 2026): [yang-mills-group/YM `docs/assessment-1.pdf`](https://raw.githubusercontent.com/yang-mills-group/YM/main/docs/assessment-1.pdf)
- Yang–Mills Group Repository: [github.com/yang-mills-group/YM](https://github.com/yang-mills-group/YM)
