# Yang–Mills Mass Gap: 4D Lattice Experiments vs. Formal Existence

> **Numerical evidence, not a proof.**  
> OpenAI's October 2026 Yang–Mills submission proves **existence** (constructing a relativistic Wightman QFT as a scaling limit of 4D Wilson lattice gauge theory), as evaluated in the Yang–Mills committee's [November 10, 2026 assessment (`assessment-1.pdf`)](https://raw.githubusercontent.com/yang-mills-group/YM/main/docs/assessment-1.pdf). Both the **mass gap** and the **uniqueness of the infinite-volume limit** remain open.

This repository archives standalone 4D NumPy lattice experiments comparing pure `SU(2)` Yang–Mills against `U(1)` electromagnetism—including an adjoint-Higgs interpolation experiment that watches the mass gap close live as Yang–Mills is dialed into electromagnetism—and contrasts numerical scaling with rigorous strong-coupling bounds.

---

## 1. Turning Yang–Mills into Light: Watching the Mass Gap Close

![Turning Yang-Mills into light: watching the mass gap close](assets/9_gap_dial.png)

Using 4D `SU(2)` at $\beta = 2.3$ coupled to a frozen adjoint Higgs field with coupling dial $\kappa$ (500 configurations per point, in $6^3$ and $8^3$ spatial boxes):

- **Pure Yang–Mills side ($\kappa \lesssim 0.75$):** The theory is gapped with no massless photon signal in the photon channel.
- **Intermediate dial ($0.8 \lesssim \kappa \lesssim 1.5$):** A heavy mode appears in the photon channel and steadily drops in energy as $\kappa$ increases (`~2.24` down toward `~1.05` in $6^3$; `~1.01` down to `~0.81` in $8^3$).
- **Electromagnetism limit ($\kappa \gtrsim 2.0$):** The lowest energy lands directly on the finite-volume massless photon dispersion line in both box sizes (`~1.00` for $6^3$ and `~0.77` for $8^3$), showing the mass gap closing into a massless gauge boson.

---

## 2. Finite-Volume & Continuum Scaling (`U(1)` vs. `SU(2)`)

![Finite-volume and continuum scaling of U(1) vs SU(2) lattice gauge theory](assets/7_gap_test.png)

1. **Finite-volume scaling (bigger box, fixed spacing):**
   - Increasing spatial box size $L$ causes the lowest energy of `U(1)` electromagnetism to drop toward zero along the massless curve $2\sin(\pi/L)$ (measured up to $L=12$, i.e., $12^3 \times 24$).
   - Pure `SU(2)` Yang–Mills stays gapped across $L = 4, 6, 8$ ($\approx 1.1\text{–}1.4$ in lattice units).

2. **Continuum scaling ($\beta = 2.3 \to 2.5$):**
   - Raising $\beta$ shrinks the lattice spacing $a$: the measured `SU(2)` gap in grid units drops from $\approx 1.30$ ($\beta = 2.3$) to $\approx 1.06$ ($\beta = 2.4$) to $\approx 0.86$ ($\beta = 2.5$).
   - **Correction to the `~2.7` label in `7_gap_test.png` / `8_gap_test.mp4`:** The string-tension shortcut plotted in those earlier media files was off by $1.6\times\text{–}3\times$. Using published `SU(2)` string-tension ($\sqrt{\sigma}$) values instead yields dimensionless ratios $\Delta / \sqrt{\sigma} \approx 3.5$ and $3.9$, matching the known continuum ratio $\approx 3.78$.

3. **Rigorous strong-coupling bounds vs. the scaling window:**
   - A full Millennium proof must keep the gap strictly positive down to $a \to 0$ ($\beta \to \infty$) in an infinite box ($L \to \infty$).
   - Our initial strong-coupling bound reached $\beta < 0.011$ (shown in `8_gap_test.mp4`); a tightened argument improved this $5\times$ to $\beta < 0.056$ (still below the best published rigorous bound of $0.083$ from 2023, and far below the $\beta = 2.3\text{–}2.5$ scaling window).

---

## Repository Contents

| File | Description |
| :--- | :--- |
| [`assets/9_gap_dial.png`](assets/9_gap_dial.png) | 4D `SU(2)` ($\beta=2.3$) + frozen adjoint Higgs dial ($\kappa = 0\text{–}6$) in $6^3$ and $8^3$ boxes (500 configs/point), watching the gap close onto the massless photon lines. |
| [`assets/7_gap_test.png`](assets/7_gap_test.png) | Side-by-side finite-volume (`U(1)` vs `SU(2)`) and continuum scaling plot (1200–3000 configs; see correction note above on the plotted $\Delta/\sqrt{\sigma}$ shortcut). |
| [`assets/8_gap_test.mp4`](assets/8_gap_test.mp4) | Earlier animated walkthrough of correlator decay, finite-volume scaling (up to $12^3 \times 24$), and proof requirements (pre-correction snapshot). |
| [`assets/6_yangmills_lattice.mp4`](assets/6_yangmills_lattice.mp4) | Toy 2D `SU(2)` lattice visualization ($16\times 16 \to 128\times 128$) showing plaquette energy density and Wilson loop area-law convergence toward a continuum limit (illustrative 2D companion, distinct from the 4D runs above and OpenAI's 4D construction). |

## References

- Yang–Mills Group Assessment 1 (November 10, 2026): [yang-mills-group/YM `docs/assessment-1.pdf`](https://raw.githubusercontent.com/yang-mills-group/YM/main/docs/assessment-1.pdf)
- Yang–Mills Group Repository: [github.com/yang-mills-group/YM](https://github.com/yang-mills-group/YM)
