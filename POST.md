# Draft Post — 4D Yang–Mills Mass Gap Experiments & Rigorous Bounds

OpenAI's Yang–Mills proof only covers **existence** (constructing a relativistic Wightman QFT as a scaling limit of 4D Wilson lattice gauge theory) — the **mass gap** and uniqueness of the infinite-volume limit are still open (per the Yang–Mills committee's Nov 10 & Nov 25 assessments: [`yang-mills-group/YM`](https://github.com/yang-mills-group/YM)).

So I tested it myself with 4D NumPy lattice simulations, built a live "dial" turning Yang–Mills into electromagnetism, and pushed the rigorous math + Lean 4 proofs as far as they would go:

### 1. Numerical 4D Lattice Experiments
- **Bigger box (`U(1)` vs `SU(2)`):** As the box grows (`L = 4..12`), electromagnetism's lowest energy drops toward zero right along the massless photon curve $2\sin(\pi/L)$. Pure `SU(2)` Yang–Mills stays gapped (`~1.1–1.4` in lattice units).
- **Finer grid (`β = 2.3 → 2.5`):** The `SU(2)` gap shrinks in grid units (`1.30 → 1.06 → 0.86`), and against published `SU(2)` string-tension ($\sqrt{\sigma}$) values the physical ratio $\Delta / \sqrt{\sigma}$ lands at **`3.5`–`3.9`** (matching the known continuum value **`3.78`**; an earlier shortcut label of `2.7` in my initial plot was off by `1.6×–3×`).
- **Watching the mass gap close (`9_gap_dial.png`):** Adding a frozen adjoint Higgs field at $\beta = 2.3$ gives a dial $\kappa$ that continuously turns `SU(2)` into `U(1)`. On the pure Yang–Mills side ($\kappa \lesssim 0.75$) there's no photon at all. As $\kappa$ turns up, a heavy mode appears, drops in energy, and by $\kappa \approx 2$ lands right on the massless-photon line in both $6^3$ and $8^3$ boxes — while the $W^\pm$ modes stay heavy (and we proved rigorously that conditioned on $\phi$, $W^\pm$ stays gapped down to $\kappa = 16.50$, hitting an adversarial $\pi$-flux condensation wall around $\kappa \approx 8\text{–}9$).

### 2. Pushing the Rigorous Proof & Lean 4 Formalization
Numerical evidence isn't a proof — to solve the Millennium Problem you need the gap to stay $> 0$ all the way to $a \to 0$ ($\beta \to \infty$) in infinite volume.

- **Pure 4D `SU(2)` strong-coupling mass gap:** My first rigorous bound only worked at $\beta < 0.011$, and the best peer-reviewed bulk bound (Shen–Zhu–Zhu 2023) is $\beta < 1/12 \approx 0.0833$. Using a divergence-free Beckmann transport proof on $S^3$ (formalized with SymPy Bernstein certificates), Barta's inequality ($\lambda_1 \ge 3$), and a 2-periodic rod-packing spanning tree gauge ($\le 12$ dynamical neighbors instead of $18$), we proved:
  - **$\beta < 1/3 \approx 0.3333$** (`4×` SZZ 2023) — **machine-checked in standalone Lean 4** (zero Mathlib, zero `sorry`, universal for all box sizes $L \ge 2$).
  - **$\beta \le 0.354656$** (`>4.25×` SZZ 2023) — via weighted 3-edge open-plaquette block-Dobrushin + Gronwall covariance bounds.
  - **$\beta \le 0.144314$** — via all-$n$ gauge-invariant Fernández–Procacci polymer expansion (tail $R_{\mathrm{br}} < 1$ to `0.193290`), certifying both an explicit mass gap $m(\beta) > 0$ and Wilson area-law string tension $\sigma(\beta) > 0$.
- **Weak-coupling fixed-link staple error bounds (`β ≥ 1`, `L ≥ 1 + log β`):** [`Fixed-Link-Staple-Errors.md`](Fixed-Link-Staple-Errors.md) & [`proofs/verify_fixed_link_staple.py`](proofs/verify_fixed_link_staple.py) establish uniform $L^p$ control ($\|R\|_p \le C_p / \beta$) and stretched-exponential tails $P(R > \delta) \le C_2 e^{-c\sqrt{\beta\delta}}$ via chessboard reflection positivity, while pinning down what fails and survives for reconstructed low-energy states: fixed lattice-time smoothing, bare energy budgets $\langle H_{\mathrm{OS}}\rangle \le \Lambda$, and extensive slice entropy $\Theta(L)$ do not prevent defect concentration in $L^q$, whereas the Orlicz dual $\mathbb{E}_P[w(\log_+ w)^2]$ sharply preserves $O(1/\beta)$.
- **Bridging to OpenAI's Lean Specs (`YMBridgeSpec.lean`):** Auditing `yang-mills-group/YM` directly confirms that both the Oct 28 existence proof and Nov 4 perturbative matching leave `ClusterObligation F` without a decay rate and leave `σ(H)` without a gap. We formally proved the conditional upgrade showing that if the missing infrared RG step flows from OpenAI's unit-scale action into our strong-coupling/irrelevant-operator robustness basin, `ClusterObligation F` is discharged, phase multiplicity collapses to a single vacuum, and the Wightman Hamiltonian acquires a positive mass gap.

So we pushed the rigorous lattice threshold >30× past where I started (0.011 → 0.3547) and machine-checked the core geometry, contraction, and conditional Wightman bridge in Lean 4 — while pinning down the exact remaining infrared gap between $\beta = 0.3547$ and the $\beta \sim 2.3 \to \infty$ scaling regime.

Repo (simulations, charts, Python/SymPy proofs, and Lean 4 formalizations):
https://github.com/Tornadoguy69/yang-mills-mass-gap-lattice
