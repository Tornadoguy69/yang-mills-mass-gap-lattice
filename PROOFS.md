# Rigorous Lattice Yang–Mills Mass Gap & Decoupling Proofs

This document summarizes the verified rigorous mathematical results in [`proofs/`](proofs/) under the standard 4D `SU(2)` Wilson lattice gauge normalization:

$$d\mu_\beta(U) = \frac{1}{Z_\beta} \exp\!\left(\frac{\beta}{2} \sum_{\square} \operatorname{Re}\operatorname{Tr}(U_\square)\right) \prod_e dU_e$$

(where the Monte Carlo continuum-scaling window sits around $\beta \approx 2.3\text{–}2.5$, and the strongest published peer-reviewed strong-coupling bulk mass-gap threshold is Shen–Zhu–Zhu (2023), *Commun. Math. Phys.* **400**(2), 805–851, at $\beta_W < 1/12 \approx 0.08333$).

> **Scope note:** All theorems below are rigorous in their stated regimes (strong coupling in pure 4D `SU(2)`, and large-$\kappa$ $W^\pm$ decoupling in 4D `SU(2)` + frozen adjoint Higgs). The Clay Millennium 4D continuum Yang–Mills mass gap ($\Delta > 0$ uniformly as $a \to 0, \beta \to \infty$ and $L \to \infty$) remains open.

---

## 1. Purely Analytical $W_1$ Chordal Bound: $\beta < 1/3$ (`4×` SZZ 2023)
**Script:** [`proofs/final_w1_analytical.py`](proofs/final_w1_analytical.py)

- **Main Lemma (Zero-Grid Beckmann Proof):** For the single-link von Mises–Fisher measure $\gamma_K(du) \propto e^{\kappa \langle u, e_0\rangle}\, d\sigma_{S^3}(u)$ on $S^3 \subset \mathbb{R}^4$, the chordal/Frobenius Kantorovich–Rubinstein sensitivity satisfies
  $$D_{W_1}^{\mathrm{chord}}(\kappa, \alpha) := \sup_{\|f\|_{\mathrm{Lip}(d_{\mathrm{chord}})} \le 1} \operatorname{Cov}_{\gamma_K}\!\big(f(u),\, \cos\alpha\, u_0 + \sin\alpha\, u_1\big) \le \frac{1}{4}$$
  for **all** $\kappa \in [0, 2]$ and **all** $\alpha \in [0, \pi/2]$ (sharp at $\kappa = 0$).
- **Proof ingredients:** Exact divergence-free Beckmann transport flow on the 4-ball $B^4$ projected onto $S^3$, Cauchy–Schwarz on $B^3$ slices, exact Bessel moment identities, pointwise bounds on $T_1, T_2$, and exact rational SymPy Bernstein polynomial positivity certificates (zero numerical grids, zero quadrature, zero Sinkhorn).
- **Resulting purely analytical mass-gap thresholds:**
  - Raw 18-neighbor links on $\mathbb{Z}^4$: $18(\beta/4) < 1 \implies \mathbf{\beta < \frac{2}{9} \approx 0.22222}$.
  - Temporal axial gauge (14 dynamical neighbors): $14(\beta/4) < 1 \implies \mathbf{\beta < \frac{2}{7} \approx 0.28571}$.
  - **2-Periodic Rod-Packing Spanning Tree Gauge $T_\Lambda$** ($\le 12$ dynamical neighbors everywhere on finite boxes $[0, L-1]^4$): $12(\beta/4) < 1 \implies \mathbf{\beta < \frac{1}{3} \approx 0.33333}$.

---

## 2. Weighted Block-Dobrushin Beyond $\beta = 1/3$: $\beta_c = 0.341931$
**Script:** [`proofs/final_block_dobrushin.py`](proofs/final_block_dobrushin.py)

- **Construction:** Inside the 2-periodic rod-packing spanning tree $T_\Lambda$, partition the remaining dynamical edges $E \setminus T_\Lambda$ into 3-edge open-plaquette blocks (achieving 10 external neighbors per edge on $\mathbb{Z}^4$, and verified 3+2+1 boundary-weighted partitions on finite boxes $L=4, 6$).
- **Result:** Using sequential conditional $W_1$ coupling ($u_1 \to u_2 \to u_3$) with certified remainders $\operatorname{osc}(r_1), \operatorname{osc}(r_2)$ and a certified 1D Beckmann bound $D_{W_1}^{\mathrm{chord}} \le 0.250704$ on $[0, 2.2] \times [0, \pi/2]$, weighted block-Gibbs column-sum contraction proves exponential decay of gauge-invariant correlations ($m(\beta) > 0$) up to **$\beta_c = 0.341931$** (e.g., at $\beta = 0.340$, contraction margin $\varepsilon = 0.007777$ and certified decay rate $m = 0.002342 > 0$).

---

## 3. All-$n$ Gauge-Invariant Cluster Expansion, Mass Gap $m(\beta) > 0$, & String Tension $\sigma(\beta) > 0$
**Scripts:** [`proofs/push_polymer_past_013.py`](proofs/push_polymer_past_013.py) (improving [`proofs/final_polymer_bound.py`](proofs/final_polymer_bound.py) and [`proofs/test_bounds.py`](proofs/test_bounds.py))

- **Construction:** Exact `SU(2)` character expansion $\exp(\frac{\beta}{2}\operatorname{Tr} U) = c_0(\beta)\big(1 + \sum_{j \ge 1/2} (2j+1) a_j(\beta)\chi_j(U)\big)$ with $a_j = I_{2j+1}(\beta)/I_1(\beta)$, paired with:
  - 4-coset 1-in-4 plaquette cover $E(\mathbb{Z}^4) = T^{(0)} \sqcup T^{(1)} \sqcup T^{(2)} \sqcup T^{(3)}$ and exact Clebsch–Gordan edge weights $W_d(\beta)$,
  - Analytical $L^k$ character norms (`F_Lk_exact`, zero grids, root-split `mp.quad` for odd $k$), exhaustive $L_a=4$ sheet lemma (`11,132` clusters, $\max e_2 = 5 \implies b_a \ge 6$), and $Q_1$-first epoch bound (`min h_r` for `f_r=0,1,2`: `{0: 3, 1: 5, 2: 5}`),
  - Exact closed-polymer enumeration for $n \le 13$ ($n=13$ is $0$), vectorized $Q_1$-first DP for $n = 14\dots 68$, and 60 interval-certified asymptotic boxes for $n \ge 69$, plus 4-cube ($n=24, n_{\mathrm{odd}}=32$) and 3-sheet ($n_{\mathrm{odd}}=6$) parity checks.
- **Result:**
  - `final_polymer_bound.py` reached all-$n$ Fernández–Procacci convergence $\beta_c = 0.132521$ (tail $R < 1$ to $0.179524$) and $m_{\mathrm{closed}}(\beta) > 0$ on $(0, 0.130]$.
  - `push_polymer_past_013.py` tightens the all-$n$ Fernández–Procacci threshold to **$\beta_c = 0.144314$** (and asymptotic tail $R_{\mathrm{br}} < 1$ to **$\beta_c = 0.193290$**), certifying both a strictly positive mass gap $m(\beta) > 0$ and Wilson area-law string tension $\sigma(\beta) > 0$ (e.g., at $\beta = 0.1325$: $m = 0.131873, \sigma \ge 0.375293$; at $\beta = 0.1441$: $m = 0.002348, \sigma \ge 0.259284$).

---

## 4. `SU(2)` + Frozen Adjoint Higgs $\kappa$-Dial & Lean 4 Verification
**Scripts:** [`proofs/final_higgs_and_lean.py`](proofs/final_higgs_and_lean.py), [`proofs/test_higgs_dial.py`](proofs/test_higgs_dial.py), [`proofs/YangMillsBounds.lean`](proofs/YangMillsBounds.lean)

- **$(\beta, \kappa)$ Dobrushin Region (`test_higgs_dial.py`):** Closed-form Jeffreys–Pinsker–Bessel Dobrushin proves exponential decay for $\beta < 0.077526$ uniformly for all $\kappa \ge 0$, while exact 1-site TV Dobrushin maps the boundary from $\beta_{\mathrm{TV}}(0) = 0.131029$ down to $\beta_{\mathrm{TV}}(\infty) = 0.087524$.
- **Tightened $W^\pm$ Mass Gap at $\beta = 2.3$ (`final_higgs_and_lean.py`):** Using certified 2D $(s, \psi)$ slice quadrature with exact cellwise remainder bounds, Cov-CS lowers the conditional $W$-sector threshold from $\kappa > 38.0943$ to $18.3770$, and certified 2D $W_1$ branch-and-bound proves $\alpha_W \le 0.999758 < 1$ ($m_W \ge 0.000242 > 0$) down to **$\kappa = 16.50$** over the full coupling disk (near the 1-site KR floor $\sim 14.0$).
- **Standalone Lean 4 (`YangMillsBounds.lean`):** Compiles cleanly in Lean 4.36.0 with zero Mathlib dependencies, zero `sorry`, and zero warnings—machine-verifying 4D $\mathbb{Z}^4$ 18-neighbor geometry, $L=2, 3$ rod-packing tree max degree $12$, $\mathbb{Z}_2$ closed-polymer parity, quaternion/Hopf identities, 8-term plaquette trace expansion, 4-link Weierstrass remainder bounds, exact Barta ODE identities, and rational Dobrushin thresholds.

---

## 5. MK/Tomboulis Decimation, Torus OS Gap, & Conditional Continuum Bridge
**Script:** [`proofs/final_rg_bridge.py`](proofs/final_rg_bridge.py)

- **Convention Alignment:** Matches [`assessment-1.pdf`](https://raw.githubusercontent.com/yang-mills-group/YM/main/docs/assessment-1.pdf) Eq. (3) and (7) exactly ($\beta_{\mathrm{OAI}} = \beta_{\mathrm{ours}}$ for $m=2$ `SU(2)`, one-loop slope $b_* = 11/(3\pi^2) = 0.371511$).
- **4D Migdal–Kadanoff / Tomboulis Decimation & Barrier (Unconditional):** Proves the $b^4$-shift covering multiplicity $b^2$, $b=2$ fixed point $\beta_{\mathrm{MK}}(2) = 1.58914085$, true iterated $T_{\mathrm{MK}}$ collapse into $(0.341931, 0.132521)$ for $\beta < \beta_{\mathrm{MK}}$ (note: MK bounds $Z$, not correlations), and the SymPy large-$\beta$ barrier $a_{1/2}^{\mathrm{MK}} - a_{1/2} = \frac{3(1-r^{-1})}{4\beta^2} + O(\beta^{-3}) > 0$.
- **All-$L$ Periodic Torus & OS Spectral Gap (Unconditional):** Establishes the defect-free interior $V_{\mathrm{int}}$ on periodic tori $T_L^4$ ($L=6,8,10$), uniform all-$n$ polymer convergence on even $L \ge 4$, and Osterwalder–Schrader Hamiltonian spectral gap $\sigma(H_{\mathrm{OS}}) \subset \{0\} \cup [m(\beta), \infty)$ for $\beta \le 0.341931$.
- **Irrelevant-Action Robustness Basins (Unconditional):** Certifies $\mathbb{Z}^4$ Dobrushin column-sum budgets (`max_col_rects = 58`) for adjoint plaquettes $\lambda_{\mathrm{adj}}$ and $1\times 2$ rectangles $\lambda_{\mathrm{rect}}$ plus fundamental–adjoint all-$n$ polymer basins.
- **Conditional Wightman Mass-Gap Theorem:** Isolates the single missing infrared hypothesis $\mathrm{IR}(\beta_{\mathrm{ref}} \to \mathcal{B}_{\mathrm{Dob}} \cup \mathcal{B}_{\mathrm{Poly}})$ at coarse scale $r_* \ge 1$, proving unconditionally that if it holds, OpenAI's phase space collapses to $\mathcal{X} = \{\xi_*\}$, clustering holds uniformly, $H_{\mathrm{OS}}$ has gap $\ge m_{\mathrm{lat}}/r_*$, and Poincaré covariance yields a relativistic Wightman mass gap $M^2 \ge (m_{\mathrm{lat}}/r_*)^2$.

---

## 6. Wave 3 Sharpened Prototypes (Raw `YM` Interface, Odd-$W$ Floor, & Universal Lean 4)
- **Prototype A — Raw `yang-mills-group/YM` Specs & Exact RG Crossover ([`proofs/proto_exact_rg_crossover.py`](proofs/proto_exact_rg_crossover.py)):**
  - Inspected raw Lean specs (`AcceptanceSpec`, `CombinedAcceptance`, `CommonScaleAudit`, `LGTWilsonBridge`, `TwoPointPhysicalObservable`), confirming `beta_submission = 2*beta_lgt = beta_ours` and `b_* = 0.371511`.
  - Showed the *true unprojected* $T_{\mathrm{MK}}$ iteration (partition-function upper bound, not correlation gap) actually shrinks past $\beta_{\mathrm{MK}}(2) = 1.589141$ into $\beta \le 0.341931$ at $r_* = 64$ ($\beta = 2.00$) and $r_* = 128$ ($\beta = 2.30$), whereas Swendsen 1979 `MCRG` ($w=0.25$) empirically crosses at $r_* = 8$ ($\beta_{\mathrm{SD}} = 0.2893 \pm 0.0686$). Contrasted rigorous `m_Dob`/`m_Poly_cl` against empirical $L_t=12$ GEVP gaps at $\beta = 2.30$ ($2^3$: $m_{0^{++}} = 2.691 \pm 0.188$; $3^3$: $m_{0^{++}} = 1.771 \pm 0.095$).
- **Prototype B — Conditional Odd-$W$ Polymer Expansion & Pure 4D Push ([`proofs/final_higgs_polymer_and_push.py`](proofs/final_higgs_polymer_and_push.py)):**
  - At $\beta = 2.3$, worst-case ($\pi$-flux) non-backtracking $W$-walk hits $\kappa = 13.3261$ (below the `14.0` 1-site KR floor), while an exact 4-cube $\pi$-flux spectral bound ($\lambda_{\max} = 16, \kappa_{\mathrm{MF}} = 9.20$) and $4^3 \times 8$ MC locate an adversarial $\pi$-flux $W$-condensation transition between $\kappa = 9.0$ and $8.0$ (while typical $\phi$ remains gapped down to $\kappa = 7.0$, $m_W = 2.264\text{–}3.501$ across $\kappa=2\text{–}16$).
  - Tightened the TV-covariance lemma (`1.5*osc(r)`) on the 16-plaquette 3-block $\mathbb{Z}^4$ partition to push pure 4D `SU(2)` Dobrushin rigorously past `0.341931` to **$\beta_c = 0.346843$** ($m(0.346) \ge 0.000937 > 0$).
- **Prototype C — Universal All-$L$ Lean 4 Formalization ([`proofs/YangMillsUniversal.lean`](proofs/YangMillsUniversal.lean)):**
  - Standalone Lean 4.36.0 (zero Mathlib, zero `sorry`, zero warnings) proving **for all $L \ge 2$ universally**: `rodTree_is_spanning_tree` ($L^4-1$ edges, `Nodup`, spans all $L^4$ vertices, `rodTree_acyclic`), `maxDynamicalNbrs_universal` ($\le 12$ dynamical neighbors on $[0,L-1]^4$), $\mathbb{Z}^4$ 18- and 12-neighbor invariants, $\mathbb{Z}_2$ parity, Barta $m=0/1$ ODE identities, and `conditional_ir_to_wightman_mass_gap`.

---

## 7. Wave 4 Formalization, `ClusterObligation` Bridge, & $\beta_{\max} = 0.354656$ Push
- **Pure 4D `SU(2)` Block-Dobrushin Push to $\beta_{\max} = 0.354656$ ([`proofs/push_past_035.py`](proofs/push_past_035.py)):**
  - Extends SymPy Bernstein positivity certificates to $[0, 2.3]$ (`min(25 dB/du) = 11117/250 > 0`, `min(Q_6(2.3t)) = 37041.54 > 0`), eliminating the `0.250704` grid slack (`D_{W1}^{chord} <= u_3(kappa) <= 1/4` analytically).
  - Replaces `1.5*osc(r)` with a tightened Gronwall covariance-perturbation ODE lemma, hybrid geodesic + straight-chord $B^4$ Step-2 bounds, direct $K_3(\tau)$ Step-3 interpolation, and SymPy MLR proof of $M_2'(y) > 0$.
  - Certifies exponential-decay mass gap uniformly across $\mathbb{Z}^4$, open boxes $L=4, 6$, and periodic $T_4^4 / T_6^4$ interiors up to **$\beta_{\max} = 0.354656$** ($>4.25\times$ SZZ 2023; at $\beta = 0.3540$: `eps = 0.002258`, $m \ge 0.000678 > 0$).
- **Lean 4 Contraction & Bernstein Proof ([`proofs/YangMillsContraction.lean`](proofs/YangMillsContraction.lean)):**
  - 2,966 lines in standalone Lean 4.36.0 (zero Mathlib, zero `sorry`/axiom/`native_decide`/warnings), formally proving the multivariate ring normalizer (`ringExpr_sound`), integer-cleared `ofRat` arithmetic, Beckmann $T_1$/$T_2$ identities, Bessel convergent bounds (`3/14 <= u2 <= I_C <= u3 <= 1/4`), both Bernstein positivity certificates (`dB_du_pos_on_box`, `P6_pos_on_0_2`, `beckmann_joint_le_quarter`), Dobrushin thresholds ($\beta < 2/9$, $2/7$, $1/3$), and mass-gap positivity (`0 < 1 - 3*beta <= -ln(3*beta)`).
- **Raw Oct 28 & Nov 4 `YM` Interface Audit & Lean Bridge ([`proofs/ym_exact_interface_audit.py`](proofs/ym_exact_interface_audit.py), [`proofs/YMBridgeSpec.lean`](proofs/YMBridgeSpec.lean)):**
  - Verified directly against `yang-mills-group/YM`, `submissions`, and `OpenAI-YM-20261104` (`RemainingObligations.lean`, `CompleteOS.lean`, `ClusterKernel.lean`, `november-4-assessment.tex`, `Comparators/Matching/Solution.lean`): Nov 4 `YangMills.perturbativeMatching` resolves **0** IR uniqueness or mass-gap obligations (`ClusterKernel.lean`: *"No rate is asserted"*).
  - `YMBridgeSpec.lean` compiles cleanly in standalone Lean 4.36.0 and proves `exp_clustering_discharges_cluster_obligation`, `phase_variance_collapse_of_factorization`, and `ir_basin_upgrades_completeOS_to_gapped_wightman`, linking our strong-coupling basins directly onto `YMOSBridge.ClusterObligation F` and `completeOS F hCluster`.

---

## 8. Unified Standalone Lean 4 Master Formalization (`YangMillsComplete.lean`)
**File:** [`proofs/YangMillsComplete.lean`](proofs/YangMillsComplete.lean) (`5,951` lines; standalone Lean 4.36.0, zero Mathlib, zero `sorry`, zero warnings, `#print axioms` = `[propext, Classical.choice, Quot.sound]`)

- Unifies `YangMillsUniversal.lean`, `YangMillsContraction.lean`, and `YMBridgeSpec.lean` into one cohesive end-to-end theorem `strong_coupling_conditional_wightman_mass_gap`.
- Upgrades the formally verified Bernstein positivity certificates from $[0, 2]$ to **$[0, 2.3]$** (`25*dB/du >= 11117/250`, `Q_6(2.3*t) >= 37041541119/1000000`, `u_3'' < 0`, `D_{W1}^{chord} <= u_3(kappa) <= 1/4`), paired with universal all-$L \ge 2$ rod-packing tree bounds ($\le 12$ dynamical neighbors), strict $3\beta < 1$ Dobrushin contraction, `ClusterObligationSpec` discharge, phase collapse, and Lorentz-boosted Wightman mass-gap positivity.

---

## 9. Weak-Coupling Fixed-Link Staple Error Audit & Line-41 Time-Smoothing Study
**Notes & Scripts:** [`Fixed-Link-Staple-Errors.md`](Fixed-Link-Staple-Errors.md), [`check_fixed_link.py`](check_fixed_link.py), [`proofs/verify_fixed_link_staple.py`](proofs/verify_fixed_link_staple.py)

- **Audited Weak-Coupling ($\beta \ge 1$) Torus Bounds (`Fixed-Link-Staple-Errors.md`):**
  - Reconstructed and independently verified all underlying Haar and derivative inequalities across $\beta \ge 1$ and periodic tori $L = 4\cdot 2^n \ge 1 + \log \beta$:
    - $z(s) = \frac{2}{\pi}\int_0^\pi \sin^2\theta\, e^{-s(1-\cos\theta)}\, d\theta = e^{-s}\frac{2 I_1(s)}{s}$ (`max diff = 1.148e-41`), two-sided bounds $z(s) \le \sqrt{2/\pi}\, s^{-3/2}$ ($s>0$) and $z(s) \ge \frac{4}{3\pi e} s^{-3/2}$ ($s \ge 1$).
    - Unit-quaternion deficit bound $E(g_1 g_2 g_3 g_4) \le 4 \sum_{i=1}^4 E(g_i)$ (sharp ratio $4.0$ collinear), open-box axial spanning tree ($L^4-1$ edges) + triangular Haar map ($M_o = 3L^4 - 4L^3 + 1$, $M_t = 3L^4 + 1$, $6$ plaquettes/link $\implies z(24s)^{M_t} \le Z_{\mathrm{torus}}(s) \le z(s)^{M_o}$), and side-4 site-reflection chessboard dissemination ($(L/4)^4$ interior blocks, uniform $\log C_0 \le 7248.8425$).
    - Sharp Chebyshev covariance derivative bound $0 \le 1 - (\log Z_1)'(t) \le \frac{3}{2t}$ ($t > 0$), giving global local log-error $R \le \frac{1}{12\beta}(u + u^2)$ ($C_1 = 1/12$), $\|R\|_p \le C_p / \beta$ ($C_p = O(p^2)$), $P(R > \delta) \le C_2 e^{-c\sqrt{\beta\delta}}$ ($C_2 = C_0$, $c = 1/40$ or $1/24$ using $D \le 6\sum E_p$), and Section 3 $L^q$ ($q>1$) and relative-entropy $\mathbb{E}_Q[\min(1,R)] \le C(1+K)/\sqrt{\beta}$ consequences ($\lambda = \sqrt{3}/60$).
    - Verified tightness caveats: $p = \infty$ fails ($D=18$ gives $R(\beta=1000) = 2986.72 = \Theta(\beta)$), and under $H(Q|P) \le K$ alone, $\min(1, R)$ is necessary ($\mathbb{E}_Q[R]$ can remain $\Theta(1)$ while $\mathbb{E}_Q[\min(1,R)] = \Theta(1/\sqrt{\beta})$ is rate-tight).
- **Line-41 Positive-Time Smoothing & State-Density Investigation (`verify_fixed_link_staple.py`):**
  - *Negative results (what fails to control defect concentration uniformly):*
    1. **Fixed lattice time $m = 0,1,2,3$:** Even after $T^m$ smoothing, defect-concentrated states ($E \ge 0.25$) on the exact single-plaquette `SU(2)` transfer matrix blow up in $\|w_m\|_2$ and $\mathrm{KL}(Q_m|P)$ as $\beta \to \infty$ (e.g., $\beta=64$: $\mathrm{KL} = 34.816, 13.258, 0.893$ for $m=0,1,2$), and $\mathbb{E}_{Q_m}[R]$ at $m=1$ grows as $\Theta(\beta)$ (`0.0401 -> 0.159` for $\beta=4..64$).
    2. **Full-slice density & extensive entropy at $t_{\mathrm{phys}} > 0$:** Extensive IR shifts on an $L$-site spatial ring yield $\mathrm{KL}_{\mathrm{slice}} = \Theta(L)$ (`7.173 -> 28.533 -> 113.975` for $L=8,32,128$ at $\beta=64, m=32$), and bounded slice entropy per site $\mathrm{KL}_{\mathrm{slice}}/L$ fails to bound single-site $\mathrm{KL}_{\mathrm{site},0}$ uniformly as correlation length $\xi \sim \beta \to \infty$ (`ratio = 6.94 -> 19.14 -> 40.14`).
    3. **Energy budget $\langle H_{\mathrm{OS}}\rangle \le \Lambda$ & orthogonal eigenstates:** Superposing $M=8$ plaquette defects within budget $\langle H_{\mathrm{OS}}\rangle \le 1$ allows $\|w\|_2$ to grow exponentially in $\beta$ (`1.73e1 -> 2.78e6 -> 4.63e14`), while adversarial eigenstates $\psi_N \perp \Omega$ survive $T^m$ unchanged for all $m$.
  - *Positive results (what survives uniformly):*
    1. **Sharp Orlicz dual norm $\mathbb{E}_P[w(\log_+ w)^2]$:** Young's inequality against $\mathbb{E}_P[\exp(\lambda\sqrt{\beta R})] \le C_0'$ gives $\beta \mathbb{E}_Q[R] \le \frac{4}{\lambda^2}\mathbb{E}_P[w(\log_+ w)^2] + M_\lambda \mathbb{E}_P[e^{\lambda\sqrt{\beta R}}]$ uniformly in $\beta, L$, and $\alpha = 2$ in $w(\log_+ w)^\alpha$ is sharp for the $O(1/\beta)$ rate.
    2. **Uniform smoothing regimes:** Under uniform vacuum overlap $|\langle \psi_0, \Omega\rangle| \ge c_0 > 0$ with $m \ge \log(\beta)/|\log r_1|$, centered observables ($E_p - \langle E_p\rangle$), or physical-scale bounded insertions ($\|\mathcal{O}\|_\infty \le M$ with $\mathbb{E}[\mathcal{O}_{+m}^* \mathcal{O}_{-m}] \ge c_0$), $\|w_m\|_2$, $\mathrm{KL}$, and $\beta\mathbb{E}_{Q_m}[R]$ remain uniformly bounded (`0.1276..0.1344` across $\beta=4..64$).




