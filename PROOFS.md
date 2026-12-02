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

## 3. All-$n$ Gauge-Invariant Cluster Expansion & Explicit $m(\beta) > 0$
**Scripts:** [`proofs/final_polymer_bound.py`](proofs/final_polymer_bound.py) (and baseline [`proofs/test_bounds.py`](proofs/test_bounds.py))

- **Construction:** Exact `SU(2)` character expansion $\exp(\frac{\beta}{2}\operatorname{Tr} U) = c_0(\beta)\big(1 + \sum_{j \ge 1/2} (2j+1) a_j(\beta)\chi_j(U)\big)$ with $a_j = I_{2j+1}(\beta)/I_1(\beta)$, paired with:
  - 4-coset 1-in-4 plaquette cover $E(\mathbb{Z}^4) = T^{(0)} \sqcup T^{(1)} \sqcup T^{(2)} \sqcup T^{(3)}$ and exact Clebsch–Gordan edge weights $W_d(\beta)$,
  - Analytical $L^k$ character norms (zero grids), $E_2$ sheet reduction, and greedy hitting-set $\mathbb{Z}_2$ center parity multiplicity ($5^{1/6}$ on $S_{\ge 2}$, $5^{1/4}$ on $S_1$),
  - Exact closed-polymer enumeration for $n \le 13$ ($n=13$ is $0$), $Q_1$-first DP for $n = 14\dots 60$, and 60 interval-certified asymptotic boxes for $n \ge 61$.
- **Result:** Rigorous all-$n$ Fernández–Procacci convergence up to **$\beta_c = 0.132521$** (and asymptotic tail $R < 1$ up to **$\beta_c = 0.179524$**), with an explicit closed-form mass-gap lower bound $m_{\mathrm{closed}}(\beta) > 0$ for all $\beta \in (0, 0.130]$ (e.g., $m_{\mathrm{closed}}(0.130) = 0.004558$, $m_{\mathrm{opt}}(0.130) = 0.026957$).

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




