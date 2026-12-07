# Checkpoint: Route 1, Adversarial Exterior $\partial B$, Route 2, and Resolvent / $K$-Bound Search

- **Branch:** `scratch/positive-time-defect-suppression` (built from `083fe58`, continued from `7b6c208`)
- **Status:** **NO BREAKTHROUGH YET** — frozen-boundary local conditioning on $B|\partial B$ is ruled out; the new **Resolvent / Beurling-Deny Bridge** unconditionally eliminates the $|\phi|$ spectral-spillout obstruction and closes both `(S)` and buffered $\langle f, B_R^{(m)} f\rangle$ conditionally on $K := \operatorname{ess\,sup}_x (G_\lambda V_\beta)(x)$; however, proving uniform boundedness of $K$ in $(\beta, L)$ remains open at the $j \ge J$ relaxation step in $L^\infty(\mu)$.
- **Verified Scripts (all exit 0, `< 45s`, zero circular assumptions, $\ell > 0$ and $a(\beta)$ kept strictly distinct):**
  - [route_local_quadratic.py](file:///D:/yang-mills-mass-gap-lattice/proofs/route_local_quadratic.py) (`0.91s`)
  - [route_adversarial_ext.py](file:///D:/yang-mills-mass-gap-lattice/proofs/route_adversarial_ext.py) (`9.91s`)
  - [audit_route_checkpoint.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_route_checkpoint.py) (`23.79s`)
  - [k_resolvent_bound.py](file:///D:/yang-mills-mass-gap-lattice/proofs/k_resolvent_bound.py) (`11.39s`)
  - [k_worst_start_probe.py](file:///D:/yang-mills-mass-gap-lattice/proofs/k_worst_start_probe.py) (`40.95s`)
  - [audit_k_resolvent.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_k_resolvent.py) (`33.17s`)

---

## 1. Exact Route 1 Failure Location

Target inequality: $\beta M_R^{(2)} \le C_1 I + C_2 (\ell H_L)^2$ on $L^2(\mu)$, starting from the 2-slab representation $B_R^{(m)} = T_\mu^{m-1} M_R^{(2)} T_\mu^{m-1}$ and exact pointwise bounds:
$$R_e \le \frac{u_e + u_e^2}{12\beta} \quad (u_e = \beta D_e, \text{ max verified ratio } 0.499770), \qquad 0 \le D_e \le 6 E_\star(e).$$

1. **Exact first step requiring $H_L$ over $I$:**
   Using $M_R^{(2)} \ge 0$ entrywise and $\theta$-symmetry,
   $$|\langle \phi, \beta M_R^{(2)} \phi \rangle| \le \langle |\phi|^2, \beta (M_R^{(2)} 1) \rangle_{L^2(\mu)} = \int |\phi(u)|^2 \, \beta \, \mathbb{E}[R_e \mid U_{+1} = u] \, \mu(du).$$
   On $\phi = 1$, RP bounds $\beta \mathbb{E}_{\mathrm{vac}}[R_e] \le C_0 = O(1)$, whereas on defect slices $u_{\mathrm{def}}$ with $D_e \ge c_0 > 0$, $\beta \mathbb{E}[R_e \mid U_{+1} = u_{\mathrm{def}}] = \Theta(\beta^2) \to \infty$. Thus no vacuum multiple $C_1 I$ can control $\beta M_R^{(2)}$.

2. **Proved Unconditional Local Block Lemma ($B|\partial B$):**
   Decomposing $\phi = c_0 1 + \phi_\perp$ on $L^2(\mu_{B|\partial B})$ where $H_{B|\partial B} 1 = 0$ and $H_{B|\partial B} \ge \Delta_{B|\partial B} > 0$ on $\{1\}^\perp$,
   $$\beta M_{R,B|\partial B}^{(2)} \le \bigl(C(\partial B) + 1\bigr) I_B + \frac{\|\tilde{g}\|_2^2 + \|\beta M_R\|_2}{(\ell \Delta_{B|\partial B})^2} (\ell H_{B|\partial B})^2, \qquad C(\partial B) := \beta \mathbb{E}_{B|\partial B}[R_e].$$
   (Confirmed exact on 48-state $2O \subset SU(2)$: `tight_slack_min_eig = 1.00e+00 >= 0` across $\beta \in \{2, 6, 8\}$.)

3. **Exact Route 1 stall point:**
   Fluctuations $\phi_\perp$ are controlled unconditionally by $(\ell H_{B|\partial B})^2$, **except** the conditioned ground-state constant $C(\partial B)$ at $H_{B|\partial B} \Omega_{B|\partial B} = 0$: for favorable $\partial B$ ($S_{\mathrm{sp}} = 4I$), $C(\partial B) < 2$; for frustrated $\partial B$ ($S_{\mathrm{sp}} = 2I, 0$), $C(\partial B) = \Theta(\beta^2)$ (`16.5044` and `77.7294` at $\beta = 8$ on $2O$). Eliminating $C(\partial B)$ is impossible inside $B|\partial B$ without global $H_L$ paying for $\partial B$.

---

## 2. Adversarial Exterior $\partial B$ Construction & Exact Scope

- **Construction:**
  - Minimal 4D $SU(2)$ block $B_{\min} = \{e=(x_0,1), V(x_0), V(x_0+e_1)\}$ with $U_1(x_0+e_2) = -I$ and all other exterior $\partial B_{\min}$ links set to $+I$, enforcing $\pi$-flux $\Phi(\partial B_{\min}) = -I$ through $p_{12,+}$. Pointwise, $|A_e| = |2I + a_5 + a_6| \le 4 \implies D_e \ge 10$ deterministically.
  - Full-neighborhood 9-spatial-link block $B_9$ (all 6 staples $S(e)$ strictly dynamical inside $B_9$): global spatial action minimum $S_{s,\min} = 1.988685$ occurs at $D_{e,\mathrm{sp}} = 5.6204$ (constrained $\min_{D_{e,\mathrm{sp}} \le 2} S_s \ge 3.3346$).
- **What it rigorously breaks:**
  Frozen-boundary local quadratic control $\beta M_{R,B|\partial B}^{(2)} \le C_1 I_B + C_2 (\ell H_{B|\partial B})^2$. Exact Peter-Weyl continuous $SU(2)$ quadrature on $B_{\min}$ confirms $\|(I - T_{B|\partial B})\Omega\| = 2.68 \times 10^{-16}$ while $\mathbb{E}[D_e] = 10.2696$ and $\beta \langle \Omega, M_{R,B}^{(2)} \Omega \rangle = 81.1730 = 0.31708\,\beta^2$ at $\beta = 16$ (analytic lower bound $\ge (100/432)\beta^2 - O(\beta \log \beta)$); 4D cylinder Gibbs sampling on $B_9$ gives $\beta \mathbb{E}[R_e] = 242.8744 = 0.23718\,\beta^2$ at $\beta = 32$.
- **Does it break global `(G)` or weaker spectral-cutoff `(S)` on $T_L^4$?** **NO.**
  - *UV flip ($r = a(\beta)$):* Exact gauge-invariant event $E_{\mathrm{UV}}$ + Haar-preserving involution $U_1(e') \mapsto -U_1(e')$ proves $\langle \Psi_{\mathrm{UV}}, T_\mu \Psi_{\mathrm{UV}} \rangle \le e^{-(4-8\delta)\beta}$, so $\langle (\ell H_L)^2 \rangle \ge (4-8\delta)^2 \beta^2 (\ell / a(\beta))^2 \gg \Theta(\beta^2)$. Breaks lattice-unit linear/cutoff variants ($a H_L$), **not** `(G)` or `(S)`.
  - *Thick smooth $SU(2)$ core ($r = R a \le \ell$) & flat $\mathbb{Z}_2$ twist on $T_{16}^3$:* Smooth dipole/tube gives $\beta R_e \sim \beta^2 (a/r)^8$ (`1.310e-03` at $R=4, \beta=16$) beaten by $\langle (\ell H_L)^2 \rangle \sim \beta^2 (\ell/r)^2$ (`1.432e+02`); flat $\mathbb{Z}_2$ twist gives $D_e = 0, S_s = 0$.
  - *Defect-vacuum mixing $\Psi_\varepsilon$ & exact 512-state $Q_8^3$ spectral projections:* RP bound $\|\beta M_R^{(2)} 1\|_2 \le \sqrt{\mathbb{E}_{\mathrm{vac}}[(\beta R_e)^2]} = O(1)$ keeps the cross term $O(\varepsilon)$; $Q_8^3$ projections onto $\operatorname{Ran} \mathbf{1}_{[0,\Lambda]}(H_L)$ stay $\le 0.1589$ across $\beta \le 4$.
- **Exact first condition to break vs. protect `(G)` and `(S)`:**
  - *Break:* Construct $\Psi \in L^2(\mu)$ with $\sqrt{\langle H_L^2 \rangle} = o(\beta/\ell)$ (or $\le \Lambda$) yet $\mathbb{P}_\Psi(D_e \ge c_0) \gg \beta^{-2}$ ($\mathbb{E}_\Psi[u_e^2] \to \infty$).
  - *Protect:* Prove a dynamical-boundary local energy inequality bounding $\mathbb{E}_\Psi[u_e^2]$ by $\langle \Psi, (C_1 I + C_2 (\ell H_L)^2)\Psi \rangle$ without $L^3$ blowup.

---

## 3. Route 2 Results (Weaker $\operatorname{Ran} \mathbf{1}_{[0, \Lambda]}(H_L)$ Form)

Two materially different ideas were tested and audited:

- **Route 2A — Feynman-Hellmann Plaquette Energy-Density Identities:**
  - *Verified exact on 512-state $Q_8^3$ ($\beta = 2$):* $\mathbb{E}_n[S_{\mathrm{slab}}] - \mathbb{E}_{\mathrm{vac}}[S_{\mathrm{slab}}] = \frac{d}{d\beta}(a(\beta) E_n(\beta))$ and scalar-sector off-diagonal $\langle 1, M_{S_{\mathrm{slab}}}^{(1)} \Phi_n \rangle = -(1 - \lambda_n/\lambda_0)\langle \frac{d}{d\beta}\log \Omega, \Phi_n \rangle_\mu$ (`LHS = RHS = -0.090233` at $i=11$).
  - *Exact interacting breakdown:* Works in free 4D lattice gauge theory only via mode dispersion $|g_k|^2/\omega_k^{\mathrm{phys}} = a(\beta)/L^3$. Stalls in interacting 4D $SU(2)$ at:
    1. uncontrolled $E_n'(\beta)$ and off-diagonal $O(\sqrt{L^3}/\beta)$ from $\frac{d}{d\beta}\log \Omega$,
    2. $L^3$ single-link concentration for non-translation-invariant $\Psi \in \operatorname{Ran} \mathbf{1}_{[0,\Lambda]}(H_L)$,
    3. quadratic $(\beta E_p)^2$ second moment not controlled by first moment $\langle \beta E_p \rangle$ (bimodal counterexample: $\langle \beta E_p \rangle = 1$, $\langle (\beta E_p)^2 \rangle = \beta$).

- **Route 2B — $0 \le K$ Positivity & Beurling-Deny $|\phi|$ Contraction:**
  - *Verified exact on $Q_8^3$:* $\langle |\phi|, (I - T_\mu)|\phi| \rangle = 0.112512 \le \langle \phi, (I - T_\mu)\phi \rangle = 0.150398$.
  - *Exact failure location:* Taking $|\phi|$ ejects the state from $\operatorname{Ran} \mathbf{1}_{[0,\Lambda]}(H_L)$ ($\langle (a H_L)^2 \rangle$ jumps `0.0459 -> 0.1155`, UV weight `0.118539`), and reducing to the linear form bound $\beta M_R^{(2)} \le C_1 I + C_2 a(\beta)^{-1}(I - T_\mu)$ fails on $\Theta(\beta^2)$ defects without a global defect-to-energy bound.

---

## 4. Exact Verified State & Single Next Step (Post-Route 2)

- **Verified state at `7b6c208`:**
  - Frozen-boundary local conditioning on $B|\partial B$ is **ruled out** (`route_adversarial_ext.py`, `audit_route_checkpoint.py`).
  - Both global `(G)` $\beta M_R^{(2)} \le C_1 I + C_2 (\ell H_L)^2$ and spectral-cutoff `(S)` $\langle \Psi, \beta R_e \Psi \rangle \le C(\Lambda, \ell)$ remain **open** (unbroken by local lifts, unproved by Route 1/2A/2B).

---

## 5. Resolvent / Beurling-Deny Bridge & Uniform-$K$ Stage (`7b6c208+`)

Audited in [k_resolvent_bound.py](file:///D:/yang-mills-mass-gap-lattice/proofs/k_resolvent_bound.py), [k_worst_start_probe.py](file:///D:/yang-mills-mass-gap-lattice/proofs/k_worst_start_probe.py), and [audit_k_resolvent.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_k_resolvent.py) on full periodic 4D $SU(2)$ Wilson theory with $P = T_\mu = e^{-a H_L}$ and evolving exterior (zero circularity).

### 5.1 What is Proved Unconditionally

1. **Sharp Deterministic Ceiling ($0 \le V_\beta(x) \le 3\beta^2$):**
   Let $f(t) := \log Z_1(t)$ so $0 \le f'(t) = I_2(t)/I_1(t) < 1$, and $a_e(D) = \sqrt{36 - 2D} \in [0, 6]$ for $D \in [0, 18]$, with $6 - a_e(D) = 2D/(6 + a_e(D)) \le D/3$. Then
   $$R_e = |f(\beta a_e) - f(6\beta) + \tfrac{\beta D_e}{6}| \le \frac{u_e}{6} \le 3\beta, \qquad V_\beta(x) := \beta \mathbb{E}_{4D}[R_e(0) \mid U_{-1} = x] \in [0, 3\beta^2],$$
   and the constant $C = 3$ is asymptotically sharp ($\lim_{\beta\to\infty} R_e(18)/\beta = 3$).
2. **Exact Resolvent / Beurling-Deny Bridge (Conditional Only on $K$):**
   For fixed physical $\lambda > 0$, define $G_\lambda := a \sum_{j\ge 0} e^{-\lambda a j} P^j = a(I - e^{-\lambda a} P)^{-1} \ge a I$ on $L^2(\mu)$, and $K := \operatorname{ess\,sup}_x (G_\lambda V_\beta)(x)$.
   - *Weighted Schur (Stollmann-Voigt, no division by $V_\beta$):* $\|V_\beta^{1/2} G_\lambda V_\beta^{1/2}\|_{2\to 2} \le K$.
   - *$C^*$-identity & conjugation:* With $T = G_\lambda^{1/2} V_\beta^{1/2}$, $\|G_\lambda^{1/2} V_\beta G_\lambda^{1/2}\|_{2\to 2} = \|T^* T\| \le K \implies V_\beta \le K G_\lambda^{-1} = K \bigl(\tfrac{1-e^{-\lambda a}}{a} I + \tfrac{e^{-\lambda a}}{a}(I - P)\bigr) = K \tfrac{I - e^{-a(\lambda I + H_L)}}{a}$.
   - *Beurling-Deny without $|\phi|$ spillout:* Since $G_\lambda^{-1}$ has non-positive off-diagonal kernel $-(e^{-\lambda a}/a)P(x, y) \le 0$ and $(1 - e^{-a(\lambda + E)})/a \le \lambda + E$ for $E \ge 0$, for every $\phi \in L^2(\mu)$:
     $$|\langle \phi, \beta M_R^{(2)} \phi\rangle_\mu| \le \langle |\phi|^2, V_\beta\rangle_\mu \le K \langle |\phi|, G_\lambda^{-1} |\phi|\rangle_\mu \le K \langle \phi, G_\lambda^{-1} \phi\rangle_\mu \le K \langle \phi, (\lambda I + H_L)\phi\rangle_\mu.$$
   - *Simultaneous Closure (given $K$):* Closes both `(S)` for $\Psi \in \operatorname{Ran}\mathbf{1}_{[0,\Lambda]}(H_L)$ ($\le K(\lambda + \Lambda)\|\Psi\|_2^2$, and $\le K(\lambda + \Lambda)e^{2a\Lambda}\|\Psi\|_2^2$ for $\phi = e^{a H_L}\Psi$) and buffered $\|\beta B_R^{(m)}\|_{2\to 2} \le K \max\bigl(\lambda, \tfrac{1}{2(m-1)a}\bigr) \le K\bigl(\lambda + \tfrac{1}{2 e (m-1) a}\bigr)$ for $m \ge 2$.
3. **Exact Shift Identity & Short-Time $0 \le j < J$ Budget:**
   By Markovianity of the 4D Gibbs measure across $U_{j-1}$ and time-translation invariance, $(P^j V_\beta)(x) = \beta \mathbb{E}_{4D,\infty}[R_e(t=j) \mid U_{-1}=x]$ (with $R_e(t=j)$ using staples in $\{j-1, j, j+1\}$). Splitting $K = K_{<J} + K_{\ge J}$ gives
   $$K_{<J}(x) := a \sum_{j=0}^{J-1} e^{-\lambda a j} (P^j V_\beta)(x) \le 3 a J \beta^2.$$
   Boundedness $K_{<J} = O(1)$ requires **$a(\beta) J(\beta) \beta^2 = O(1)$** (ruled out for $a=1$ or $a=\beta^{-p}$ with $p<2$ even at $J=1$; satisfied under 4D $SU(2)$ 1-loop AF $a(\beta) = c_a e^{-b_0 \beta}$ with $b_0 = 3\pi^2/11 \approx 2.691710$ up to $J(\beta) \le o(e^{b_0\beta}/\beta^2)$, forcing physical cutoff time $\tau_J = a J = O(\beta^{-2}) \to 0$).
4. **Hard Lower-Bound Obstruction for $J = o(\beta^{1/2})$ & Uniform $E_{\mathrm{UV}}$ Suppression:**
   - Smooth non-wrapping $R$-scale wavepackets ($A_0 \le \pi$, radius $R = 10J$, $L \ge 2R$) have smooth decay action $O(R^2) \ll O(R^3)$ flattening, giving $(P^J V_\beta)(x) = \Theta(\beta^2 J^{-4}) \to +\infty$ for any $J(\beta) = o(\beta^{1/2})$.
   - Haar involution $U_1(0, e') \mapsto -U_1(0, e')$ proves $P_{4D}(U_0 \in E_{\mathrm{UV}} \mid U_{-1}=x) \le e^{-(4 - 8\delta)\beta}$ uniformly in $x$, hence $\langle \Psi, \mathbf{1}_{E_{\mathrm{UV}}}\Psi\rangle_\mu \le e^{2a\Lambda - (4-8\delta)\beta}\|\Psi\|_2^2$ for $\Psi \in \operatorname{Ran}\mathbf{1}_{[0,\Lambda]}(H_L)$.

### 5.2 What is Only Numerical

- **Exact 512-state $Q_8^3$ Transfer Matrix ($\beta = 2, 4$):** Verifies $V_\beta \le K G_\lambda^{-1}$ (also with zero-masked $V_\beta$), $|\Psi|$ UV spill bypass ($\Psi: 9.12\times 10^{-31} \to |\Psi|: 0.2374$ at $\beta=2, a=0.5$), buffered $B_R^{(m)}$, and exact shift identity ($\le 4.86\times 10^{-16}$ vacuum-future, $\le 1.80\times 10^{-14}$ periodic $T=128$).
- **Dynamical Periodic 4D $SU(2)$ Kennedy-Pendleton Heatbath ($4^3 \times 16$, $6^3 \times 16$, $6^3 \times 24$, $8^3 \times 12$, $\beta \in \{2,4,8,16\}$, evolving exterior):**
  - $u^*$, $B_9$, $K\times K$ center-vortex sheets/slabs, `pi_strip_edge`, and `full_3d_frust` all spike at $j=0$ ($u^*$: `73.763` on $6^3\times 16$ at $\beta=16$, $\approx 0.288\beta^2$) and relax to $O(1)$ (`0.12–0.55`) by $j=1$ (by $j=3$ even from copied-slice init), while non-wrapping smooth wavepackets at $L=8$ decay slowly at $\sim e^{-4\omega_k j}$.
  - $K_{\mathrm{proxy}}(u^*)$ at $\beta=16$ blows up at $a=1$ (`73.854`), drops to `0.608` at $a=\beta^{-2}$, and `0.322` (`1.48e-17` on $j=0..5$) under AF $a = e^{-b_0\beta}$.
- **Low-Energy Overlaps ($4^3 \times 12$, $6^3 \times 12$, $\beta \in \{2,4,8,16\}$):** Vacuum (`0.240–0.538`), smeared GEVP (`0.124–0.580`), Polyakov (`0.125–0.592`), and UV-biased `f_bias` (`0.174–0.542`) for $m=0,1,2$ all stay $O(1)$, confirming that $L^\infty$ (`ess sup_x`) failure does not refute `(S)` or buffered $\langle f, B_R^{(m)} f\rangle$.

### 5.3 What is Still Open & Next Step

- **Exact Missing Inequality / Stall Point:** Uniformly bounding $K(\lambda) = \operatorname{ess\,sup}_x (G_\lambda V_\beta)(x)$ — specifically $\sup_{x,L}(P^j V_\beta)(x) \le C_{\mathrm{rel}}$ for $j \ge J$ in the AF regime $J \gg \beta^{1/2}$ with $a J \beta^2 = O(1)$. Conditioning on arbitrary $x$ breaks slice reflection positivity and translation invariance; $L^2 \to L^\infty$ mixing requires the circular mass gap plus $\exp(O(\beta L^3))$ ($\|P(x,\cdot)/\mu\|_2$ max $= 1442.68$ already on $1^3$ $Q_8^3$); and converting global action preference for flattening wrapping waves/patches into an entropy-controlled Peierls bound uniform in $(x, L)$ without $L^3/R^3$ volume blowup remains unproved.
- **Single Next Step:** Either **(A)** replace the $L^\infty$ ($\operatorname{ess\,sup}_x$) hypothesis in Stollmann-Voigt by an **energy-weighted / localized relative form bound** on $G_\lambda^{1/2} V_\beta G_\lambda^{1/2}$ directly against $I + H_L$ (avoiding macroscopic $H_L \sim L^3/a$ slices), **or (B)** pivot the main proof out of unbounded $\operatorname{Ran}\mathbf{1}_{[0,\Lambda]}(H_L)$ into Class I uniformly bounded physical-scale smeared observables.

---

## 6. Independent Audit: Novelty Attribution, Analytic $B_{\min}$ Obstruction, and Fixed-Energy Dirichlet / Tail Routes

Audited [NOTE_NOVELTY_AND_BLOCK.md](file:///D:/yang-mills-mass-gap-lattice/proofs/NOTE_NOVELTY_AND_BLOCK.md), [analytic_frozen_block_proof.py](file:///D:/yang-mills-mass-gap-lattice/proofs/analytic_frozen_block_proof.py), [probe_fixed_energy_dirichlet.py](file:///D:/yang-mills-mass-gap-lattice/proofs/probe_fixed_energy_dirichlet.py), and [audit_fixed_energy_dirichlet.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_fixed_energy_dirichlet.py) (zero mass-gap assumption, physical cutoff $\Lambda/\ell$ and $a(\beta)$ kept strictly distinct).

### 6.1 What is Proved Unconditionally

1. **Novelty Attribution and Exact Delta of $B_{\min}$ (`NOTE_NOVELTY_AND_BLOCK.md`):**
   - *Prior art & disclaimers:* Frustrated-exterior single-link badness (`staple sum = -4I`, $\beta_W = \beta$, $U_e \to -I$, $p_0$ bad w.p. $\to 1$) is explicitly credited to Bhattacharjee–Bhattacharya–Lockwood–Romanov (`2610.00341v5`, Fig. 19(b) & §12.5, pp. 117, 119, 124–126); novelty is also disclaimed for standard Stollmann–Voigt / Beurling–Deny absorption (§5) and the multireflection bounds in [Fixed-Link-Staple-Errors.md](file:///D:/yang-mills-mass-gap-lattice/Fixed-Link-Staple-Errors.md).
   - *Purely analytic two-slab obstruction (`B_min`, zero quadrature, zero Peter–Weyl):* With spatial staples fixed to $a_1=a_2=a_3=+I$, $a_4=-I$ ($A_{\mathrm{sp}}=2I$) and dynamical temporal staples $a_5, a_6 \in SU(2)$, the triangle inequality gives $a_e = |2I + a_5 + a_6| \le 4 \implies D_e = (36 - a_e^2)/2 \ge 10$ pointwise everywhere on $B_{\min}$. Combining $6 - a_e - (36 - a_e^2)/12 = (6 - a_e)^2/12 \ge 1/3$ on $[0, 4]$ with $f(t) = \log Z_1(t) \le t$ ($t \ge 0$) and $f(6\beta) \ge 6\beta - \frac{3}{2}\log(6\beta) - \log(3\pi e/4)$ ($\beta \ge 1/6$) proves pointwise
     $$R_e \ge \frac{1}{3}\beta - \frac{3}{2}\log(6\beta) - \log\!\left(\frac{3\pi e}{4}\right),$$
     hence $(\ell H_{B|\partial B})^2 \Omega_{B|\partial B} = 0$ while $\beta \langle \Omega_{B|\partial B}, M_{R, B|\partial B}^{(2)} \Omega_{B|\partial B} \rangle_{\mu_{B|\partial B}} \ge \frac{1}{3}\beta^2 - O(\beta \log \beta)$ (strictly $> 0$ for $\beta \ge 29$).
2. **Dirichlet-Form Comparison, Small-Angle Lemma, and Obstructions (`probe_fixed_energy_dirichlet.py`, `audit_fixed_energy_dirichlet.py`):**
   - *Gauge invariance & small-angle lemma:* $V_\beta$, $P$, $Q_e$, $Q_{e,\rho}$, and $M_R^{(2)}$ commute with $G_L$ and preserve $L^2_{\mathrm{gi}}(\mu)$. For the gauge-invariant ball update $Q_{e,\rho}$ ($|x_e - x_e'| \le \rho \in (0, 2]$), $|\Delta_{x_e\to x_e'}(\frac{\beta}{2}S_s + \beta S_t)| \le 3\beta\rho$ implies $K(x,y)/K(x',y) \le e^{3\beta\rho}$, $\Omega(x')/\Omega(x) \le e^{3\beta\rho}$, and $P(x,y)/P(x',y) \le e^{6\beta\rho}$, yielding the exact Cauchy–Schwarz bridging bound
     $$\mathcal{E}_{Q_{e,\rho}}(\psi, \psi) \le (1 + e^{3\beta\rho})^2 \mathcal{E}_P(\psi, \psi) \le 2(1 + e^{6\beta\rho}) \mathcal{E}_P(\psi, \psi).$$
     *(Audit flag: `probe_fixed_energy_dirichlet.py` lines 339 & 349 wrote $(1 + e^{6\beta\rho})$ / $(1 + e^{12\beta})$, omitting the $2 e^{3\beta\rho}$ cross term / factor of $2$; corrected and verified in `audit_fixed_energy_dirichlet.py`.)* Choosing $\rho \sim \beta^{-1/2}$ or fixed $\rho < b_0/6 \approx 0.4486$ beats 1-loop AF $a(\beta) = c_a e^{-b_0\beta}$ ($b_0 = 3\pi^2/11 \approx 2.691710$).
   - *Exact Dirichlet comparison failure:* For full $Q_e$ ($\rho = 2$), $6 > b_0$ and $12 > b_0$, so $C_{\mathrm{comp}} a(\beta)\beta^2 \sim \beta^2 e^{(12-b_0)\beta} \to +\infty$; $\mathcal{E}_{\nabla_e}/\mathcal{E}_P = +\infty$; upgrading $Q_{e,\rho} \to Q_e$ stalls on multimodal/frustrated $x_{e^c}$; and $Q_B$ leaves $\tilde{V}_B(x_{B^c}) := \mathbb{E}_\mu[V_\beta \mid x_{B^c}]$ uncontrolled without $O(L^3)$ sweeps or a mass gap.
3. **Full-Range Tails, Row-Bound vs 2-Slice Separation, and Stationary $\mu$ vs Torus $\mu_T$:**
   - Layer-cake $V_\beta = \int_0^{3\beta^2} \mathbf{1}_{A_v}\,dv$ with $R_e \le \min(u_e/6, C_1(u_e+u_e^2)/\beta)$ and $|\langle \psi, \beta M_R^{(2)} \psi\rangle_\mu| \le \langle \psi, V_\beta \psi\rangle_\mu$.
   - Under only $E_P(\psi,\psi) \le a\Lambda$ with $a = \beta^{-p}$ ($0 < p < 2$), mixing $1$ with fast-healing 1-link $u^*$ gives $\langle \psi, V_\beta \psi\rangle_\mu = \Theta(\beta^{2-p}) \to +\infty$ whereas $|\langle \psi, \beta M_R^{(2)} \psi\rangle_\mu| = O(\beta^{-p/2}) \to 0$.
   - Exact finite-$T$ periodic torus identity: $\beta \mathbb{E}_{4D,T}[R_e(j) \mid U_{-1}=x] = (P^j (\beta M_R^{(2)}) P^{T-j-2})_{xx} / (P^T)_{xx}$. *(Audit flag: `probe_fixed_energy_dirichlet.py` line 596 replaced $\beta M_R^{(2)}$ by multiplication $V_\beta$; that fails at finite $T$ and agrees only as $T \to \infty$.)*

### 6.2 What is Only Numerical

- `analytic_frozen_block_proof.py` (`0.42s`, exit 0): `sympy` symbolic identities, 50-digit `mpmath` Bessel checks across $\beta \in [1/6, 1000]$ (e.g. $\beta=29$: $\min R_e = 9.059554 \ge 0.071036$; $\beta=500$: $166.058532 \ge 152.800068$), and `10,005` $SU(2)^2$ staple pairs ($a_e \in [0, 4]$, $D_e \in [10, 18]$).
- `audit_fixed_energy_dirichlet.py` (`33.58s` standalone, exit 0; note `40.80s` timed-assert fail under parallel CPU load against its `< 35s` budget):
  - *Exact 512-state $Q_8^3$:* $\max_{\mathrm{gi}\perp 1}\mathcal{E}_{Q_e}/\mathcal{E}_P = 1/\Delta_{\mathrm{lat}}(P)$ grows `1.7461 -> 4.2554 -> 32.6320 -> 245.2204` ($\beta=1,2,4,6$); finite-$T$ conditional check at $\beta=2.0$ matches $M_R^{(2)}$ to `3.9e-16` at $T=8$ while $V_\beta$-substitution errs by `8.280e-02`; $\|\Pi_\Lambda V_\beta \Pi_\Lambda\| \ge \|\Pi_\Lambda \beta M_R^{(2)}\Pi_\Lambda\|$ (`0.1589 -> 0.0124` vs `0.1589 -> 0.0096` for $\beta=1..8$) and $u^*$-mix separation at $\beta=8$ (`<V>=0.3033` vs `<bM_R>=0.0045`).
  - *Free massless 4D lattice QED ($a\Lambda = 0.25$):* $L$-independent localized $\langle \beta E_p\rangle$ excess (`0.0000e+00`, `3.5895e-05`, `6.0334e-05` at $L=16,32,64$).
  - *Wavepacket scaling ($u_e \gg 1, D_e \ll 1$):* plane-wave $D_e \sim R^{-2}$ gives $\beta R_e \sim R^{-4.04}$ ($\beta^2 j^{-4}$ tail), distinct from 3D dipole $D_e \sim R^{-4}$ ($\beta R_e \sim R^{-8.24}$).
  - *4D $SU(2)$ $6^3 \times 12$ heatbath ($\beta = 4, 8, 16$):* $A_{\mathrm{sp}}=0$ wavepacket $\tilde{V}_e$ (`0.460 -> 0.450 -> 0.839`) and $u^*$ 2-slice healing (`V(u*)=77.315`, `P(D(+1)>2)=0.143` at $\beta=16$).

### 6.3 Status After Dirichlet / Tail Audit

- Under AF $a(\beta) = c_a e^{-b_0\beta}$, neither `(S)` nor `(G)` is refuted, yet Dirichlet comparison and full-range Schur tail routes fail to close them without $L^3$ or a circular mass gap (leading directly to Section 7's midpoint + quadratic pressure route).

---

## 7. Independent Audit: Midpoint + Quadratic Pressure Closure of 1-Link `(S)` (and Global `(G)`), vs. Open Multi-Link Elimination

Audited [Wilson-Midpoint-Equivalence.md](file:///D:/yang-mills-mass-gap-lattice/Wilson-Midpoint-Equivalence.md), [Wilson-Defect-Pressure.md](file:///D:/yang-mills-mass-gap-lattice/Wilson-Defect-Pressure.md), [Wilson-Quadratic-Pressure.md](file:///D:/yang-mills-mass-gap-lattice/Wilson-Quadratic-Pressure.md), and [audit_wilson_pressure_closure.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_wilson_pressure_closure.py) (`29.19s`, exit 0; zero mass-gap assumption).

### 7.1 What is Proved Unconditionally (1-Link Target `(S)` and Global `(G)` Closed Along Bounded $a\beta^2$)

1. **Midpoint Equivalence (`Wilson-Midpoint-Equivalence.md`):**
   - For any bounded nonnegative time-reflection-even two-slab insertion $B = \beta R$ ($b = \|B\|_\infty \le 3\beta^2$), $W(x) = \mathbb{E}[B \mid X_0=x]$, $A(f) = \langle f, W f\rangle_\mu$, $Q(f) = \mathbb{E}[B \overline{f(X_-)} f(X_+)]$, and any unit $f \in \operatorname{Ran}\Pi_\Lambda = \operatorname{Ran}\mathbf{1}_{[0,\Lambda]}(H_L)$ (complex or real), $d_\pm = f(X_\pm) - f(X_0)$ gives $\mathbb{E}[B|d_\pm|^2] \le \delta := 2b(1 - e^{-a\Lambda}) \le 6 a\Lambda\beta^2$ and
     $$|Q(f) - A(f)| \le 2\sqrt{\delta A(f)} + \delta.$$
   - Defining $U = \|\Pi_\Lambda W \Pi_\Lambda\|$ and $J = \|\Pi_\Lambda (\beta M_R^{(2)}) \Pi_\Lambda\|$, this yields $J \le U + 2\sqrt{\delta U} + \delta$, $U \le (\sqrt{\delta} + \sqrt{J + 2\delta})^2$, and (by self-adjointness of $\Pi_\Lambda(\beta M_R^{(2)} - W)\Pi_\Lambda$) $\|\Pi_\Lambda(\beta M_R^{(2)} - W)\Pi_\Lambda\| \le 2\sqrt{\delta U} + \delta$. No fractional transfer power $P^{1/2}$ or density domination is required.
   - Using $D_e \le 10 \sum_{p\in\mathrm{star}(e)} E_p$ (sharply $\le 6\sum E_p$) and $(\sum_{i=1}^6 q_i)^2 \le 6\sum_{i=1}^6 q_i^2$, $W$ is majorized by spatial plaquette terms $\beta E_p + (\beta E_p)^2$ plus one-sided conditional temporal expectations $\mathbb{E}[\beta E_p + (\beta E_p)^2 \mid X_0]$.
2. **Perron Pressure Criterion & Linear Plaquette Closure (`Wilson-Defect-Pressure.md`):**
   - Inserting $\exp(asB)$ on a two-step block gives symmetric, pointwise-positive, compact kernel $T_s^{(2)}$; its Perron pressure $C_s = (\log \rho(T_s^{(2)}) - 2\log\rho(T))/a \ge 0$ equals $\lim_{m\to\infty}\frac{1}{(m/2)a}\log(Z_{\mathrm{line}}(m)/Z_0(m))$ along even block counts $m/2$ (avoiding any signed-trace ambiguity if $T_s^{(2)}$ has negative eigenvalues).
   - With $D = (\exp(asB)-1)/(as) \ge B$ and $d = \|D\|_\infty \le b e^{asb}$, $\psi$-conjugation gives $T_s^{(2)}/\rho^2 \cong P^2 + as Q_D$, so on unit $f \in \operatorname{Ran}\Pi_\Lambda$, $Q_D(f) \le \frac{e^{aC_s} - e^{-2a\Lambda}}{as} =: q$, and midpoint equivalence yields $\mathbb{E}[B|f(X_0)|^2] \le A_D \le (\sqrt{\delta_D} + \sqrt{q + 2\delta_D})^2$ uniformly whenever $C_s$ and $ab$ are bounded.
   - For positive linear sums $B_{\mathrm{lin}} = \sum_j c_j \beta E_{p_j}$, 3D spatial chessboard dissemination ($N_s = (L/4)^3$, $L = 4\cdot 2^k \ge 1+\log\beta$) and the rectangular $L^3 \times m$ free-energy sandwich ($M_t = 3V + 1$, $M_o = 3V - 3L^2 m - L^3 + 1$, $M_t - M_o = 3L^2 m + L^3$) close $C_s \le C' s$ uniformly whenever $a\beta$ is bounded.
3. **Quadratic Defect Pressure Closure of 1-Link `(S)` (`Wilson-Quadratic-Pressure.md`):**
   - On $L^3 \times m$ ($L = 4\cdot 2^k \ge 1+\log\beta$, $m = 4\cdot 2^j \to \infty$, $\beta \ge 1$), set $u_p = \beta E_p \in [0, 2\beta]$, $v_p = u_p + u_p^2 \le (1+2\beta)u_p$, and $Z_\epsilon = \int \exp(-\sum_p u_p + \epsilon\sum_p v_p)$ for $0 \le \epsilon(1+2\beta) \le 1/4$ (preserving $-\sum u_p + \epsilon \sum v_p \le -\frac{3}{4}\sum u_p$ and $Z_\epsilon \ge Z_W(\beta)$).
   - **Site-plane RP (vs. Link-plane RP):** Conditioning on links inside two opposite site hyperplanes leaves every plaquette in one closed half and splits boundary-plane factors symmetrically; since $E_p$ is real and orientation-reversal invariant, $Z_\epsilon$ satisfies **site-plane RP** in all four directions (for $k=0, L=4$, 1D temporal site-reflection across $m/4 = 2^j \ge 2$ blocks still yields $N = m/4 = V/4^4$ disjoint copies; for $k \ge 1$, 4D site reflections give $N = (L/4)^3(m/4)$ strict interiors), whereas link-plane RP fails for $\epsilon > 0$.
   - Site-RP chessboard yields $\mathbb{E}_\epsilon[e^{u_p/4}] \le [Z_W(\beta/2)/Z_W(\beta)]^{1/N} \le C_0'$ uniformly via the rectangular free-energy bound ($1 + (3/L + 1/m)\log\beta = O(1)$), and $(u+u^2)e^{-u/4} \le 9.776528$ bounds $\frac{d}{d\epsilon}\log Z_\epsilon = \sum_p \mathbb{E}_\epsilon[v_p] \le K V$, hence $\log(Z_\epsilon/Z_0) \le K V \epsilon$.
   - Disseminating the single-link time-line $\prod_{r=0}^{m/2-1} e^{asB(t=2r+1)}$ in 3 spatial directions ($N_s = (L/4)^3$, `star(e)` interior copies disjoint with multiplicity $1$) with $\epsilon = cas$ and fixed $s > 0$ satisfying $cas(1+2\beta) \le 1/4$ gives $C_s \le 2\cdot 4^3 K c s$ uniformly. Along any trajectory with $a\beta^2$ bounded (in particular AF $a(\beta) = c_a e^{-b_0\beta}$), $ab = O(a\beta^2)$ is bounded and the midpoint+pressure criterion closes the **1-link `(S)` target**: $\|\Pi_\Lambda (\beta M_R^{(2)})\Pi_\Lambda\| = O_\Lambda(1)$, i.e. $\|\Pi_\Lambda M_R^{(2)}\Pi_\Lambda\| = O_\Lambda(\beta^{-1})$ (note `Wilson-Quadratic-Pressure.md` writes $O_\Lambda(\beta^{-1})$ for $M_R^{(2)}$ without the leading $\beta$ factor), with norm difference $o(1)$ vs $W$ if $a\beta^2 \to 0$.
4. **Global Form Extension Without $\Pi_\Lambda$ (`beta M_R^{(2)} <= C_1 I + C_2 H_L` and Global `(G)`):**
   - Independently verified that `Wilson-Quadratic-Pressure.md`'s Perron bound **also extends globally** to all $f \in L^2_{\mathrm{gi}}(\mu)$ without $\Pi_\Lambda$:
     - On all of $L^2(\mu)$, $P^2 + as Q_D \le e^{aC_s} I \implies Q_D \le \frac{e^{aC_s}-1}{as} I + \frac{1}{as}(I - P^2)$.
     - Since $B \le D$ pointwise and $M_B = \beta M_R^{(2)}$, $Q_D$ have nonnegative kernels, $|\langle f, \beta M_R^{(2)} f\rangle_\mu| \le \langle |f|, Q_D |f|\rangle_\mu$. Because $P^2$ is a symmetric Markov operator with nonnegative kernel, Beurling–Deny gives $\langle |f|, (I - P^2)|f|\rangle_\mu \le \langle f, (I - P^2) f\rangle_\mu \le 2a \langle f, H_L f\rangle_\mu$ on $L^2_{\mathrm{gi}}(\mu)$ ($P = e^{-a H_L}, H_L \ge 0$), yielding globally without $\Pi_\Lambda$:
       $$|\langle f, \beta M_R^{(2)} f\rangle_\mu| \le C_1 \|f\|_2^2 + \frac{2}{s}\langle f, H_L f\rangle_\mu$$
       (which uses only $a\beta$ bounded, hence holds along $a\beta^2$ bounded, and implies global `(G)` $\pm \beta M_R^{(2)} \le (C_1 + \frac{1}{s\ell}) I + \frac{1}{s\ell}(\ell H_L)^2$ for any fixed $\ell > 0$).
     - Similarly, for the midpoint operator $W$ itself, using $\delta_D(f) = 2d\langle f, (I - P)f\rangle_\mu \le 2da\langle f, H_L f\rangle_\mu$ and $2\sqrt{\delta_D A_D} \le \frac{1}{2}A_D + 2\delta_D$ extends $W \le C_1'' I + C_2'' H_L$ globally on $L^2_{\mathrm{gi}}(\mu)$ whenever $a\beta^2$ is bounded (needed for $da = O(a\beta^2)$).
   - *(Audit note: `Wilson-Quadratic-Pressure.md` line 46 cites `check_quadratic_pressure.py`, which is not in the repository; all combinatorial, analytic, and finite-system checks were independently verified in `proofs/audit_wilson_pressure_closure.py`.)*

### 7.2 What is Only Numerical (`audit_wilson_pressure_closure.py`, `29.19s`, exit 0)

- **Part 1 (Midpoint & Majorant Constants):** Sharp pointwise verification $\beta R_e \le 0.0424(u_e + u_e^2)$ ($\beta \in [1, 1024]$), $\sup_{u\ge 0}(u+u^2)e^{-u/4} = 9.776528$ at $u = 7.5311$, and $Q_8^3$ complex/real cutoff verification of $U$, $J$, and $|Q - A|$ bounds ($\beta = 1, 2, 4$).
- **Part 2 (Combinatorics, Site-RP vs Link-RP, & Perron Limit):** Explicit open-box axial-gauge peeling ($4^3\times 8$, $8^3\times 12$) for $M_t, M_o$; uniform free-energy bound $\sup \frac{1}{N}\log(Z_W(\beta/2)/Z_W(\beta)) \le 6785.988$; $8^3\times 8$ disjoint interiors ($N=16$ single plaquettes, $192$ disjoint `star(e)` plaquettes with multiplicity $1$); exact $4\times 3$ $\mathbb{Z}_2$ counterexample ($\beta=2, \epsilon=0.6$) showing link-plane RP fails ($\mathbb{E}[\mathrm{Poly}_1 \mathrm{Poly}_0] = -0.3156 < 0$) while site-plane RP holds ($\lambda_{\min} = 8.327\times 10^{-17} \ge 0$); and $Q_8^3$ ($a = 1/\beta^2, s = 0.02$) Perron trace convergence as $m = 4\cdot 2^j \to 2048$ (`err <= 8.9e-16`), global $Q_D \le C_1 I + \frac{2}{s}\frac{I-P}{a}$ PSD check, and $\|\Pi_\Lambda M_R^{(2)} \Pi_\Lambda\| = 0.15889 \to 0.05374 \to 0.00968$ ($\beta = 1, 2, 4$).
- **Part 3 (Multi-Link Elimination Test):**
  - *4D $SU(2)$ $4^3\times 4$ heatbath ($\beta=8,16,32,64$):* $\mathbb{E}[\beta R_e] = 0.2445, 0.2337, 0.2413, 0.2307$ ($c_{\mathrm{vac}} > 0$), so $\mathbb{E}_{\mathrm{vac}}[\sum_{e\in\Omega} R_e] = \Theta(|\Omega|/\beta)$ (for $3\cdot 16^3$ spatial links at $\beta=64$: `44.30`; for a physical block $|\Omega| \sim (\ell/a)^3$: $\to +\infty$).
  - *$Q_8^3$ multi-link scaling ($\beta=2.0, a=0.25, s=0.02$):* $C_s(\Omega)$ for $k=1,2,3$ links grows linearly `0.00538 -> 0.01077 -> 0.01617` (`1 : 2.002 : 3.005`); integrating out $(U_0, U_1)$ generates a $U_2$-dependent non-Wilson loop coupling (`Z(+-I) = 4.04396e+01` vs `Z(+-i,j,k) = 1.63012e+01`, ratio `2.481`).
  - *4D chessboard tiling ($L=32$):* 1 link gets $1/N_s = 1/512$, while 1 link per block ($M=512$ links) loses the $512$ dissemination factor ($C_s$ scales as $\Theta(L^3)$).

### 7.3 What Subtracting the Vacuum Mean Does vs. What Still Remains Open for Multi-Link / RG Blocking

- **What subtracting the vacuum mean / free-energy counterterm DOES:** Replacing $R_e$ by $\tilde{R}_e := R_e - \mathbb{E}_{\mathrm{vac}}[R_e]$ (absorbing $\mathbb{E}_{\mathrm{vac}}[\sum_{e\in\Omega} R_e] = \Theta(|\Omega|/\beta)$ into the vacuum partition function / additive free-energy counterterm) removes the extensive $O(|\Omega|/\beta)$ vacuum drift so $\mathbb{E}_{\mathrm{vac}}[\sum_{e\in\Omega} \tilde{R}_e] = 0$.
- **What STILL REMAINS OPEN (not fixed by subtracting the vacuum mean):**
  1. **Loss of $1/N_s$ chessboard factor & extensive fluctuations:** Eliminating $M \sim N_s$ links across side-4 blocks exhausts spatial chessboard dissemination ($N_s \to N_s/M \to 1$), making the chessboard pressure scale as $\Theta(M) = \Theta(L^3)$ (or $\Theta((\ell/a)^3)$ per physical block). Centering $\tilde{R}_e$ also sacrifices nonnegativity (preventing direct nonnegative chessboard tilting) and still leaves extensive vacuum fluctuations ($\sim \sqrt{|\Omega|}/\beta \sim (\ell/a)^{3/2}/\beta \to \infty$ as $a \to 0$) uncontrolled without connected cumulant / renormalization cancellation.
  2. **Non-Wilson multi-link couplings & broken iteration:** Integrating out $\ge 2$ adjacent links generates non-Wilson multi-plaquette interactions, violating the single-plaquette Wilson structure required to re-apply `Wilson-Quadratic-Pressure.md` at RG blocking step $k \ge 1$.
  3. **Exact Next Open Problem:** Replace naive $O(|\Omega|/\beta)$ volume summation of the 1-link `(S)` bound by a genuine multi-link / RG blocking control (e.g. Balaban-style small/large-field polymer expansion with running $\beta_{\mathrm{eff}}$ and local counterterms) controlling connected multi-link cumulants without assuming a mass gap.

---

## 8. Independent Audit: Sharp Absolute One-Link Obstruction & Signed / Centered Layer Probe

Audited [Wilson-Absolute-Layer-Obstruction.md](file:///D:/yang-mills-mass-gap-lattice/Wilson-Absolute-Layer-Obstruction.md) and [audit_absolute_layer_and_signed.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_absolute_layer_and_signed.py) (`14.86s`, exit 0; zero mass-gap assumption).

*(Audit note on missing cited files: `Wilson-Absolute-Layer-Obstruction.md` cites `Wilson-Energy-Form-and-Parallel-Layer.md` (line 40, for the $N = L^3/4$ middle-slice parallel layer) and an unnamed companion script (line 46). Neither file is present in the repository; all geometric and analytic steps of the proof were independently verified in [audit_absolute_layer_and_signed.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_absolute_layer_and_signed.py).)*

### 8.1 What is Proved Unconditionally (`Wilson-Absolute-Layer-Obstruction.md`)

1. **Unique Outer Link & Conditional $S^3$ Density (Step 1):**
   - For a link $e$ at $x_0$ in direction $\mu=0$ on a 4D periodic torus of side $L \ge 4$, the parallel opposite edge $e' = (x_0 + \hat{1}, 0)$ occurs once in $A_1$ ($\nu=1, +1$) and zero times in $A_2, \dots, A_6$.
   - Conditioning on all links other than $e'$, the six plaquettes incident to $e'$ give conditional Haar density proportional to $\exp(\lambda \, q_{e'} \cdot n)$ on $S^3$ with $0 \le \lambda \le 6\beta$. Because left/right multiplication by fixed unit quaternions and quaternion inversion are orthogonal transformations on $S^3$, $A_1$ obeys the exact same conditional density family with the same $\lambda \le 6\beta$ (and possibly rotated direction).
2. **Layer-Cake Cap Domination, MLR, and Uniform Conditional Lower Bound on $D$ (Step 2):**
   - With $S = A_2 + \dots + A_6$ and $D_5 = \sum_{2 \le i < j \le 6}(1 - A_i \cdot A_j) \ge 0$, $|S| \le 5/2$ forces $D \ge 5/2$, while $|S| > 5/2$ gives $D = D_5 + (5 - |S|) + |S|(1 - A_1 \cdot v) \ge \frac{5}{2}(1 - A_1 \cdot v)$ with $v = S/|S|$ fixed under conditioning.
   - For fixed $\lambda$, the layer-cake representation of $\exp(\lambda q \cdot n)$ writes the density as an integral of superlevel geodesic caps centered at $n$; their intersection with the test cap $\{1 - A_1 \cdot v < K/\beta\}$ is maximized when $n = v$. On the aligned cap, the likelihood ratio in $y = 1 - A_1 \cdot v$ is decreasing in $y$, so the cap probability increases with $\lambda$ and is bounded above by its value at $\lambda = 6\beta$.
   - Using the $S^3$ Haar deficit density $\frac{2}{\pi}\sqrt{y(2-y)}$ ($y \in [0, 2]$) and $z(6\beta) \le \sqrt{2/\pi}(6\beta)^{-3/2}$, for $\beta \ge K+1$ the interval $y \in [K/\beta, (K+1)/\beta]$ (where $y \le 1$) has numerator $\ge \frac{2}{\pi} e^{-6(K+1)} \sqrt{K}\beta^{-3/2}$, yielding
     $$\mathbb{P}(D \ge M/\beta \mid \text{all except } e') \ge 12\sqrt{\frac{3}{\pi}}\sqrt{K}\,e^{-6(K+1)} =: c_1 > 0 \qquad \bigl(K = \tfrac{2M}{5},\; \beta \ge \beta_0 \ge K + 1\bigr).$$
3. **Analytic Two-Regime Lower Bound on $R_e = |G(D)|$ (Step 3):**
   - Put $k = 6$, $x = \sqrt{k^2 - 2D}$, $F(t) = \log \int_{S^3} e^{t q_0}\,d\mathrm{Haar}(q)$, and $G(D) = F(\beta x) - F(\beta k) + \beta D/k$. Using $F'(t) \ge 1 - C/t$ for all $t > 0$ (asymptotic limit $\sup_{t > 0} t(1 - F'(t)) = 3/2$; `audit_absolute_layer_and_signed.py` checks `1.499625 < 1.5011` up to $t = 10^3$ and sets $C_{\mathrm{use}} = 1.6$, $M = \max(1, 8 C_{\mathrm{use}} k) = 76.80$):
     - **Regime 1 ($D \in [M/\beta, 9]$, $\beta \ge 1$):** Using $\sqrt{1-z} \le 1 - z/2 - z^2/8$ ($0 \le z \le 1$) and $-\log(1-z) \le 2z$ ($0 \le z \le 1/2$) with $z = 2D/k^2 \le 1/2$,
       $$G(D) \le -\frac{\beta D^2}{2k^3} + \frac{2C}{k^2}D \le -\frac{\beta D^2}{4k^3} \le -\frac{M^2}{4k^3 \beta} =: -\frac{c_0}{\beta}.$$
     - **Regime 2 ($D \in [9, 18]$):** From $x - k + D/k = -\frac{k}{2}(1 - x/k)^2 \le -\frac{3 - 2\sqrt{2}}{4}k < -k/32$, $F(\beta x) \le \beta x$, and $F(\beta k) \ge \beta k + \log c - \frac{3}{2}\log(\beta k)$ ($c = \frac{4}{3\pi e}$),
       $$G(D) \le -\frac{\beta k}{32} + \frac{3}{2}\log(\beta k) - \log c \le -\frac{\beta k}{64} \qquad (\beta \ge \beta_0 \text{ sufficiently large}).$$
   - Hence $\mathbb{P}_W(R_e \ge c_0/\beta \mid \text{all except } e') \ge c_1$, proving the $O(1/\beta)$ bound in [Fixed-Link-Staple-Errors.md](file:///D:/yang-mills-mass-gap-lattice/Fixed-Link-Staple-Errors.md) is sharp without independence assumptions. Passing to the stationary vacuum by the finite-spatial-volume transfer limit ($T \to \infty$, bounded continuous $R_e$) gives $\mathbb{E}_{\mathrm{vac}}[\sum_{e \in \text{layer}} R_e] \ge c N/\beta$ (diverging as $a^{-3}/\beta$ for a physical-volume layer when $a\beta^2$ is bounded), ruling out absolute-error layer summation.

### 8.2 What is Only Numerical (`audit_absolute_layer_and_signed.py`, `14.86s`, exit 0)

- **Part 1 (Exact Geometry, Symbolic, 50-Digit `mpmath`, and Cap Tail):**
  - `4^3 \times 4` torus outer-link counts `[1, 0, 0, 0, 0, 0]` for `e' = ((0, 1, 0, 0), 0)`.
  - `SymPy`: $x - k + D/k + \frac{k}{2}(1 - x/k)^2 \equiv 0$ and worst-case $-0.257359 < -k/32 = -0.187500$ at $D = 9$.
  - 50-digit `mpmath`: $\sup_{t \in [10^{-2}, 10^3]} t(1 - F'(t)) = 1.499625 < 1.5011$ (monotonically approaching $3/2$: `1.4999962500` at $t = 10^5$); both regimes verified for $M = 76.80$, $c_0 = 6.8267$, $c_1^{\mathrm{lb}} = 1.439\times 10^{-81}$ ($\beta \in \{60, 100, 500\}$, Regime 2 $\le -\beta k/64$ checked at $\beta \ge 150$); and exact cap-tail check at $K = 1.0$ ($\mathbb{P}_{6\beta}(Y \ge 1/\beta) > 7.2050\times 10^{-5}$ for $\beta \in \{10, 50, 200\}$).
- **Part 2A (4D $SU(2)$ $6^3 \times 6$ Signed vs. Absolute Probe, $\beta \in \{8, 16, 32, 64\}$):**
  - Single-link statistics stay scale-invariant in $\beta D$ and $\beta G$:
    - $\beta = 8$: $\mathbb{E}[\beta D] = 18.04$, $\mathbb{P}(G > 0) = 0.536$, $\mathbb{E}[\beta G] = -0.1128$, $\mathbb{E}[\beta R] = 0.2467$; 108-link layer $\mathbb{E}[\sum G] = -1.4691 \pm 0.5130$, $\mathbb{E}[\sum R] = 3.2739$.
    - $\beta = 16$: $\mathbb{E}[\beta D] = 18.15$, $\mathbb{P}(G > 0) = 0.532$, $\mathbb{E}[\beta G] = -0.1128$, $\mathbb{E}[\beta R] = 0.2445$; 108-link layer $\mathbb{E}[\sum G] = -0.7337 \pm 0.2775$, $\mathbb{E}[\sum R] = 1.6556$.
    - $\beta = 32$: $\mathbb{E}[\beta D] = 18.01$, $\mathbb{P}(G > 0) = 0.548$, $\mathbb{E}[\beta G] = -0.1043$, $\mathbb{E}[\beta R] = 0.2396$; 108-link layer $\mathbb{E}[\sum G] = -0.3700 \pm 0.1686$, $\mathbb{E}[\sum R] = 0.8335$.
    - $\beta = 64$: $\mathbb{E}[\beta D] = 17.95$, $\mathbb{P}(G > 0) = 0.548$, $\mathbb{E}[\beta G] = -0.0986$, $\mathbb{E}[\beta R] = 0.2348$; 108-link layer $\mathbb{E}[\sum G] = -0.1984 \pm 0.0757$, $\mathbb{E}[\sum R] = 0.4220$.
- **Part 2B (Exact 512-State $Q_8^3$, $a\Lambda = 0.25$):**
  - $\beta = 2$ ($\dim 1$): $\mathbb{E}_{\mathrm{vac}}[\sum R] = 0.16122$, $\mathbb{E}_{\mathrm{vac}}[\sum G] = +0.08364$, $\|\Pi \sum R \Pi\| = 0.16122$, $\|\Pi \sum G \Pi\| = 0.08364$, $\|\Pi (\sum G - \mathbb{E}_{\mathrm{vac}}) \Pi\| = 0.00000$.
  - $\beta = 4$ ($\dim 89$): $\mathbb{E}_{\mathrm{vac}}[\sum R] = 0.01801$, $\mathbb{E}_{\mathrm{vac}}[\sum G] = -0.01801$, $\|\Pi \sum R \Pi\| = 0.01827$, $\|\Pi \sum G \Pi\| = 0.01827$, $\|\Pi (\sum G - \mathbb{E}_{\mathrm{vac}}) \Pi\| = 0.02072$.
  - $\beta = 6$ ($\dim 92$): $\mathbb{E}_{\mathrm{vac}}[\sum R] = 0.00803$, $\mathbb{E}_{\mathrm{vac}}[\sum G] = -0.00803$, $\|\Pi \sum R \Pi\| = 0.00803$, $\|\Pi \sum G \Pi\| = 0.00803$, $\|\Pi (\sum G - \mathbb{E}_{\mathrm{vac}}) \Pi\| = 0.01246$.
  - *(Note: On discrete $Q_8^3$, the finite plaquette action gap suppresses $\mathbb{E}_{\mathrm{vac}}$ exponentially in $\beta$ for $\beta \ge 4$, unlike continuous 4D $SU(2)$ where $\mathbb{E}[\beta D] \sim 18$.)*

### 8.3 Signed Cancellation, Centering, and What Remains Open

1. **Why Un-Centered Signed Sums Still Drift by $-\Theta(N/\beta)$:**
   With $u = \beta D$, weak-coupling expansion of $G(D)$ gives
   $$\beta G(D) = \frac{u}{24} - \frac{u^2}{432} + O(\beta^{-1}) = \frac{u(18 - u)}{432} + O(\beta^{-1}).$$
   Because $\mathbb{E}[\beta D] \approx 18$ sits right on the root $u = 18$, $G(D)$ changes sign across typical vacuum fluctuations (`~54%` positive, `~46%` negative), yet concavity (Jensen variance $-\operatorname{Var}(u)/432$) forces $\mathbb{E}[\beta G] \approx -0.10 < 0$. Consequently, an un-centered signed layer sum still drifts extensively by $\mathbb{E}_{\mathrm{vac}}[\sum_{e \in \text{layer}} G_e] = -\Theta(N/\beta)$ (scaling $\propto 1/\beta$ across $\beta = 8..64$ above).
2. **What Centering Removes vs. What Remains Open:**
   - Centering $G_e \mapsto G_e - \mathbb{E}_{\mathrm{vac}}[G_e]$ absorbs the extensive $-\Theta(N/\beta)$ vacuum energy shift.
   - However, centering leaves two obstructions unresolved without genuine renormalization / multi-link cumulant control: (a) extensive vacuum fluctuations $\operatorname{Std}(\sum_{e \in \text{layer}} G_e) = \Theta(\sqrt{N}/\beta)$ (measured `0.5130 -> 0.2775 -> 0.1686 -> 0.0757` for 108 links across $\beta = 8..64$), which diverge as $a^{-3/2}/\beta$ on a physical layer when $a\beta^2$ is bounded; and (b) the state-dependent leading operator term $G(D_e) = \frac{1}{24} D_e - \frac{\beta}{432} D_e^2 + O(\beta^{-2})$, which in $S_{\mathrm{eff}} = S_W - \sum_e G(D_e)$ acts as a $-\frac{1}{24\beta}(\beta D_e)$ effective plaquette-pair coupling shift (plus quartic/non-Wilson multi-link terms) in excited states.

---

## 9. Independent Review: Next-Order Six-Staple Layer Gap Comparison (`Q_8` Debug vs. 4D `SU(2)` $4^3 \times 8$)

Reviewed [probe_next_order_gap.py](file:///D:/yang-mills-mass-gap-lattice/proofs/probe_next_order_gap.py) and [results_next_order_layer_gap.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_next_order_layer_gap.json) (`40.89s` re-run, exit 0; zero mass-gap assumption). Do not claim a continuum mass gap.

### 9.1 Derivation & Transfer-Operator Suitability Check

1. **Exact $SU(2)$ Next-Order Staple Expansion (Verified from $Z_1(t) = 2 I_1(t)/t$):**
   - From the Hankel asymptotic expansion of $I_\nu(t)$, $F'(t) = \frac{d}{dt}\log Z_1(t) = I_2(t)/I_1(t) = 1 - \frac{3}{2t} + \frac{3}{8t^2} + \frac{3}{8t^3} + \frac{63}{128t^4} + O(t^{-5})$.
   - Setting $a_e = \sqrt{k^2 - 2D}$ and $D = u/\beta$ at fixed $u = \beta D$, expanding $F(\beta a_e) - F(\beta k)$ as $\beta \to \infty$ gives:
     $$F(\beta a_e) - F(\beta k) = -\frac{u}{k} + \frac{u(3k - u)}{2k^3 \beta} + \frac{u(-3k^2 + 12ku - 4u^2)}{8k^5 \beta^2} + O(\beta^{-3}).$$
   - At $k = 6$ (4D six-staple link), the leading $O(1/\beta)$ residual of $F_1(\beta, D) = F(k\beta) - \frac{\beta}{k} D$ is $\frac{3}{2k^2}D - \frac{\beta}{2k^3}D^2 = \frac{D}{24} - \frac{\beta D^2}{432}$.
   - **Next-order polynomial** $F_2^{\mathrm{poly}}(\beta, D) = F(k\beta) - \left(\frac{\beta}{k} - \frac{3}{2k^2}\right)D - \frac{\beta}{2k^3}D^2$ cancels the entire $O(1/\beta)$ term, leaving $O(1/\beta^2)$ residual $\frac{u(-u^2 + 18u - 27)}{15552\,\beta^2}$ at $k=6$.
   - **Next-order Taylor** $F_2^{\mathrm{Tay}}(\beta, D) = F(k\beta) - \frac{\beta F'(k\beta)}{k}D + \frac{1}{2}\left(\frac{\beta^2 F''(k\beta)}{k^2} - \frac{\beta F'(k\beta)}{k^3}\right)D^2$ leaves pure cubic residual $-\frac{u^3}{2k^5\beta^2} = -\frac{u^3}{15552\,\beta^2}$ at $k=6$.
   - At $u = 12.0$ ($k=6$): $\beta^2 G_2^{\mathrm{poly}} = +0.0387$ ($\beta=4$) $\to +0.0348$ ($\beta=256$, asymptotic $540/15552 = +0.034722$), whereas $\beta^2 G_2^{\mathrm{Tay}} = -0.1035$ ($\beta=4$) $\to -0.1110$ ($\beta=256$, asymptotic $-1/9 = -0.111111$); inside the typical vacuum bulk $u \approx 18$, $G_2^{\mathrm{poly}}$ changes sign near $u \approx 16.35$ while $G_2^{\mathrm{Tay}}$ stays strictly negative and much larger in magnitude, explaining why `second_poly` outperforms `second_tay` in ESS and $\Delta \log \lambda_0$.
2. **Suitability Claims:**
   - **$Q_8$ $1 \times 2$ (2+1D, $k=4$, 512 states, 176 GI states):** Because $L_y = 2$ and temporal edges carry distinct $V_0, V_1$, all $k=4$ staples around the eliminated middle-slice spatial link $U_{x0}$ are linear in $U_{x0}$. All five two-step operators (`exact_Q8`, `ref_SU2_Z1`, `first_k4`, `second_poly`, `second_tay`) satisfy exact symmetry (`sym_err <= 9.5e-22`), exact gauge-invariant projection (`non_gi <= 3.8e-22`), and $\lambda_{\min} \ge 0$ (`+2.38e-14` to `+1.21e-19` for $\beta \in \{1, 2, 4\}$; `-9.64e-24` to `-1.93e-25` at $\beta = 8$, i.e. floating-point roundoff at $\sim 10^{-16}\lambda_0$ around zero), giving exact $(\lambda_0, \lambda_1, \lambda_{\min})$.
   - **4D $SU(2)$ $4^3 \times 8$ ($k=6$):** On `elim_all` (even slices $t \in \{0, 2, 4, 6\}$, stride-2 in $(x_2, x_3)$), all $4 \times 16 = 64$ links are pairwise staple-disjoint and sit between the APE-smeared odd slices (`t in {1, 3, 5, 7}`) used for the 3-operator $A_1^{++}$ GEVP (`P1, P2, Pol2`). As explicitly noted in `probe_next_order_gap.py`, normalized MC/GEVP measures only the ratio $\lambda_1/\lambda_0$ (hence $\Delta_{\mathrm{gap}}$) and the two-step ground shift $\Delta\log\lambda_0(T^2) = \frac{2}{T}\log\mathbb{E}_W[e^{\Delta\log Z}]$; it **cannot** measure individual unnormalized $(\lambda_0, \lambda_1)$ and **cannot** test full-space UV positivity $\lambda_{\min} \ge 0$ (`lmin_eff` of the 3-operator smeared $\Delta t=2$ GEVP is negative `-0.0618, -0.0569, -0.0243` at $\beta = 1.8, 2.3, 4.0$ from sample noise on $C_1$ and truncation).

### 9.2 $Q_8$ Debug Toy Model vs. 4D $SU(2)$ Results (Kept Strictly Separate)

1. **$Q_8$ $1 \times 2$ Debug Model ($\beta \in \{1, 2, 4, 8\}$, NOT an $SU(2)$ proxy):**
   - `exact_Q8` differs substantially from `ref_SU2_Z1` because replacing $Q_8$ link summation by continuous $SU(2)$ $Z_1$ already alters the discrete model (`gap = 0.661402` vs `0.800622` at $\beta=1.0$; `0.006524` vs `0.023296` at $\beta=2.0$); `first_k4`, `second_poly`, `second_tay` approximate `ref_SU2_Z1`.
   - At $\beta=1.0$ (`ref_SU2_Z1` `gap = 0.800622`, `l0 = 3.510707e-5`): `first_k4` gives `0.671014` (`-0.1296`), `second_poly` gives `0.760920` (`-0.0397`), `second_tay` gives `0.817410` (`+0.0168`).
   - At $\beta=2.0$ (`ref_SU2_Z1` `gap = 0.023296`, `l0 = 1.910111e-7`): `first_k4` gives `0.019715` (`-0.00358`), `second_poly` gives `0.023165` (`-0.00013`, ~27x smaller gap error and `l0 = 1.908007e-7`), `second_tay` gives `0.026636` (`+0.00334`).
   - At $\beta=4.0$ and $\beta=8.0$, discrete $Q_8$ center-tunneling collapses the gap exponentially (`3.846e-5` at $\beta=4.0$, `~1e-11..1e-9` at $\beta=8.0$).
2. **4D $SU(2)$ $4^3 \times 8$ GEVP + Correlated Reweighting ($\beta \in \{1.8, 2.3, 4.0\}$, $n_{\mathrm{layer}} \in \{1, 4, 16\}$ = $4, 16, 64$ links, $n_{\mathrm{meas}}=400$):**
   - **$\beta = 1.8$ (unresolved gap):** Exact GEVP yields negative noisy ratio `lam1/lam0(dt=2) = -0.0087`, `gap_ex = nan +- nan`, so `dgap` is `nan` for every layer and approximation (honestly reported; no vacuum-statistic substitution). At `n_layer=16`, `ESS` drops to `0.070` (`first`), `0.302` (`second_poly`), `0.148` (`second_tay`).
   - **$\beta = 2.3$ (noisy gap, $|{\Delta\mathrm{gap}}| < \sigma$, ESS collapse):** Exact `gap_ex = 0.9684 +- 0.2341` (`lam1/lam0 = +0.1442`). Correlated reweighting cannot resolve `dgap` above jackknife uncertainty at any layer (`n_layer=1`: `-0.06686 +- 0.08136` `first`, `-0.02694 +- 0.03369` `second_poly`; `n_layer=4`: `+0.04836 +- 0.21493` `first`, `-0.01563 +- 0.06977` `second_poly`; `n_layer=16`: `+0.02607 +- 0.23479` `first`, `+0.02325 +- 0.13978` `second_poly`). At `n_layer=16` (64 links), `first` collapses to `ESS = 0.012` (`dlog(lam0) = +2.88748`), vs `second_poly` `ESS = 0.228` (`dlog(lam0) = +1.05159`) and `second_tay` `ESS = 0.064` (`dlog(lam0) = +2.56042`).
   - **$\beta = 4.0$ (resolved deconfinement/finite-volume shift):** Exact `gap_ex = 0.2486 +- 0.0870` (`lam1/lam0 = +0.6082`). Sweeping `n_layer = 1 -> 4 -> 16`:
     - `n_layer=1` (4 links): `first` `ESS=0.918`, `dlog(lam0)=+0.04649`, `dgap=+0.00952 +- 0.00684`; `second_poly` `ESS=0.995`, `dlog(lam0)=+0.01256`, `dgap=+0.00166 +- 0.00153`; `second_tay` `ESS=0.989`, `dlog(lam0)=+0.03797`, `dgap=+0.00334 +- 0.00240`.
     - `n_layer=4` (16 links): `first` `ESS=0.743`, `dlog(lam0)=+0.18517`, `dgap=+0.01815 +- 0.00763`; `second_poly` `ESS=0.986`, `dlog(lam0)=+0.04844`, `dgap=+0.00308 +- 0.00177`; `second_tay` `ESS=0.963`, `dlog(lam0)=+0.15089`, `dgap=+0.00591 +- 0.00224`.
     - `n_layer=16` (64 links): `first` `ESS=0.363`, `dlog(lam0)=+0.70169`, `dgap=+0.01033 +- 0.02393`; `second_poly` `ESS=0.951`, `dlog(lam0)=+0.18395`, `dgap=+0.00272 +- 0.00292`; `second_tay` `ESS=0.868`, `dlog(lam0)=+0.58846`, `dgap=+0.00485 +- 0.00534`.

### 9.3 What Worked vs. Exact Bound Still Unproved

- **What Worked:** Including the next-order $O(1/\beta)$ six-staple correction $D/24 - \beta D^2/432$ via `second_poly` removes the leading linear $O(N/\beta)$ bias and centers the $O(1/\beta^2)$ residual near the vacuum mean $u \approx 18$: it improves `Q_8` `1x2` gap accuracy by ~27x at $\beta=2.0$, raises 4D $SU(2)$ reweighting ESS at 64 links from `0.012 -> 0.228` ($\beta=2.3$) and `0.363 -> 0.951` ($\beta=4.0$), reduces $\Delta \log\lambda_0(T^2)$ by ~2.7x–3.8x (`+2.887 -> +1.052` at $\beta=2.3$; `+0.702 -> +0.184` at $\beta=4.0$), and cuts $|\Delta\mathrm{gap}|$ and its jackknife uncertainty by ~3x–8x at $\beta=4.0$.
- **Exact Bound We Still Cannot Prove:** Even at next order ($F_2^{\mathrm{poly}}$), we still have **no** uniform multi-link control across $N \sim L^3$ (or $N \sim a^{-3}$ on a physical-volume layer) eliminated links:
  1. Per-link $O(1/\beta^2)$ residuals $G_2^{\mathrm{poly}} = \Theta(1/\beta^2)$ (on typical configurations where $u = \beta D = \Theta(1)$) still have nonzero vacuum mean and variance $\operatorname{Std}(\sum_{e=1}^N G_2^{\mathrm{poly}}) = \Theta(\sqrt{N}/\beta^2)$, while large-field configurations ($D = \Theta(1)$) still suffer $O(\beta)$ deviations if treated by a global quadratic polynomial without small/large-field splitting.
  2. When $N \sim a^{-3}$ with asymptotic scaling $a \sim \Lambda_{\mathrm{QCD}}^{-1} e^{-c\beta}$ (or even bounded $a \beta^2$), summing either the un-canceled mean $\Theta(N/\beta^2)$ or centered fluctuations $\Theta(\sqrt{N}/\beta^2)$ across $N \sim a^{-3}$ links diverges exponentially/polynomially as $a \to 0$.
  3. Reweighting on $4^3 \times 8$ tests only one finite-volume layer of $N \le 64$ staple-disjoint links at fixed $a(\beta)$, does not resolve the confining-regime gap shift at $\beta = 1.8, 2.3$, and cannot control non-Wilson quartic/multi-plaquette couplings ($-\frac{\beta}{432} D_e^2$) under iterated RG blocking.

### 9.4 Independent Reproduction Check

1. **Deterministic Re-Run Check:** Executed `D:\glowww\.venv-train\Scripts\python.exe proofs\probe_next_order_gap.py` (`40.89s`, exit 0); excluding `elapsed_sec`, the regenerated `proofs/results_next_order_layer_gap.json` matched the pre-existing file identically.
2. **Standalone `2x2` Matrix + Direct Quadrature Reproduction:** A separate scratch script (`independent_verify.py`, exit 0) independently:
   - Derived $F'(t) = I_2(t)/I_1(t)$ and the $O(1/\beta^0, 1/\beta^1, 1/\beta^2)$ expansions for both `G2_poly` and `G2_tay` in SymPy and matched all `part1` 50-digit `mpmath` values (`< 1e-12` float64 tolerance);
   - Rebuilt the 176-state $1\times 2$ $Q_8$ transfer operators at $\beta \in \{2.0, 8.0\}$ using explicit $2\times 2$ $SU(2)$ matrices, reproducing every `l0`, `l1`, `gap` in `part2_q8` to `< 1e-11` (and confirming `lmin ~ -1e-23..-1e-25` roundoff at $\beta=8.0$);
   - Ran an independent $2\times 2$-matrix 4D $SU(2)$ $4^3\times 8$ heatbath (`seed=2026`, `n_meas=300`, exact $SU(2)$ projection, 128-point Gauss-Legendre Haar quadrature for $\log Z_1$) at $\beta = 4.0$, reproducing `lmin_eff = -0.0221 < 0`, `dlog(lam0)` (`+0.04493, +0.17325, +0.70363` for `first` vs `+0.01193, +0.04650, +0.18683` for `second_poly` across `n_layer = 1, 4, 16`), and `ESS` preservation (`0.378` `first` vs `0.947` `second_poly` at `n_layer=16`), with `second_poly` keeping `|dgap| <= 0.0059` (`-0.00075 +- 0.00180`, `-0.00592 +- 0.00270`, `-0.00109 +- 0.00606`) — confirming that `dlog(lam0)`, ESS preservation, and `|dgap|` suppression are reproducible while finite-sample `dgap` sign fluctuates at the $1$–$2\sigma$ level on $4^3 \times 8$.

---

## 10. Independent Verification: Corrections to Sections 8–9, Interpolated Two-Step Operator $T_\theta^{(2)}$, Exact Finite-$T$ 3rd-Cumulant Identity, and Temporal-Extent Sweep

Verified [test_interpolated_correlator.py](file:///D:/yang-mills-mass-gap-lattice/proofs/test_interpolated_correlator.py) and [results_interpolated_correlator.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_interpolated_correlator.json) (continuing from `5c7c8dd`; zero mass-gap assumption, no continuum claim).

### 10.1 Corrections to Sections 8 and 9 (Verified)

1. **Finite-$T$ Trace / Free-Energy Ratio vs. Leading Eigenvalue Shift (Section 9 Correction):**
   - At finite even temporal extent $T = 2M$, the reweighting ratio reported in Section 9 as "`dlog(lam0)`" / "$\Delta\log\lambda_0(T^2)$" (computed via $\frac{2}{T}\log\mathbb{E}_{T,\mathrm{exact}}[e^{-\Delta S_{\mathrm{all}}}]$ in `probe_next_order_gap.py` line 413) is **not** $\log(\lambda_0(\mathrm{approx})/\lambda_0(\mathrm{exact}))$; it is the finite-$T$ trace / two-step free-energy ratio
     $$\frac{2}{T}\log\frac{Z_T(\mathrm{approx})}{Z_T(\mathrm{exact})} = \frac{2}{T}\log\frac{\operatorname{Tr}\!\left((T_{\mathrm{approx}}^{(2)})^{T/2}\right)}{\operatorname{Tr}\!\left((T_{\mathrm{exact}}^{(2)})^{T/2}\right)} = \frac{2}{T}\log\frac{\sum_{i \ge 0}\lambda_i(\mathrm{approx})^{T/2}}{\sum_{i \ge 0}\lambda_i(\mathrm{exact})^{T/2}}.$$
   - Equality with $\log(\lambda_0(\mathrm{approx})/\lambda_0(\mathrm{exact}))$ holds **only** in the limit $T \to \infty$ (and only if both operators possess a unique strictly dominant positive eigenvalue $\lambda_0 > \max_{i \ge 1}|\lambda_i|$). `test_interpolated_correlator.py` accurately names this quantity `trace_df`.
2. **Untested $\sqrt{N}$ Fluctuation Scaling (Sections 8.3 & 9.3 Correction):**
   - Section 8.2 measured 4D $SU(2)$ fluctuations only at a single fixed layer size ($N = 108$ links on $6^3 \times 6$ across $\beta \in \{8,16,32,64\}$), and Section 9.2 swept `n_layer` $\in \{1,4,16\}$ on $4^3 \times 8$ without measuring $\operatorname{Std}(\sum_{e=1}^N G_2^{\mathrm{poly}})$ across $N$. Likewise, `test_interpolated_correlator.py` holds `n_layer = 16` fixed while varying $T \in \{6,8,12,16\}$.
   - Therefore, the $\Theta(\sqrt{N}/\beta)$ (Section 8.3) and $\Theta(\sqrt{N}/\beta^2)$ (Section 9.3) fluctuation scaling claims are **UNTESTED across $N$** (they rest on an unverified weak-coupling / near-independence heuristic, not an empirical $N$-scaling measurement or proved bound).

### 10.2 Why $T_\theta^{(2)}$ Along $F_\theta = (1-\theta)F_{\mathrm{ex}} + \theta F_2^{\mathrm{poly}}$ Does Not Unconditionally Support a Spectral Gap Argument

Along the interpolation $\theta \in [0, 1]$ replacing the exact six-staple factor $\exp(F_{\mathrm{ex}}(\beta, D_e))$ on staple-disjoint even-slice links $e \in \mathcal{L}$ by $\exp(F_\theta(\beta, D_e))$ with $F_\theta = (1-\theta)F_{\mathrm{ex}} + \theta F_2^{\mathrm{poly}} = F_{\mathrm{ex}} - \theta G_2^{\mathrm{poly}}$, the two-step transfer operator $T_\theta^{(2)}$ is symmetric under time-reflection across the even slice $2r$, yet **does not unconditionally support a spectral gap argument**:

1. **Positivity ($T_\theta^{(2)} \ge 0$ / Lüscher reflection positivity) is unproved for $\theta > 0$:** At $\theta = 0$, $T_0^{(2)} = (T_{\mathrm{exact}}^{(1)})^2 \ge 0$ by Wilson reflection positivity. For $\theta > 0$, $F_2^{\mathrm{poly}}(\beta, D_e) = F(6\beta) - (\frac{\beta}{6} - \frac{1}{24})D_e - \frac{\beta}{432}D_e^2$ introduces non-Wilson quadratic staple-pair couplings between the lower $(2r-1, 2r)$ and upper $(2r, 2r+1)$ slabs without an auxiliary $SU(2)$ Haar integral factorizing them; $\exp(F_\theta)$ has no proved Lüscher/OS reflection positivity, so $T_\theta^{(2)}$ can in principle admit negative eigenvalues ($\lambda_i(\theta) < 0$), preventing a positive spectral representation $C_T(\theta; \tau) = \sum_{i \ge 1} |c_i|^2 (\lambda_i/\lambda_0)^{\tau/2} + \text{wraparound}$ with nonnegative weights.
2. **Spectral separation $\lambda_1(\theta) > \max_{i \ge 2}|\lambda_i(\theta)|$ is unproved without assuming a gap:** Extracting a gap or gap shift from $C_T(\theta; \tau)$ requires $\lambda_0(\theta) > |\lambda_1(\theta)|$ (a spectral gap), non-degeneracy / absence of level crossings and larger-modulus negative eigenvalues ($\lambda_1(\theta) > \max_{i\ge 2}|\lambda_i(\theta)|$), and uniform non-vanishing overlap $|c_1(\theta)|^2 > 0$ along $\theta \in [0, 1]$, none of which hold unconditionally without circularly assuming a mass gap.
3. **Monte Carlo accesses only finite-$T$ periodic expectations (and truncated GEVP subspaces):** Reweighted MC on finite $L^3 \times T$ measures periodic traces $Z_T(\theta) = \operatorname{Tr}((T_\theta^{(2)})^{T/2})$ and periodic correlators $C_T(\theta; \tau)$ mixing all eigenstates with forward ($\tau$) and backward ($T-\tau$) wraparound contributions (plus thermal cross-terms and potential $(-1)^{T/2}$ or $(-1)^{\tau/2}$ phases if negative eigenvalues exist), using a fixed 3-operator smeared $\theta=0$ GEVP vector $v_{\mathrm{opt}}$ (`P1, P2, Pol2`) that cannot probe the full UV spectrum uniformly in $(T, L, \beta)$.

### 10.3 Unconditional Finite-$T$ 3rd-Cumulant Identity: Proof, Automatic Cancellation, and Remaining Gaps

1. **Exact Identity (Proved Unconditionally for Smooth Bounded $S_{\mathrm{all}}, A, B$ on Compact $SU(2)^{4V}$):**
   For $d\mathbb{P}_{T,\theta} = Z_T(\theta)^{-1} e^{-\theta S_{\mathrm{all}}} d\mathbb{P}_{T,0}$ with $S_{\mathrm{all}} = \sum_{r=0}^{T/2-1}\sum_{e\in\mathcal{L}} G_2^{\mathrm{poly}}(\beta, D_e(2r))$, differentiating $\mathbb{E}_{T,\theta}[X]$ gives $\frac{d}{d\theta}\mathbb{E}_{T,\theta}[X] = -\operatorname{Cov}_{T,\theta}(X, S_{\mathrm{all}})$. Applying this to $\operatorname{Cov}_{T,\theta}(A, B) = \mathbb{E}_{T,\theta}[AB] - \mathbb{E}_{T,\theta}[A]\mathbb{E}_{T,\theta}[B]$ and setting $\tilde{X} := X - \mathbb{E}_{T,\theta}[X]$ yields identically
   $$\frac{d}{d\theta}\operatorname{Cov}_{T,\theta}(A, B) = -\mathbb{E}_{T,\theta}\!\left[(A - \mathbb{E}_{T,\theta}[A])(B - \mathbb{E}_{T,\theta}[B])(S_{\mathrm{all}} - \mathbb{E}_{T,\theta}[S_{\mathrm{all}}])\right].$$
   Specializing to $A = \mathcal{O}(\tau+1)$, $B = \mathcal{O}(1)$ (even $\tau$, averaged over the $T/2$ odd slices by periodic time-translation invariance) gives, whenever $C_T(\theta; \tau) \neq 0$,
   $$\frac{d}{d\theta}\log C_T(\theta; \tau) = -\frac{\mathbb{E}_{T,\theta}\!\left[\tilde{\mathcal{O}}(\tau+1)\,\tilde{\mathcal{O}}(1)\,\tilde{S}_{\mathrm{all}}\right]}{C_T(\theta; \tau)}.$$
2. **What Cancels Automatically:** Any additive constant shift $S_{\mathrm{all}} \mapsto S_{\mathrm{all}} - c$, and in particular the extensive thermal/vacuum mean $\mathbb{E}_{T,\theta}[S_{\mathrm{all}}]$, cancels **automatically and identically** in $\tilde{S}_{\mathrm{all}} = S_{\mathrm{all}} - \mathbb{E}_{T,\theta}[S_{\mathrm{all}}]$ (equivalently, shifting $S_{\mathrm{all}}$ rescales $Z_T(\theta)$ by $e^{\theta c}$ while leaving $\mathbb{P}_{T,\theta}$, $\operatorname{Cov}_{T,\theta}(A,B)$, and $\frac{d}{d\theta}\log C_T(\theta;\tau)$ strictly invariant).
3. **What Is Still Missing to Turn This Identity Into a Spectral Gap Estimate:**
   - **(i) Operator positivity and spectral separation for $T_\theta^{(2)}$** (unproved for $\theta > 0$, §10.2), without which $\log C_T(\theta; \tau)$ does not unconditionally isolate $-\frac{\tau}{2}\Delta_{\mathrm{gap}}(\theta)$.
   - **(ii) Uniform strictly positive lower bound on $C_T(\theta; \tau)$** across $\theta \in [0, 1]$ (the denominator can vanish or even flip sign if $T_\theta^{(2)}$ has negative eigenvalues or decays/crosses zero).
   - **(iii) Uniform-in-$(T, L, \beta, N)$ bound on the connected 3-point ratio** $\left|\mathbb{E}_{T,\theta}[\tilde{\mathcal{O}}(\tau+1)\tilde{\mathcal{O}}(1)\tilde{S}_{\mathrm{all}}] / C_T(\theta; \tau)\right|$: since $S_{\mathrm{all}}$ sums over all $(T/2)\cdot n_{\mathrm{layer}}$ eliminated links across the torus, controlling this ratio uniformly as $T, L, \beta \to \infty$ ($a \to 0$) requires exponential clustering of the connected 3-point function (which itself is unproved without a mass gap).

### 10.4 Numerical Results (`test_interpolated_correlator.py`, 4D $SU(2)$ $4^3 \times T$, $\beta=4.0$, $n_{\mathrm{layer}}=16$, `n_meas=500`)

- **Part 1 (SymPy):** Confirmed `d/d(theta) Cov_theta(A, B) == -E_theta[(A-E[A])(B-E[B])(S-E[S])]` (`diff = 2.78e-17`).
- **Part 2 (Temporal-Extent Sweep $T \in \{6, 8, 12, 16\}$, $48..128$ total eliminated links):**
  - Across all $T$, the finite-difference vs. exact 3rd-cumulant identity at $\theta=0.5$ (`dt=2`) matches to $\le 2.7\times 10^{-11}$:
    - $T=6$: `fd = -0.016331` vs `cum = -0.016331` (`7.1e-13`); `first` `trace_df = +0.67464` (`ESS = 0.521`) vs `second_poly` `trace_df = +0.18168` (`ESS = 0.962`); `dt_0_2` `exact = 0.5996 +- 0.1042`, `2p-1st = -0.00126 +- 0.03491` (`unresolved`).
    - $T=8$: `fd = +0.016230` vs `cum = +0.016230` (`4.3e-13`); `first` `trace_df = +0.72092` (`ESS = 0.294`) vs `second_poly` `trace_df = +0.18642` (`ESS = 0.941`); `dt_0_2` `exact = 0.3632 +- 0.0715`, `2p-1st = +0.01380 +- 0.02561` (`unresolved`); `dt_2_4` `exact = 0.0568 +- 0.0361` (wraparound), `2p-1st = -0.00919 +- 0.03716` (`unresolved`).
    - $T=12$ (`96` links): `fd = +0.012022` vs `cum = +0.012022` (`2.7e-11`); `first` `trace_df = +0.70558` (`ESS = 0.201`) vs `second_poly` across $\theta \in \{0, 0.25, 0.5, 0.75, 1.0\}$ (`trace_df`: `0 -> +0.04513 -> +0.09102 -> +0.13771 -> +0.18523`; `ESS`: `1.000 -> 0.995 -> 0.981 -> 0.956 -> 0.919`). Multi-lag `C_T(theta=0)` = `[1.0, 0.47941, 0.31667, 0.26413]`, showing wraparound flattening toward $\tau = T/2 = 6$: `dt_0_2 = 0.3676 +- 0.0861`, `dt_2_4 = 0.2073 +- 0.0552`, `dt_4_6 = 0.0907 +- 0.0550`; paired `2p - 1st` differences are `-0.01373 +- 0.04863`, `-0.04778 +- 0.08095`, `-0.08585 +- 0.23372` (all `unresolved`).
    - $T=16$ (`128` links): `fd = +0.014531` vs `cum = +0.014531` (`9.8e-12`); `first` `trace_df = +0.69608` (`ESS = 0.158`) vs `second_poly` `trace_df = +0.18258` (`ESS = 0.900`). Multi-lag `C_T(theta=0)` = `[1.0, 0.34166, 0.10864, 0.09755]`, with `dt_0_2 = 0.5370 +- 0.0580`, noisy `dt_2_4 = 0.5729 +- 0.2744`, and flattened `dt_4_6 = 0.0539 +- 0.2080`; paired `2p - 1st` differences are `-0.04354 +- 0.05857`, `-0.01160 +- 0.17077`, `+0.01559 +- 0.21175` (all `unresolved`).
  - Overall: While `second_poly` consistently preserves ESS (`>= 0.900` vs `0.158` for `first` at $T=16$) and reduces `trace_df` ~3.8x (`~0.183` vs `~0.70`) per two-step slice, **none** of the 9 paired `2p - 1st` gap intervals across $T \in \{6, 8, 12, 16\}$ resolves a $2\sigma$ difference between `second_poly` and `first`.

### 10.5 Independent Reproduction Check

1. **Deterministic Re-Run Check:** Re-ran `D:\glowww\.venv-train\Scripts\python.exe D:\yang-mills-mass-gap-lattice\proofs\test_interpolated_correlator.py` (`56.38s`, exit `0`); excluding `elapsed_sec`, the regenerated [results_interpolated_correlator.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_interpolated_correlator.json) matched the saved JSON identically.
2. **Standalone `2x2` Complex $SU(2)$ + Gauss-Legendre Reproduction (`beta=4.0`, $4^3 \times 12$, `n_layer=16`):** An independent temporary script (using SymPy `simplify == 0`, $2 \times 2$ complex $SU(2)$ matrices with exact `proj_su2`, 64-point $\theta$-substituted Gauss-Legendre quadrature matching 50-digit `mpmath` $\log Z_1$ to `< 1e-13`, explicit check of 96 disjoint plaquettes across the 16 links, and a non-PSD $4\times 4$ toy $T^{(2)}$ trace vs. $\lambda_0$ check) independently verified:
   - Exact symbolic 3rd-cumulant identity and $S_{\mathrm{all}} \mapsto S_{\mathrm{all}} - c$ invariance (`simplify == 0`);
   - Non-PSD toy $T^{(2)}$ finite-$T$ trace ratio differing from $\log(\lambda_0(\mathrm{ap})/\lambda_0(\mathrm{ex})) = +0.039221$ at finite $T$ (`+0.001378` at $T=6$, `+0.037589` at $T=12$, converging to `+0.039219` at $T=40$);
   - Independent $4^3 \times 12$ heatbath ensemble (`seed=12026`, `n_meas=500`, `18.20s`, exit `0`): `theta`-sweep `ESS = 1.0000 -> 0.9952 -> 0.9801 -> 0.9539 -> 0.9161`, `trace_df = 0 -> +0.04523 -> +0.09127 -> +0.13814 -> +0.18588` (`first`: `ESS = 0.1903`, `trace_df = +0.71652`), FD vs. 3rd-cumulant identity at $\theta=0.5$ (`fd = +0.00843194` vs `cum = +0.00843194`, `abs_err = 3.40e-13`), multi-lag wraparound flattening (`0.2032 -> 0.1035 -> 0.0258`), and paired jackknife `2p - 1st` intervals confirming `'unresolved'` at all three lags (`dt_0_2: -0.00362 +- 0.01690`, `dt_2_4: -0.02617 +- 0.02094`, `dt_4_6: +0.01658 +- 0.01823`).

---

## 11. Independent Verification: Two-Step Gram Positivity Audit, Certified Negative Quadratic Forms for $F_2^{\mathrm{poly}}$/$F_2^{\mathrm{tay}}$, and Half-Step $H^*H \ge 0$ Constructions (Candidates A3 & B)

Verified [test_gram_positivity_and_halfstep.py](file:///D:/yang-mills-mass-gap-lattice/proofs/test_gram_positivity_and_halfstep.py) and [results_gram_positivity_and_halfstep.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_gram_positivity_and_halfstep.json) (`elapsed_sec = 279.99s` recorded in saved JSON; zero mass-gap claim, no uniform multi-link layer bound).

### 11.1 Proved Results: Exact Gram Factorization & Unconditional Fiber Positivity of $F_1$

1. **Exact Two-Step Gram Representation ($T_{\mathrm{exact}}^{(2)} = H_{\mathrm{ex}}^* H_{\mathrm{ex}} \ge 0$):**
   On staple-disjoint even-slice links $e$ with boundary staple sums $A_{\mathrm{sp}}$ (4 spatial staples) and temporal staples $A_5, A_6 \in SU(2)$, integrating out $U_e \in SU(2)$ gives
   $$Z_1(\beta |A_{\mathrm{sp}} + A_5 + A_6|) = \int_{SU(2)} dU_e \, \exp\!\left(\beta\langle U_e, \tfrac{1}{2}A_{\mathrm{sp}} + A_5\rangle\right)\exp\!\left(\beta\langle U_e, \tfrac{1}{2}A_{\mathrm{sp}} + A_6\rangle\right) = (H_{\mathrm{ex}}^* H_{\mathrm{ex}})(A_5, A_6; A_{\mathrm{sp}}) \ge 0,$$
   with $11\times 11$ Peter-Weyl class-basis eigenvalues at $\beta = 4$, $c_{\mathrm{sp}} = 4.0$ (`exact`): $\lambda_{\min} = +1.507806\times 10^{-18} > 0$, $\lambda_{\max} = 0.04705193$.
2. **Exact Algebraic Splitting of $D_e$ & Unconditional Positivity of First-Order $F_1$:**
   Since $|A_5|^2 = |A_6|^2 = 1$, $a_e^2 = |A_{\mathrm{sp}} + A_5 + A_6|^2$ yields the exact identity (SymPy `diff = 0`):
   $$D_e = \frac{36 - a_e^2}{2} = \left(17 - \frac{1}{2}|A_{\mathrm{sp}}|^2\right) - \langle A_{\mathrm{sp}}, A_5\rangle - \langle A_{\mathrm{sp}}, A_6\rangle - \langle A_5, A_6\rangle.$$
   Consequently, $\exp(F_1(\beta, D_e)) = \exp\!\left(F(6\beta) - \frac{\beta}{6}(17 - \frac{1}{2}|A_{\mathrm{sp}}|^2)\right) \exp(\frac{\beta}{6}\langle A_{\mathrm{sp}}, A_5\rangle)\exp(\frac{\beta}{6}\langle A_{\mathrm{sp}}, A_6\rangle)\exp(\frac{\beta}{6}\langle A_5, A_6\rangle)$ factors into positive boundary weights times $\sum_{n \ge 0} \frac{(\beta/6)^n}{n!} \langle A_5, A_6\rangle^n$, which is **unconditionally positive semi-definite** on $L^2(SU(2))$ for all $\beta \ge 0$ and $A_{\mathrm{sp}}$ ($11\times 11$ at $\beta = 4, c_{\mathrm{sp}} = 4.0$: $\lambda_{\min} = +2.599151\times 10^{-16} > 0$, $\lambda_{\max} = 0.04549211$). However, $F_1$ leaves an $O(1/\beta)$ per-link residual.

### 11.2 Certified Counterexamples (60-Digit `mpmath`): $F_2^{\mathrm{poly}}$ and $F_2^{\mathrm{tay}}$ Fail Fiber Positivity

Evaluating the single-link fiber kernel $\exp(F(\beta, D_e) - F(6\beta))$ in the orthonormal $SU(2)$ Peter-Weyl class basis $\{\chi_{m/2}(\alpha)\}_{m=0}^{k_{\max}}$ at $A_{\mathrm{sp}} = c_{\mathrm{sp}} I$ (`c_sp = 4.0`) at 60-digit precision refutes fiber positivity for both next-order approximations:

1. **$F_2^{\mathrm{poly}}$ Certified Negative Eigenvalues & Explicit Integer Test Vectors (`results_gram_positivity_and_halfstep.json`):**
   Every reported case has quadrature difference `quad_diff_max < 1e-10 * |lmin|` and an explicit integer vector `cert_int_vec` with negative Rayleigh quotient:
   - $\beta = 1$ ($4\times 4$): $\lambda_{\min} = -1.526294213370272\times 10^{-5}$, $\lambda_{\max} = 0.328627$, `quad_diff = 4.86e-63`, `RQ = -1.52629419955169e-5`.
   - $\beta = 2$ ($5\times 5$): $\lambda_{\min} = -5.777721612495404\times 10^{-7}$, $\lambda_{\max} = 0.130801$, `quad_diff = 1.46e-62`, `RQ = -5.777721344015034e-7`.
   - $\beta = 4$ ($6\times 6$): $\lambda_{\min} = -8.442577905838939\times 10^{-10}$, $\lambda_{\max} = 0.047019$, `quad_diff = 3.04e-63`, `cert_int_vec = [-35126, 289690, -1303323, 3888092, -7462753, 7199150]`, `RQ = -8.442577225155844e-10`.
   - $\beta = 4$ ($11\times 11$): $\lambda_{\min} = -9.940294171452394\times 10^{-9}$, $\lambda_{\max} = 0.047020$, `quad_diff = 1.27e-59`, `RQ = -9.940293137992604e-9`.
   - $\beta = 8$ ($8\times 8$): $\lambda_{\min} = -5.642267307399197\times 10^{-15}$, $\lambda_{\max} = 0.016650$, `quad_diff = 8.66e-54`, `RQ = -5.642267245684188e-15`.
   - $\beta = 16$ ($17\times 17$): $\lambda_{\min} = -5.621189661587442\times 10^{-17}$, $\lambda_{\max} = 0.005886$, `quad_diff = 1.60e-32`, `RQ = -5.621189320589351e-17`.
   - $\beta = 32$ ($23\times 23$): $\lambda_{\min} = -7.997375098657652\times 10^{-29}$, $\lambda_{\max} = 0.002081$, `quad_diff = 8.46e-42`, `RQ = -7.997375091495692e-29`.
2. **$F_2^{\mathrm{tay}}$ Also Fails (`beta = 4, c_sp = 4.0`):** While the $6\times 6$ truncation remains positive ($\lambda_{\min} = +1.762859\times 10^{-10}$), expanding to $8\times 8$ and $11\times 11$ gives $\lambda_{\min} = -1.075675\times 10^{-9}$ and $-1.442867\times 10^{-9} < 0$.
3. **Temporal $V_-, V_+$ Heat-Kernel Smearing & $c_{\mathrm{sp}}$-Averaging Do Not Cure Negativity ($11\times 11$):** With heat-kernel damping $\kappa = 2.5\beta$ and 5-point $c_{\mathrm{sp}}$ averaging, $\lambda_{\min}$ remains strictly negative across $\beta \in \{1, 2, 4\}$: `-3.706190e-9` ($\beta=1$, `qdiff=1.94e-62`), `-4.952960e-10` ($\beta=2$, `qdiff=1.46e-62`), and `-1.189904e-11` ($\beta=4$, `qdiff=1.22e-63`). Thus the Section 10.2 positivity obstruction for $F_2^{\mathrm{poly}}$ is concrete at the single-link fiber level.

### 11.3 Half-Step Gram Approximations $H^*H \ge 0$ (Candidates A3 & B), Failed Tests, and Exact Missing Bounds

1. **Candidate A3 (Proved PSD & Weak-Coupling $O(1/\beta)$ Exact):**
   For $|A_{\mathrm{sp}}| > 0$ with $V_0 = A_{\mathrm{sp}}/|A_{\mathrm{sp}}| \in SU(2)$, $m(A) = \frac{1}{2}|A_{\mathrm{sp}}| + (V_0^\dagger A)_0$, $\vec{b}(A) = \operatorname{vec}(V_0^\dagger A)$, $c_1(A) = \frac{1}{4\beta} + \frac{3 - m(A)}{2}$, and $c_2 = -\frac{3}{8\beta}$, define the real half-step kernel on $\vec{z} \in \mathbb{R}^3$ (fixed Gaussian width $M_0 = 6$):
   $$\phi_{\mathrm{half}}^{(A3)}(A, \vec{z}; A_{\mathrm{sp}}) = \frac{\beta^{-3/4}}{\sqrt{2\pi^2}} e^{\beta m(A) + \sqrt{\beta}\vec{b}(A)\cdot\vec{z} - \frac{3}{2}|\vec{z}|^2}\!\left(1 + c_1(A)|\vec{z}|^2 + c_2|\vec{z}|^4\right).$$
   - **Manifest positivity:** $K_{A3}(A_5, A_6; A_{\mathrm{sp}}) = \int_{\mathbb{R}^3} d^3z \, \phi_{\mathrm{half}}^{(A3)}(A_5, \vec{z}; A_{\mathrm{sp}})\phi_{\mathrm{half}}^{(A3)}(A_6, \vec{z}; A_{\mathrm{sp}}) = (H_{A3}^* H_{A3})(A_5, A_6)$ is PSD wherever $|A_{\mathrm{sp}}| > 0$. On the exact $c_{\mathrm{sp}}=4.0$ bases where $F_2^{\mathrm{poly}}$ failed, $K_{A3}$ is strictly positive: $\lambda_{\min} = 2.032687\times 10^{-7}$ ($\beta=1, 4\times 4$), $1.645546\times 10^{-10}$ ($\beta=2, 5\times 5$), $2.641559\times 10^{-14}$ ($\beta=4, 6\times 6$), and $1.177810\times 10^{-40}$ ($\beta=4, 11\times 11$).
   - **Exact $O(1/\beta)$ match & $O(1/\beta^2)$ residual:** SymPy verifies $\log K_{A3} - \log Z_1(\beta a_e)$ vanishes identically at $O(\beta)$, $O(1)$, and $O(1/\beta)$, leaving a 32-term $O(1/\beta^2)$ polynomial residual. On a non-identity 4-staple $SU(2)$ test configuration across $\beta \in \{4, 16, 64, 256\}$, $\beta^2(\log Z_1 - \log K_{A3})$ stabilizes at `-0.019953 -> -0.019630 -> -0.019558 -> -0.019540` (vs. $\beta\cdot \mathrm{err}_{F_1} \approx +0.1359$ and $\beta^2\cdot \mathrm{err}_{F_2^{\mathrm{poly}}} \approx +0.0087$).
   - **Exact $SU(2)$ gauge invariance:** Under $A \mapsto g_0 A g_1^\dagger$, $V_0^\dagger A \mapsto g_1(V_0^\dagger A)g_1^\dagger$ preserves $m(A)$ and $|\vec{b}_5 + \vec{b}_6|^2$; tested at $|A_{\mathrm{sp}}| = 3.7$ (`err = 2.49e-60` in saved JSON).
2. **Failed Test — Candidate B (Fixed-$J_{\max}$ Peter-Weyl Truncation Fails as $\beta \to \infty$):**
   Truncating the exact character expansion at fixed spin $J_{\max} \in \{2, 4, 8\}$ fails by $O(1)$ at $W_- = W_+ = 3I$ as $\beta$ grows: at $\beta = 64$, `rel_err = 0.957356` (`log_err = 3.154873`) for $J_{\max}=2$, `0.815664` (`1.690993`) for $J_{\max}=4$, and `0.362703` (`0.450519`) for $J_{\max}=8$; at $\beta = 256$, `rel_err = 0.994298` (`log_err = 5.166996`) for $J_{\max}=2$, `0.971797` (`3.568334`) for $J_{\max}=4$, and `0.850057` (`1.897499`) for $J_{\max}=8$.
3. **Exact Missing Bounds & Obstructions (What Is NOT Solved):**
   - **Large-field $|A_{\mathrm{sp}}| \to 0$ obstruction of $V_0 = A_{\mathrm{sp}}/|A_{\mathrm{sp}}|$:** $K_{A3}$ is singular at $A_{\mathrm{sp}} = 0$ and discontinuous in the limit $A_{\mathrm{sp}} = \delta U$ as $\delta \to 0^+$, so it cannot serve as a smooth global half-step kernel across all $SU(2)^{4V}$ configurations without a separate large-field/two-regime construction (which is not implemented or proved in `test_gram_positivity_and_halfstep.py`).
   - **No uniform multi-link layer bound and no spectral gap:** Single-link $O(1/\beta^2)$ accuracy + PSD on the weak-field chart does not control $N \sim L^3$ (or $a^{-3}$) eliminated links, multi-link cumulants, or continuum scaling, and establishes no mass gap.

### 11.4 Independent Reproduction Check

Ran a standalone `<10s` verification script (`verify_sec11.py` in the scratch directory, leaving no stray files in the repository) via `D:\glowww\.venv-train\Scripts\python.exe` (`9.25s`, exit `0`, 60-digit `mpmath`, SymPy, and $2\times 2$ complex $SU(2)$ matrices):
- **Part (a) (`D_e` splitting & $F_1$ positivity):** SymPy 4-component vector expansion with $|A_5|^2 = |A_6|^2 = 1$ gave exact `diff = 0`; independent 48-point Gauss-Legendre quadrature in $\alpha \in [0, \pi]$ with exact analytic $\sinh(z)/z$ $u$-integration at $\beta = 4, c_{\mathrm{sp}} = 4.0$ confirmed $F_1$ positivity on $6\times 6$ ($\lambda_{\min} = 3.251245094\times 10^{-9}$) and $11\times 11$ ($\lambda_{\min} = 2.599151394\times 10^{-16}$, $\lambda_{\max} = 0.0454921058466$).
- **Part (b) ($F_2^{\mathrm{poly}}$ $\beta=4, c_{\mathrm{sp}}=4.0$ $6\times 6$ counterexample):** Independent 48-point Gauss-Legendre in $\alpha \in [0, \pi]$ and 64-point Gauss-Chebyshev type-2 quadrature (both with 20-point Gauss-Legendre in $u \in [-1,1]$) agreed to $|M_{\mathrm{GL48}} - M_{\mathrm{Ch64}}|_{\max} = 8.329\times 10^{-44}$, reproduced $\lambda_{\min} = -8.442577905838939\times 10^{-10}$ and $\lambda_{\max} = 0.04701897267903252$, and certified the saved `cert_int_vec = [-35126, 289690, -1303323, 3888092, -7462753, 7199150]` with Rayleigh quotient `-8.442577225155844e-10 < 0` in both quadratures.
- **Part (c) (Candidate A3, Candidate B, & $|A_{\mathrm{sp}}| \to 0$ obstruction):**
  - Independent SymPy derivation via 1D+2D Gaussian moments $\mathbb{E}[|\vec{z}|^{2k}]$ and Hankel asymptotic expansion of $I_1(t)$ reproduced `coeffs = [0, 0, 0]` at $\varepsilon^{-1}, \varepsilon^0, \varepsilon^1$ and matched the saved 32-term $O(\varepsilon^2)$ residual polynomial identically (`simplify == 0`);
  - Independent $2\times 2$ complex $SU(2)$ matrix evaluation at $|A_{\mathrm{sp}}| = 3.7$ confirmed exact gauge invariance (`err = 0.0` at 60 digits);
  - 48-point Gauss-Legendre $\beta=4, c_{\mathrm{sp}}=4.0$ $6\times 6$ matrix for Candidate A3 confirmed $\lambda_{\min} = 2.641558727984587\times 10^{-14} > 0$ ($\lambda_{\max} = 0.04670234324268252$);
  - Candidate B fixed-$J_{\max}$ failure reproduced exactly at $\beta = 64$ (`rel_err = 0.9573561859, 0.8156636834, 0.3627029509`; `log_err = 3.154873055, 1.690993382, 0.4505194071`) and $\beta = 256$ (`rel_err = 0.9942983314, 0.9717972063, 0.8500568942`; `log_err = 5.166996418, 3.568334238, 1.897499351`);
  - Large-field $|A_{\mathrm{sp}}| \to 0$ check at $\beta = 4$ ($\delta = 10^{-20}$) confirmed directional discontinuity ($\log K_{A3}(\delta U_1) = +1.478849012$ vs $\log K_{A3}(\delta U_2) = -2.104630624$, `|diff| = 3.58348`, vs exact $\log Z_1(4|A_5+A_6|) = +3.454513178$) and $O(1)$ large-field error for opposing $A_5=I, A_6=-I$ at $A_{\mathrm{sp}}=0.1 I$ (`exact = +0.019933774` vs `log K_A3 = -3.4277104`, `err = +3.4476442`).

## 12. Independent Verification: Interval-Arithmetic Certificate for $\beta = 4$ Negative Quadratic Form and Exact Fallback $K = \chi K_{A3} + (1 - \chi) K_{\mathrm{exact}}$

Verified [audit_interval_cert_and_fallback.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_interval_cert_and_fallback.py) and [results_interval_cert_and_fallback.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_interval_cert_and_fallback.json) (`elapsed_sec = 6.94s` recorded in saved JSON; zero mass-gap claim, no uniform multi-link layer bound).

### 12.1 Interval-Arithmetic Certificate ($\beta = 4, c_{\mathrm{sp}} = 4.0, 6\times 6$) & Scope

1. **Rigorous `mpmath.iv` Certificate (`60`-digit interval arithmetic):**
   For $A_{\mathrm{sp}} = 4I$ at $\beta = 4$, the $6\times 6$ Peter-Weyl class-basis test vector `v_int = [-35126, 289690, -1303323, 3888092, -7462753, 7199150]` gives an even, $2\pi$-periodic, entire integrand $F(\alpha, \gamma) = \frac{4}{\pi^2}\Phi_v(\alpha)\Phi_v(\gamma)\cdot\frac{1}{2}\int_{-1}^1 du\,\exp(-\frac{5}{8}D - \frac{1}{108}D^2)$ on $[0,\pi]^2$. Combining a $N_u = 60$-term Maclaurin enclosure in $u \in [-1,1]$ (Cauchy remainder on $|u| \le R_u = 4$) with $N_q = 64$-point periodic $\alpha$-midpoint quadrature and explicit Fourier-strip remainder on $|\operatorname{Im}\alpha|, |\operatorname{Im}\gamma| \le \eta = 1.5$ certifies:
   - Fourier-strip aliasing bound ($N_q = 64, \eta = 1.5$): $\le 2.1355075875\times 10^{-44}$;
   - Maximum Cauchy $u$-tail bound ($N_u = 60, R_u = 4$): $\le 7.0697637906\times 10^{-36}$;
   - Certified Rayleigh quotient enclosure: `RQ_full in [-8.442577225155844033037816e-10, -8.442577225155844033037816e-10]` (exact lower/upper bounds `-0.000000000844257722515584403303781554284964...` and `-0.000000000844257722515584403303781554280189...`, width `4.775058865e-39`, strictly $< 0$).
2. **Scope (What This Rules Out vs. What It Does NOT Prove):**
   - **Rules out:** Local single-link fiber kernel PSD ($T_{\mathrm{fiber}}^{(2)} = H^*H \ge 0$) for $F_2^{\mathrm{poly}}$ at $\beta = 4, c_{\mathrm{sp}} = 4.0$, because a single negative Rayleigh quotient in the $6\times 6$ principal submatrix refutes positivity of the fiber operator.
   - **Does NOT prove:** It does not rule out positivity of the full 4D transfer operator after integrating over $(V_-, V_+, X_0')$ (though Section 11.2 item 3 already showed $\kappa = 2.5\beta$ heat-kernel smearing and 5-point $c_{\mathrm{sp}}$ averaging fail to restore positivity on $11\times 11$).

### 12.2 Proved Results for Fallback $K = \chi(|A_{\mathrm{sp}}|)K_{A3} + (1 - \chi(|A_{\mathrm{sp}}|))K_{\mathrm{exact}}$

With the $C^1$ cubic ramp $\chi(s) = 0$ for $s \le 1$, $\chi(s) = 3t^2 - 2t^3$ ($t = s - 1$) for $s \in (1, 2)$, and $\chi(s) = 1$ for $s \ge 2$:

1. **Exact $SU(2)$ Gauge Invariance:** Verified across all cutoff regimes (`|A_sp| = 0.0, 0.5, 1.5, 3.7`, corresponding to $\chi = 0, 0, 0.5, 1$): maximum relative gauge error in saved JSON is `2.7428e-60`.
2. **Exact Staple-Disjoint Layer Positivity ($T_{\mathrm{layer}} = H^* H \ge 0$):** Since $K_{\mathrm{exact}} = H_{\mathrm{ex}}^* H_{\mathrm{ex}} \ge 0$ everywhere and $K_{A3} = H_{A3}^* H_{A3} \ge 0$ on $\{|A_{\mathrm{sp}}| > 0\}$, the convex blend $\chi K_{A3} + (1-\chi)K_{\mathrm{exact}}$ with $\chi(|A_{\mathrm{sp}}|) \in [0, 1]$ is PSD on every fiber ($H_e = \sqrt{\chi}\,H_{A3} \oplus \sqrt{1-\chi}\,H_{\mathrm{ex}}$), and a tensor product over $N$ staple-disjoint links $\bigotimes_{e=1}^N K^{(e)} = (\bigotimes_e H_e)^*(\bigotimes_e H_e) \ge 0$ is PSD. Verified numerically for $N=2$ ($s_1 = 4.0$ with $\chi = 1$, $s_2 = 1.5$ with $\chi = 0.5$, $4\times 4$ per link $\implies 16\times 16$ layer) at $\beta = 4$: $\lambda_{\min} = 8.474641\times 10^{-20} > 0$, $\lambda_{\max} = 2.441265\times 10^{-7}$ (normalized by $e^{-2F(24)}$).
3. **Analytic Pointwise Positivity at $\beta = 4$:** On $\{|A_{\mathrm{sp}}| \le 4\} \times SU(2)^2$ at $\beta = 4$, $c_{1,5}, c_{1,6} \ge \frac{1}{16} > 0$, $c_2 = -\frac{3}{32}$, and $q^2 \in [0, 16]$, giving $\mathrm{poly\_avg} \ge 1 - |2c_2|E_4(16) = 0.74594907 > 0.74$ (and $E_2(q^2) - |c_2|E_6(q^2) \ge 0.45442708 > 0$ over all $q^2 \in [0, 16]$, with endpoint value `0.70429848` at $q^2 = 16$). Hence $K_{A3} > 0$ pointwise and $\log K$ exists everywhere at $\beta = 4$.
4. **Global Exponent Upper Inequality (`SymPy diff = 0`):** On $\{|A_{\mathrm{sp}}| \le 4\} \times SU(2)^2$, setting $S_0 = |A_{\mathrm{sp}}| + (B_5)_0 + (B_6)_0$ and $R^2 = q^2/\beta = |\vec{B}_5 + \vec{B}_6|^2 \le 2(|\vec{B}_5|^2 + |\vec{B}_6|^2)$, SymPy proves the exact identity
   $$\left(m_5 + m_6 + \frac{q^2}{12\beta}\right)^2 - a_e^2 = \frac{R^2}{144}\bigl(24(S_0 - 6) + R^2\bigr) \le -\frac{R^2}{144}\Bigl(24(4 - |A_{\mathrm{sp}}|) + 10(|\vec{B}_5|^2 + |\vec{B}_6|^2)\Bigr) \le 0,$$
   so $m_5 + m_6 + \frac{q^2}{12\beta} \le a_e$ globally.
5. **Weak-Coupling Aligned Regime:** When $4 - |A_{\mathrm{sp}}| = O(1/\beta)$ and $|\vec{B}_5|^2 + |\vec{B}_6|^2 = O(1/\beta)$, $|\log(K_{A3}/K_{\mathrm{exact}})| = O(1/\beta^2)$ (at $D_{\mathrm{sp}}=1, |\vec{B}_5|^2+|\vec{B}_6|^2 = 1/\beta$: $\beta^2|\log(K_{A3}/K_{\mathrm{exact}})| = 0.02268 \to 0.02141 \to 0.02108 \to 0.02100$ across $\beta = 4, 16, 64, 256$).

### 12.3 Failed Assumptions: Large-$\beta$ Pointwise Positivity & Uniform Cutoff Bounds

1. **Pointwise Positivity (`log K`) Fails at Large $\beta$:** Although $K_{A3} = H_{A3}^* H_{A3}$ remains operator-PSD for all $\beta > 0$, its kernel becomes pointwise negative at large $\beta$, so $\log K$ fails to exist. At $A_{\mathrm{sp}} = 4I$, $\min \mathrm{poly\_avg}$ crosses $0$ at $\beta_c \in [2849.61960725, 2849.61960763]$ (note: the docstring of `audit_interval_cert_and_fallback.py` writes `~2552`, whereas the script's bisection and JSON record `2849.6196`). Certified strictly negative via `mpmath.iv`:
   - $\beta = 3000, \alpha = 1/12, \gamma = \pi/2$: `poly_avg in [-2.51647274834017, -2.51647274834016] < 0`;
   - $\beta = 4096, \alpha = 1/10, \gamma = \pi/2$: `poly_avg in [-28.4425361993481, -28.4425361993481] < 0`.
2. **Misaligned / Boundary $O(\beta)$ and $O(1)$ Failures on $\{\chi = 1\}$ (`|A_{\mathrm{sp}}| \ge 2.0$):** A purely spatial cutoff $\chi(|A_{\mathrm{sp}}|)$ does not enforce smallness of the temporal misalignment or $4 - |A_{\mathrm{sp}}|$:
   - *Transverse misaligned temporal staples* ($A_{\mathrm{sp}} = 4I, A_5 = A_6 = (0, e_1)$): $O(\beta)$ failure, $\log(K_{\mathrm{exact}}/K_{A3}) = +0.271674, +1.200280, +6.289033, +30.645046$ for $\beta = 4, 16, 64, 256$ (`rel_err = 0.237897 -> 0.698890 -> 0.998143 -> 0.999999999999951`).
   - *Opposite temporal staples* ($A_{\mathrm{sp}} = 4I, A_5 = I, A_6 = -I$): $O(1)$ error, $\log(K_{A3}/K_{\mathrm{exact}}) = -0.200640, -0.202605, -0.202725, -0.202732$ (limit $\frac{1}{2}\log(2/3) = -0.202733$).
   - *Cutoff boundary aligned* ($A_{\mathrm{sp}} = 2I, A_5 = A_6 = I$, $\chi = 1$): $O(1)$ error, $\log(K_{A3}/K_{\mathrm{exact}}) = -0.132049, -0.135090, -0.135490, -0.135569$ (limit $-0.135574$).

### 12.4 Exact Remaining Layer Bound & Obstructions

- **Overlapping-Link Caveat:** The tensor-product PSD proof $\bigotimes_{e=1}^N K^{(e)} \ge 0$ applies only to **staple-disjoint** links (e.g., an even sublattice within a single layer). Links that share spatial plaquettes or temporal staples induce coupled multi-link integrals outside this single-layer tensor product.
- **No Uniform Cutoff Bound & No Multi-Link / Mass-Gap Bound:** Because $\{\chi(|A_{\mathrm{sp}}|) = 1\}$ admits $O(\beta)$ misaligned errors, any uniform $O(1/\beta^2)$ single-link accuracy bound requires a joint spatial-and-temporal weak-field cutoff (bounding both $4 - |A_{\mathrm{sp}}|$ and $|\vec{B}_5|^2 + |\vec{B}_6|^2$). Controlling $N \sim L^3$ eliminated links across layers (uniform multi-link layer bound) and establishing a spectral/mass gap remain unproved.

### 12.5 Independent Reproduction Check

Ran a standalone `<10s` verification script (`verify_sec12.py` in the scratch directory, leaving zero stray files in the repository) via `D:\glowww\.venv-train\Scripts\python.exe` (`7.93s`, exit `0`, 60-digit `mpmath`/`mpmath.iv`, SymPy, and independent $2\times 2$ complex $SU(2)$ matrix arithmetic):
- **Part (a) (`mpmath.iv` certificate & $\eta$ optimization):** Grid optimization over $\eta \in [1.0, 3.0]$ (`0.1` step) found $\eta_{\mathrm{opt}} = 1.7$ for $N_q = 48$ (`fourier_err <= 2.59967757e-25`) and $\eta_{\mathrm{opt}} = 1.9$ for $N_q = 64$ (`fourier_err <= 2.18633969e-50`), and confirmed the saved $N_q=64, \eta=1.5$ bound (`2.13550759e-44`). Independent interval-enclosed midpoint quadrature at $N_q = 48, \eta = 1.7, N_u = 60, R_u = 4$ certified `max_u_rem <= 7.06511523e-36` and `RQ_48 in [-8.442577225155844033037827e-10, -8.442577225155844033037808e-10]` (width `9.00044172e-39`, strictly $< 0$).
- **Part (b) (Independent $2\times 2$ $SU(2)$ checks, GL40 layer PSD, SymPy & `iv` bounds):**
  - Independent $2\times 2$ complex $SU(2)$ matrix evaluation confirmed gauge invariance across $|A_{\mathrm{sp}}| \in \{0.0, 0.5, 1.5, 3.7\}$ (`rel_err <= 5.895e-61`) and reproduced all misaligned ($O(\beta)$ transverse, $O(1)$ opposite), boundary ($A_{\mathrm{sp}} = 2I$), and weak-coupling ($O(1/\beta^2)$) values exactly;
  - Independent 40-point Gauss-Legendre ($\alpha \in [0,\pi]$) $\times$ 20-point Gauss-Legendre ($u \in [-1,1]$) $N=2$ layer ($16\times 16$) reproduced $\lambda_{\min} = 8.4746414\times 10^{-20} > 0$ and $\lambda_{\max} = 2.4412652\times 10^{-7}$ (after $e^{-2F(24)}$ scaling);
  - SymPy confirmed `diff = 0` for the exponent upper inequality identity and verified $\min_{q^2 \in [0,16]}(E_2(q^2) - |c_2|E_6(q^2)) = 0.45442708 > 0$ (achieved at $q^2 = 0$, no interior critical points in $[0,16]$) alongside $1 - |2c_2|E_4(16) = 0.74594907 > 0.74$ at $\beta = 4$;
  - Global $[0,\pi]^2$ scan confirmed $\min \mathrm{poly\_avg} > 0$ at $\beta = 2552$ (clarifying the docstring `~2552` vs. computed $\beta_c \approx 2849.62$), and `mpmath.iv` re-certified `poly_avg < 0` at $\beta = 3000, \alpha = 1/12, \gamma = \pi/2$ (`[-2.516472748, -2.516472748]`) and $\beta = 4096, \alpha = 1/10, \gamma = \pi/2$ (`[-28.44253620, -28.44253620]`).

---

## 13. Independent Verification: Per-Half Gated Strictly Positive Approximation on Common Haar Variable $U_e$

Verified [audit_haar_halfstep_gating.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_haar_halfstep_gating.py) and [results_haar_halfstep_gating.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_haar_halfstep_gating.json) (`elapsed_sec = 0.30s` recorded in saved JSON; zero mass-gap claim, no uniform multi-link layer bound).

### 13.1 Proved Analytic Bounds, Positivity, and Gauge Invariance

For each temporal half-step $(A, A_{\mathrm{sp}})$ on the common $SU(2)$ Haar integration variable $U_e$, with $V_0 = A_{\mathrm{sp}}/|A_{\mathrm{sp}}|$, $W = V_0^\dagger U_e = (w_0, \vec{w})$, $r = |\vec{w}| = \sqrt{1 - w_0^2}$, $B = V_0^\dagger A = (B_0, \vec{B})$, $m = \frac{1}{2}|A_{\mathrm{sp}}| + B_0$, and per-half $C^1$ cubic ramp $\chi_{\mathrm{half}}(A, A_{\mathrm{sp}}) = \chi_{\mathrm{ramp}}(4 - |A_{\mathrm{sp}}|, r_{\mathrm{sp}})\,\chi_{\mathrm{ramp}}(1 - B_0, r_t) \in [0, 1]$:
$$\widetilde{\phi}(A, U_e; A_{\mathrm{sp}}) = \chi_{\mathrm{half}}(A, A_{\mathrm{sp}})\,\phi_{\mathrm{app}}(A, U_e; A_{\mathrm{sp}}) + \bigl(1 - \chi_{\mathrm{half}}(A, A_{\mathrm{sp}})\bigr)\,\phi_{\mathrm{ex}}(A, U_e; A_{\mathrm{sp}}),$$
where $\phi_{\mathrm{ex}} = \exp\bigl(\beta(m w_0 + \vec{B}\cdot\vec{w})\bigr) > 0$ and $\phi_{\mathrm{app}} = \exp\bigl(\beta(m(1 - \frac{1}{2}r^2 - \frac{1}{8}r^4) + \vec{B}\cdot\vec{w})\bigr)\bigl(1 + e^{-4\beta w_0}\bigr)^{-1} > 0$.

1. **Pointwise Positivity & Gram PSD ($\widetilde{K} = \widetilde{H}^* \widetilde{H} \ge 0$):** Because $\phi_{\mathrm{app}} > 0$ and $\phi_{\mathrm{ex}} > 0$ everywhere on $SU(2)$ and $\chi_{\mathrm{half}} \in [0, 1]$, $\widetilde{\phi} > 0$ pointwise everywhere (so $\log \widetilde{K}$ exists for all $\beta > 0$, even at Section 12's negative points $\beta = 3000, \alpha = 1/12, \gamma = \pi/2$ and $\beta = 4096, \alpha = 1/10, \gamma = \pi/2$). The symmetric link kernel $\widetilde{K}(A_5, A_6; A_{\mathrm{sp}}) = \int_{SU(2)} dU_e\,\widetilde{\phi}(A_5, U_e; A_{\mathrm{sp}})\,\widetilde{\phi}(A_6, U_e; A_{\mathrm{sp}}) > 0$ is a Gram inner product on $L^2(SU(2), dU_e)$, hence PSD on every fiber and on tensor products over staple-disjoint links. On the $\beta = 4, c_{\mathrm{sp}} = 4.0$, $6\times 6$ Peter-Weyl class basis (normalized by $e^{-F_{\mathrm{ex}}(24)}$), the saved audit records $\lambda_{\min} = 1.620480\times 10^{-11} > 0$, $\lambda_{\max} = 4.781345\times 10^{-2}$.
2. **Exact $SU(2)$ Gauge Invariance:** Under $(A_{\mathrm{sp}}, A, U_e) \mapsto (g_0 A_{\mathrm{sp}} g_1^\dagger, g_0 A g_1^\dagger, g_0 U_e g_1^\dagger)$, $|A_{\mathrm{sp}}|$, $B_0$, $w_0$, $r$, $\vec{B}\cdot\vec{w}$, and $\chi_{\mathrm{half}}$ are all strictly invariant. Saved JSON non-collinear test gives invariant drift `2.2204e-16`.
3. **SymPy Series & Global Upper/Lower Bounds on $f(r^2) = (1 - \frac{1}{2}r^2 - \frac{1}{8}r^4) - \sqrt{1 - r^2}$:** Setting $t = r^2 \in (0, 1]$, SymPy gives the Taylor expansion $f(t) = \frac{1}{16}t^3 + \frac{5}{128}t^4 + O(t^5)$ (`r^6/16 + 5*r^8/128 + O(r^10)`), and the global two-sided bound
   $$\frac{r^6}{16} \le \left(1 - \frac{r^2}{2} - \frac{r^4}{8}\right) - \sqrt{1 - r^2} \le \frac{3}{8} r^6 \qquad \text{on } (0, 1].$$
   In the saved audit, $f(r^2)/r^6$ was checked at 20 points on $(0, 1]$ (`[0.064524, 0.375]`); the independent verification below strengthens this to an exact polynomial proof on all of $(0, 1]$.

### 13.2 Regime Comparisons vs. Exact Haar Control $Z_1(\beta a_e)$

With default gate radii $r_{\mathrm{sp}} = 0.5, r_t = 0.25$ and exact Haar control $K_{\mathrm{ex}} = Z_1(\beta a_e)$ (saddle-adapted composite Gauss-Legendre quadrature matching 50-digit `mpmath` $Z_1(\beta a_e)$ to `< 1e-12` relative error across $\beta \in \{4, \dots, 4096\}$):

1. **Both Halves Aligned ($|A_{\mathrm{sp}}| = 4 - 1/\beta$, $\alpha = \gamma = \arcsin\sqrt{0.5/\beta}$, $\chi_5 = \chi_6 = 1$):** Preserves the $O(1/\beta)$ behavior with $O(1/\beta^2)$ relative error:
   - $\beta = 4$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +1.703240\times 10^{-2}$ ($\beta^2\,\mathrm{err} = +0.2725$);
   - $\beta = 16$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +9.730129\times 10^{-4}$ ($\beta^2\,\mathrm{err} = +0.2491$);
   - $\beta = 64$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +6.040692\times 10^{-5}$ ($\beta^2\,\mathrm{err} = +0.2474$);
   - $\beta = 256$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +3.772288\times 10^{-6}$ ($\beta^2\,\mathrm{err} = +0.2472$).
2. **Both Halves Misaligned ($|A_{\mathrm{sp}}| = 4$, $\alpha = \gamma = \pi/2$, $\chi_5 = \chi_6 = 0$):** Reduces identically to the exact kernel ($\widetilde{\phi} = \phi_{\mathrm{ex}}$), with $|\log \widetilde{K} - \log K_{\mathrm{ex,quad}}| = 0.0$ across $\beta \in \{4, 64, 256, 4096\}$ (quadrature vs. `mpmath` control error $\le 5.25\times 10^{-9}$ at $\beta = 4096$).
3. **Aligned + Opposite Misaligned ($|A_{\mathrm{sp}}| = 4, \alpha = 0, \gamma = \pi$ at $\beta = 256$, $\chi_5 = 1, \chi_6 = 0$):** Because the saddle remains at $r_* = 0$, the error stays $O(1/\beta^2)$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +4.685395\times 10^{-6}$.

### 13.3 Worst-Case Failure in Mixed (One-Aligned / One-Misaligned) Configurations

Because $\chi_{\mathrm{half}}$ gates each half independently, whenever half 5 is aligned ($\chi_5 = 1$, replacing $w_0$ by $1 - \frac{1}{2}r^2 - \frac{1}{8}r^4$ inside $\phi_{\mathrm{app}}$) while half 6 is transverse/misaligned ($\chi_6 = 0$, e.g., $\gamma = \pi/2$), the misaligned half pulls the common $U_e$ saddle to $r_* = O(1)$ (near $1/\sqrt{26}$ when $\alpha = 0$), where $(1 - \frac{1}{2}r^2 - \frac{1}{8}r^4) - w_0 = +\Omega(r_*^6) > 0$. This induces an **exponential $+\Omega(\beta)$ overshoot** in $\log(\widetilde{K}/K_{\mathrm{ex}})$:

- **Default gate ($r_{\mathrm{sp}} = 0.5, r_t = 0.25$), $\alpha = 0, \gamma = \pi/2, |A_{\mathrm{sp}}| = 4$:**
  - $\beta = 4$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +0.016272$ (`rel_err = 0.016405`);
  - $\beta = 16$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +0.003556$ (`rel_err = 0.003563`);
  - $\beta = 64$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +0.002308$ (`rel_err = 0.002311`);
  - $\beta = 256$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +0.004053$ (`rel_err = 0.004062`);
  - $\beta = 4096$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +0.045968$ (`+1.1223e-5 * beta`, `rel_err = 0.047040`).
- **Tight weak-coupling gate ($r_{\mathrm{sp}} = r_t = 1/\beta$):** Does **not** cure the $+\Omega(\beta)$ failure, because $\alpha = 0$ has $\delta_t = 0 \le 1/\beta$ (so $\chi_5 = 1$ for every $r_t > 0$!), yielding the exact same $+\Omega(\beta)$ overshoot (`+0.045968 = +1.1223e-5 * beta` at $\beta = 4096$).
- **Section 12 negative points ($\chi_5 = 1, \chi_6 = 0$):** Pointwise positivity holds everywhere, but both still suffer $+\Omega(\beta)$ overshoot:
  - $\beta = 3000, \alpha = 1/12, \gamma = \pi/2$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +0.053931$ (`+1.798e-5 * beta`, `rel_err = 0.055412`);
  - $\beta = 4096, \alpha = 1/10, \gamma = \pi/2$: $\log(\widetilde{K}/K_{\mathrm{ex}}) = +0.079831$ (`+1.949e-5 * beta`, `rel_err = 0.083103`).

### 13.4 Computational Cost & Method Verdict

- **Keep Exact $Z_1(\beta a_e)$:** Exact Haar integration over $U_e \in SU(2)$ already has the elementary 1D closed form $K_{\mathrm{ex}} = Z_1(\beta a_e) = \frac{2 I_1(\beta a_e)}{\beta a_e}$ (~10 flops from $a_e = |A_{\mathrm{sp}} + A_5 + A_6|$), and satisfies reflection/Gram positivity $K_{\mathrm{ex}} = H_{\mathrm{ex}}^* H_{\mathrm{ex}} \ge 0$ and pointwise positivity everywhere.
- **Per-Half Gated $\widetilde{\phi}$ Is Strictly Inferior:** Integrating $\widetilde{\phi}(A_5, U_e; A_{\mathrm{sp}})\,\widetilde{\phi}(A_6, U_e; A_{\mathrm{sp}})$ over the common $U_e \in SU(2)$ has **no closed form** (requiring explicit 2D/3D Haar quadrature at every link evaluation), yet **still** suffers an unavoidable $+\Omega(\beta)$ exponential error whenever one half is aligned and the other is misaligned. Thus exact $Z_1(\beta a_e)$ should be kept.

### 13.5 Remaining Open Obstructions (and What This Method Cannot Improve)

- **Cannot beat exact $Z_1$ or eliminate the joint-configuration $O(\beta)$ obstruction:** Per-half gating cannot eliminate the mixed-case $+\Omega(\beta)$ error (which would require gating on the *joint* temporal/spatial alignment of both halves together), nor can it replace exact $Z_1(\beta a_e)$ without adding quadrature cost.
- **No multi-link / overlapping-link or mass-gap control:** Like Section 12, fiber Gram positivity applies only to staple-disjoint links, leaves coupled multi-link integrals across shared plaquettes/staples uncontrolled, and makes no uniform $N \sim L^3$ layer bound or spectral/mass-gap claim.

### 13.6 Independent Reproduction Check

Ran a standalone `<10s` verification script (`verify_sec13.py` in the scratch directory, leaving zero stray files in the repository) via `D:\glowww\.venv-train\Scripts\python.exe` (`0.83s`, exit `0`, SymPy, 50-digit `mpmath`, and independent $2\times 2$ complex $SU(2)$ matrix arithmetic):
- **Part (a) (SymPy global proof & $2\times 2$ complex $SU(2)$ gauge invariance):** SymPy confirmed `5*t^4/128 + t^3/16` (`t = r^2`) and proved the bounds globally on $(0, 1]$ via exact polynomial factorization and Sturm root isolation:
  `P_low(t)^2 - (1 - t) = t^4*(t^2 + 4*t + 20)/256 > 0` and `P_high(t)^2 - (1 - t) = t^3*(t - 1)*(9*t^2 + 15*t + 40)/64 <= 0` on $(0, 1]$ (with `P_low(1) = 5/16 > 0`, `P_high(1) = 0`, and both strictly decreasing on $[0, 1]$). Direct $2\times 2$ complex $SU(2)$ matrix evaluation of $\log \widetilde{\phi}$ across $\beta \in \{4, 64\}$, aligned/misaligned/intermediate ramp states, and multiple $U_e$ confirmed gauge invariance to `5.684e-14`.
- **Part (b) (Independent quadrature for $\beta = 4, 6\times 6$ Gram matrix):** Replacing the script's `(28-pt midpoint, GL48, GL32)` grid with an independent Gauss-Legendre grid `GL(40, 64, 44)` reproduced positivity of the $\beta = 4, c_{\mathrm{sp}} = 4.0$, $6\times 6$ class Gram matrix: $\lambda_{\min} = +1.67147169\times 10^{-11} > 0$, $\lambda_{\max} = 4.78116942\times 10^{-2}$.
- **Part (c) (Independent Haar quadrature, worst-case $+\Omega(\beta)$ overshoot, & Section 12 negative points):** An independent multi-scale dyadic/saddle composite Gauss-Legendre integrator (`n_psi=96, n_u=72` per subinterval) matched 50-digit `mpmath` $Z_1(\beta a_e)$ (`ctrl_err <= 3.64e-12` across all tested cases; `0.00` at $\beta = 4096, \alpha = 0, \gamma = \pi/2$), explicitly verified finite $\min \log \widetilde{\phi}$ (confirming genuine pointwise positivity, whereas `audit_haar_halfstep_gating.py` leaves `min_phi_tilde5/6` hardcoded to `0.0`), and matched all saved JSON `log(K~/Kex)` values to `< 1e-10`:
  - At $\alpha = 0, \gamma = \pi/2, |A_{\mathrm{sp}}| = 4$, both $r_t = 0.25$ and $r_t = 1/\beta$ gave identical values at $\beta = 4, 64, 256, 4096$: `+0.01627167`, `+0.00230831`, `+0.00405335`, and `+0.04596755` (`+1.122255e-5 * beta`), approaching the 1D saddle asymptote $\lim_{\beta\to\infty} \beta^{-1}\log(\widetilde{K}/K_{\mathrm{ex}}) = \max_{r\in[0,1]}[3(1 - \frac{1}{2}r^2 - \frac{1}{8}r^4) + 2\sqrt{1-r^2} + r] - \sqrt{26} = +1.094225\times 10^{-5}$ (`+1.101201e-5` observed at $\beta = 16384$);
  - Confirmed Section 12 negative points (`+0.05393075` at $\beta = 3000, \alpha = 1/12, \gamma = \pi/2$; `+0.07983052` at $\beta = 4096, \alpha = 1/10, \gamma = \pi/2$), aligned $O(1/\beta^2)$ scaling (`beta^2 * err = +0.27252 -> +0.24722`), opposite aligned `+4.685395e-6` at $\beta = 256$, and exact misaligned equality across $\beta = 4\dots 4096$.

---

## 14. Independent Verification: Reflection-Symmetric Tilt, Spectral Ratio Derivatives, and $(V, a)$-Uniformity Audit

Verified [audit_spectral_tilt_derivatives.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_spectral_tilt_derivatives.py) and [results_spectral_tilt_derivatives.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_spectral_tilt_derivatives.json) (`elapsed_sec = 7.13s` recorded in saved JSON; zero mass-gap claim, no $(V, a)$-uniform spectral bound).

### 14.1 Reflection-Symmetric Tilt: Positivity Survival vs. Failure

Consider the reflection-symmetric two-step transfer interpolation around the exact Haar-integrated kernel $T_0 = K_{\mathrm{ex}}^* K_{\mathrm{ex}}$:
$$T(\theta)(X_-, X_+) = \int d\mu_0(X_-, V_-; X_0'; X_+, V_+)\,e^{\theta S(X_-, V_-; X_0'; X_+, V_+)}, \qquad d\mu_0 \propto \Phi_{\mathrm{ex}}(X_-, V_-; X_0')\,\Phi_{\mathrm{ex}}(X_+, V_+; X_0')\,dX_0'\,dV_-\,dV_+,$$
with $T_k := \left.\frac{d^k}{d\theta^k}T(\theta)\right|_{\theta=0} = \int d\mu_0\, S^k$.

1. **What survives for all $\theta \in \mathbb{R}$:**
   - **Self-adjointness ($T(\theta)^* = T(\theta)$):** When $S$ is symmetric under time-slice reflection $(X_-, V_-) \leftrightarrow (X_+, V_+)$ (true for $S = F_2^{\mathrm{poly}} - F_{\mathrm{ex}}$ since $D_e, a_e$ are symmetric in $a_3, a_4$), $T(\theta)$ is Hermitian/real symmetric on $L^2$.
   - **Spatial gauge invariance:** Holds whenever $S$ is invariant under spatial slice gauge transformations.
   - **Entrywise kernel positivity ($T(\theta)(X_-, X_+) > 0$):** Because $\Phi_{\mathrm{ex}} > 0$ and $e^{\theta S} > 0$ everywhere, the integral kernel remains strictly positive pointwise for every $\theta \in \mathbb{R}$.
   - **Simple Perron–Frobenius ground state ($\lambda_0(\theta) > 0$):** By Perron–Frobenius / Jentzsch for strictly positive self-adjoint compact (or finite-matrix) kernels, $\lambda_0(\theta) > \max_{k \ge 1}|\lambda_k(\theta)|$ is simple with strictly positive eigenfunction $\psi_0(\theta) > 0$.
   - **Local Kato/Rellich analyticity:** On a neighborhood $|\theta| < \theta_*(V, a)$, isolated eigenvalues remain simple and analytic, and finite-multiplicity degenerate eigenspaces split along real-analytic branches.
2. **What fails immediately ($\theta \ne 0$):**
   - **Global operator PSD ($T(\theta) \ge 0$) FAILS:** Because $S$ couples $(X_-, V_-)$ and $(X_+, V_+)$ across the shared $X_0'$ link, $T(\theta)$ is no longer a Gram product $H^* H$. Even on the rank-1 PSD kernel $T_0 = \bigl(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\bigr)$ with $|S_{ij}| \le 1$ ($S = \bigl(\begin{smallmatrix}-1&1\\1&-1\end{smallmatrix}\bigr)$), $T(\theta) = T_0 \odot e^{\theta S}$ has $\lambda_{\min}(0.1) = -2\sinh(0.1) = -0.20033350 < 0$ (and a full-rank positive $4\times 4$ Gram example loses PSD for **both** $\theta = +0.1$ and $\theta = -0.1$).
   - **Operator domination ($\pm T_1 \le \|S\|_\infty T_0$) FAILS:** Pointwise $|T_1(x,y)| \le \|S\|_\infty T_0(x,y)$ does **not** imply $-\|S\|_\infty T_0 \le T_1 \le \|S\|_\infty T_0$ as quadratic forms: on the $2\times 2$ counterexample ($\|S\|_\infty = 1$), $\operatorname{spec}(T_0 + T_1) = \{-2.0, +2.0\}$ is indefinite. What *does* hold rigorously is the Schur/entrywise spectral-norm bound $\|T_k\|_2 \le \|S\|_\infty^k \|T_0\|_2 = \|S\|_\infty^k \lambda_0$.

### 14.2 Physical Time Step $2a(\beta)$

Because $K_{\mathrm{ex}}$ advances Euclidean time by one lattice spacing $a(\beta)$, the two-step exact kernel $T_0 = K_{\mathrm{ex}}^* K_{\mathrm{ex}} = e^{-2a(\beta) H}$ advances Euclidean time by $\tau_{\mathrm{step}} = 2a(\beta)$. Therefore, on any isolated (or branch-tracked) eigenvalue ratio $\lambda_0(\theta)/\lambda_n(\theta)$, the physical excitation energy is
$$\Delta E_n(\theta) := E_n(\theta) - E_0(\theta) = \frac{1}{2a(\beta)} \log \frac{\lambda_0(\theta)}{\lambda_n(\theta)}, \qquad \left.\frac{d^k}{d\theta^k} \Delta E_n(\theta)\right|_{\theta=0} = \frac{1}{2a(\beta)} \left.\frac{d^k}{d\theta^k}\log\frac{\lambda_0(\theta)}{\lambda_n(\theta)}\right|_{\theta=0}.$$
Consequently, every lattice-step derivative is amplified by $1/(2a(\beta))$ as $\beta \to \infty$ ($a(\beta) \to 0$).

### 14.3 Exact 1st & 2nd Derivatives (Non-Degenerate & Degenerate Splitting)

For $T(\theta) = T_0 + \theta T_1 + \frac{\theta^2}{2} T_2 + O(\theta^3)$:

1. **Simple eigenvalue $\lambda_n(0)$ with normalized eigenvector $\psi_n$:**
   $$\left.\frac{d}{d\theta}\log\lambda_n(\theta)\right|_0 = \frac{\langle \psi_n, T_1 \psi_n\rangle}{\lambda_n}, \qquad \left.\frac{d^2}{d\theta^2}\log\lambda_n(\theta)\right|_0 = \underbrace{\left(\frac{\langle \psi_n, T_2 \psi_n\rangle}{\lambda_n} - \left(\frac{\langle \psi_n, T_1 \psi_n\rangle}{\lambda_n}\right)^2\right)}_{\text{raw variance } \mathrm{raw\_var}(n)} + \underbrace{2 \sum_{k \ne n} \frac{|\langle \psi_k, T_1 \psi_n\rangle|^2}{\lambda_n (\lambda_n - \lambda_k)}}_{\text{eigenvector response } \mathrm{eig\_resp}(n)}.$$
   - **Vacuum ($n=0$):** Since $\psi_0 > 0$ and $d\mu_0 > 0$, $\psi_0(X_-) d\mu_0 \psi_0(X_+)/\lambda_0$ is a true probability measure, so $\mathrm{raw\_var}(0) = \mathrm{Var}_{w_0}(S) \ge 0$; likewise $\lambda_0 - \lambda_k > 0$ gives $\mathrm{eig\_resp}(0) \ge 0$.
   - **Excited state ($n=1$):** $\psi_1$ changes sign, so $\psi_1 d\mu_0 \psi_1/\lambda_1$ is a signed measure and $\mathrm{raw\_var}(1)$ can be **negative** (observed in $Q_8$ below). In $\frac{d^2}{d\theta^2}\log(\lambda_0/\lambda_1) = \mathrm{d2\_log}(0) - \mathrm{d2\_log}(1)$:
     - **Same symmetry sector ($\psi_1 \in A_1^{++}$, $\langle\psi_0, T_1\psi_1\rangle \ne 0$):** Subtracting $\mathrm{eig\_resp}(1)$'s $k=0$ term produces a strictly positive **level-repulsion contribution** $- \frac{2|\langle\psi_0, T_1\psi_1\rangle|^2}{\lambda_1(\lambda_1 - \lambda_0)} = +\frac{2|\langle\psi_0, T_1\psi_1\rangle|^2}{\lambda_1(\lambda_0 - \lambda_1)} > 0$ (adding to vacuum's $+\frac{2|\langle\psi_0, T_1\psi_1\rangle|^2}{\lambda_0(\lambda_0 - \lambda_1)} > 0$).
     - **Sector-decoupled ($\psi_1 \in \Gamma \perp A_1^{++}$):** Gauge/lattice-symmetry invariance of $T_1$ forces $\langle\psi_0, T_1\psi_1\rangle = 0$; the $0 \leftrightarrow 1$ repulsion vanishes identically, leaving only intra-$\Gamma$ transitions $k \ge 2$ ($\lambda_1 - \lambda_k > 0$, so $\mathrm{eig\_resp}(1) \ge 0$, contributing negatively to $\frac{d^2}{d\theta^2}\log(\lambda_0/\lambda_1)$).
2. **Degenerate eigenspace $V_1 = \ker(T_0 - \lambda_1 I)$ with projector $P_1$ and reduced resolvent $R_1 = (I - P_1)(\lambda_1 - T_0)^{-1}(I - P_1)$:**
   - **1st-order splitting:** Eigenvalues $\mu$ of $M^{(1)} = P_1 T_1 P_1$ determine $\left.\frac{d}{d\theta}\log\lambda_{1,\alpha}\right|_0 = \mu/\lambda_1$.
   - **2nd-order splitting:** On each residual degenerate sub-block $V_{1,\mu} = \ker(P_1 T_1 P_1 - \mu P_1)$ (projector $P_{1,\mu}$), the effective 2nd-order operator is
     $$M_\mu^{(2)} = P_{1,\mu}\bigl(T_2 + 2\,T_1 R_1 T_1\bigr) P_{1,\mu},$$
     whose eigenvalues $\lambda^{(2)}_{\mu, r}$ (with eigenvectors $\psi_r \in V_{1,\mu}$) yield $\left.\frac{d^2}{d\theta^2}\log\lambda_{1,\mu,r}\right|_0 = \frac{\lambda^{(2)}_{\mu, r}}{\lambda_1} - \left(\frac{\mu}{\lambda_1}\right)^2 = \bigl(\frac{\langle\psi_r, T_2\psi_r\rangle}{\lambda_1} - \frac{\mu^2}{\lambda_1^2}\bigr) + \frac{2\langle\psi_r, T_1 R_1 T_1 \psi_r\rangle}{\lambda_1}$.

### 14.4 Numerical Verification (SymPy, Synthetic Models, and 176-State $Q_8$ Gauge-Invariant Transfer)

1. **SymPy & Synthetic Models:** Saved audit confirms exact $2\times 2$ SymPy match for $\frac{d}{d\theta}\log(\lambda_0/\lambda_1)$ and $\frac{d^2}{d\theta^2}\log(\lambda_0/\lambda_1)$; $4\times 4$ positive Gram tilt gives `d1_ana = +0.297718118` (`FD +0.297718111`), `d2_ana = -0.963327424` (`FD -0.963327529`, split into `d2_raw_var_only = +0.195517` and `eig_resp_diff = -1.158845`); degenerate models verify both 1st-order split (`D1`: $\log\lambda_{1,\alpha}$ derivatives `d1 = +0.544263, -0.294263`, `d2 = +0.249196, +0.176450`) and 2nd-order split (`D2`, $P_1 T_1 P_1 = 0.2 I_2$: `d1 = +0.25, +0.25`, `d2 = +0.709172, +0.164787`).
2. **176-state gauge-invariant $Q_8$ two-step transfer tilted by $S = F_2^{\mathrm{poly}} - F_{\mathrm{ex}}$ (all `exc_mult = 1`):**
   - $\beta = 1.0$: $\lambda_0 = 3.510707\times 10^{-5}$, $\lambda_1/\lambda_0 = 0.20164551$, $\mathrm{gap}_{1,2} = 0.154427$, $\|S\|_\infty = 0.164910$, `d1 = -8.200106e-02` (`FD -8.200106e-02`, `bound_d1 = 4.196e-01`), `d2 = +5.309381e-03` (`FD +5.309153e-03`, `bound_d2 = 5.018e-01`), `vac_raw_var = +2.4431e-03`, `exc_raw_var = -3.2895e-03 < 0`, `vac_eig_resp = +1.6264e-04`, `exc_eig_resp = +5.8590e-04`.
   - $\beta = 2.0$: $\lambda_0 = 1.910111\times 10^{-7}$, $\lambda_1/\lambda_0 = 0.95447637$, $\mathrm{gap}_{1,2} = 0.634808$, $\|S\|_\infty = 0.354853$, `d1 = -3.960789e-04` (`FD -3.960789e-04`, `bound_d1 = 6.264e-03`), `d2 = +2.476726e-04` (`FD +2.478295e-04`, `bound_d2 = 1.818e-03`), `vac_raw_var = +1.7746e-04`, `exc_raw_var = -5.8852e-05 < 0`, `vac_eig_resp = +1.8055e-05`, `exc_eig_resp = +6.6961e-06`.
   - $\beta = 4.0$: $\lambda_0 = 8.816726\times 10^{-9}$, $\lambda_1/\lambda_0 = 0.99992309$, $\mathrm{gap}_{1,2} = 0.235770$, $\|S\|_\infty = 2.341112$, `d1 = +2.194236e-06` (`FD +2.194236e-06`, `bound_d1 = 1.031e-04`), `d2 = +7.119440e-07` (`FD +7.104832e-07`, `bound_d2 = 1.495e-04`), `vac_raw_var = +5.8644e-07`, `exc_raw_var = -1.2068e-07 < 0`, `vac_eig_resp = +5.0757e-09`, `exc_eig_resp = +2.5494e-10`.

### 14.5 Strongest Rigorous Non-Uniform Bound vs. Exact Missing Inequalities for $(V, a)$-Uniformity

1. **Strongest rigorous non-uniform Kato/Schur bound (fixed finite $V$ and $\beta$, isolated $\lambda_1$ with $\delta_1 = \min(\lambda_0 - \lambda_1, \lambda_1 - \lambda_{\mathrm{next}}) > 0$):**
   Using $\|R_0\|_2 = (\lambda_0 - \lambda_1)^{-1}$, $\|R_1\|_2 = \delta_1^{-1}$, and the entrywise-positivity norm bound $\|T_k\|_2 \le \|S\|_\infty^k \lambda_0$:
   $$\left|\frac{d}{d\theta}\log\frac{\lambda_0}{\lambda_1}\right|_0 \le \left(\frac{1}{\lambda_0} + \frac{1}{\lambda_1}\right)\|T_1\|_2 \le \|S\|_\infty \left(1 + \frac{\lambda_0}{\lambda_1}\right),$$
   $$\left|\frac{d^2}{d\theta^2}\log\frac{\lambda_0}{\lambda_1}\right|_0 \le \|T_2\|_2\left(\frac{1}{\lambda_0}+\frac{1}{\lambda_1}\right) + \|T_1\|_2^2\left(\frac{1}{\lambda_0^2}+\frac{1}{\lambda_1^2}\right) + 2\|T_1\|_2^2\left(\frac{1}{\lambda_0(\lambda_0-\lambda_1)} + \frac{1}{\lambda_1\delta_1}\right).$$
2. **Exact missing inequalities required for $(V, a)$-uniformity (why the non-uniform bound blows up as $V \to \infty$ or $a(\beta) \to 0$):**
   - **Volume ($V \propto N \sim L^3$) cluster/translation cancellation:** Because $S = \sum_{e} S_e$ is extensive, $\|S\|_\infty = O(N)$, $\|T_1\|_2/\lambda_0 = O(N)$, and $\|T_2\|_2/\lambda_0 = O(N^2)$, causing the non-uniform Kato/Schur bounds to diverge as $O(N)$ (1st order) and $O(N^2)$ (2nd order) while shrinking the Kato convergence radius as $O(1/N)$. A $(V, a)$-uniform bound on $\Delta E(\theta)$ requires **rigorous cluster/translation cancellation** between vacuum and excited states for (i) extensive $O(N)$ expectations $\langle S\rangle_{\mathrm{vac}} - \langle S\rangle_{\mathrm{exc}}$, (ii) extensive $O(N)$ / $O(N^2)$ variances/covariances in $\mathrm{raw\_var}$, and (iii) extensive $O(N)$ disconnected eigenvector-response terms in $\mathrm{eig\_resp}$ (where $T_1 = \sum_e T_{1,e}$ creates bulk vacuum fluctuations away from the excitation).
   - **UV scaling ($1/\beta^2$ vs. $a(\beta)^4$):** Even per unit excitation, $S_e = F_2^{\mathrm{poly}} - F_{\mathrm{ex}}$ scales as $O(1/\beta^2)$ on typical perturbative links (and $O(\beta)$ on large fields). Dividing by $2a(\beta)$ yields $\frac{1}{2a(\beta)} O(1/\beta^2) \to \infty$ exponentially in $\beta$ since $a(\beta) \sim e^{-c\beta}$. Uniformity as $a \to 0$ requires proving the vacuum-vs-excited physical difference cancels down to **$O(a(\beta)^4)$** (or at least $O(a(\beta))$ per $2a$ step) rather than the bare UV $1/\beta^2$ scale.
   - **Uniform spectral gap ($E_{\mathrm{next}} - E_n \ge m_0 > 0$):** In the excited-state resolvent denominator, $\lambda_n - \lambda_k = \lambda_n(1 - e^{-2a(E_k - E_n)}) \sim 2a(E_k - E_n)\lambda_n$. Controlling $1/(2a(E_{\mathrm{next}} - E_n))$ in $\mathrm{eig\_resp}$ uniformly in $(V, a)$ requires an *a priori* uniform positive physical gap $E_{\mathrm{next}} - E_n \ge m_0 > 0$ in the sector coupled by $T_1$ (no mass-gap claim is proved here).

### 14.6 Independent Reproduction Check

Ran a standalone `<10s` verification script (`verify_sec14.py` in scratch, zero stray repo files) via `D:\glowww\.venv-train\Scripts\python.exe` (`2.57s`, exit `0`, SymPy, 50-digit `mpmath`, and explicit $2\times 2$ complex $SU(2)$ matrix arithmetic):
- **Part (a):** Verified $\frac{1}{2a}\log(\lambda_0/\lambda_1) = E_1 - E_0$ symbolically on $T_0 = e^{-2aH}$; confirmed the $2\times 2$ rank-1 counterexample (`eig(T0+T1) = [-2.0, 2.0]`, `eig(T(0.1)) = [-0.200334, 2.010008]`) and built a full-rank positive $4\times 4$ Gram kernel failing **both** $\pm T_1 \le \|S\|_\infty T_0$ (`min eig = -3.9702`) and losing PSD for **both** $\theta = \pm 0.1$ (`min eig = -0.3976`), while preserving self-adjointness, entrywise positivity, PF simple $\lambda_0 > 0$ with $\psi_0 > 0$, and Schur norm $\|T_1\|_2 \le \|S\|_\infty \|T_0\|_2$.
- **Part (b):** SymPy symbolically verified both same-sector $A_1^{++}$ coupling (explicitly isolating the positive level-repulsion term $-\frac{2 b_{01}^2}{\lambda_1(\lambda_1 - \lambda_0)} > 0$) and sector-decoupled $\Gamma \perp A_1^{++}$ ($0 \leftrightarrow 1$ repulsion vanishes; intra-$\Gamma$ repulsion enters negatively), plus the exact $\theta^4$ characteristic-polynomial identity `char_poly[theta^4] == (gap01/4)*det(P1*(T2 + 2*T1*R1*T1)*P1 - L2*I)` for 2nd-order degenerate splitting. Independent 50-digit `mpmath` 5-point $O(h^4)$ finite differences matched analytic formulas on a fresh $5\times 5$ Gram exponential tilt (`d1 err = 4.03e-16`, `d2 err = 2.43e-15`) and directly on the ratio $\log(\lambda_0/\lambda_{1,\alpha})$ for both degenerate models `D1` (1st-order split, errors $\le 2.0\times 10^{-14}$) and `D2` (2nd-order split, errors $\le 8.8\times 10^{-15}$).
- **Part (c):** Independently constructed the 176-orbit $Q_8$ gauge-invariant basis from explicit $2\times 2$ complex $SU(2)$ matrices and exact conjugation orbits (verifying $W_p = W_m^T$ to `1e-15`, $T_0^{(512)} > 0$, and `||T_k||_2 <= ||S||_inf^k`), reproducing all saved JSON fields at $\beta = 1.0$ and $\beta = 2.0$ to `< 1e-11` and confirming 4th-order central FD (`< 1e-7`) plus Kato bounds; additionally observed $\langle \psi_0, T_1 \psi_1\rangle = +3.17\times 10^{-17}$ ($\beta=1$) and $-1.33\times 10^{-18}$ ($\beta=2$), confirming $\psi_1$ is sector-decoupled from $A_1^{++}$ in $Q_8$.
- **Part (d):** Verified on an $N$-site tensor-product transfer operator ($N = 1, 2, 4$) that $\mathrm{d1\_vac} = N \cdot \mathrm{d1}_0$ and $\mathrm{d2\_vac} = N \cdot \mathrm{d2}_0$ grow extensively while exact $\mathrm{d1\_diff} = 0.519242$ and $\mathrm{d2\_diff} = 0.141521$ remain $O(1)$ by exact cancellation, whereas the non-uniform Kato/Schur bounds grow as $O(N)$ / $O(N^2)$ (`bnd_d1 = 2.0496 -> 3.9000 -> 7.5366`).

---

## 15. Independent Verification: Sparse-Layer Symmetries, Finite-Time Correlator Cumulant Cancellation, and Conditional Wilson Volume Bounds

Verified [audit_layer_symmetries_and_correlator_cancellation.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_layer_symmetries_and_correlator_cancellation.py) and [results_layer_symmetries_and_correlator_cancellation.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_layer_symmetries_and_correlator_cancellation.json) (`elapsed_sec = 1.12s` recorded in saved JSON; zero mass-gap claim, no unconditional large-$\beta$ continuum bound).

### 15.1 Sparse Staple-Disjoint Layer Symmetries & Source vs. Kernel Coset Averaging

On the spatial $4^3$ periodic lattice ($192 = 3 \times 4^3$ undirected spatial links), consider a single staple-disjoint sparse layer $L_1 = \{(x_1, 2j_2, 2j_3; \mu=1)\}$ (isomorphic to $\mu=0$ used in code, $|L_1| = 16$ links) under the full spatial symmetry group $G_{\mathrm{sp}} = \mathbb{Z}_4^3 \rtimes O_h$ ($|G_{\mathrm{sp}}| = 64 \times 48 = 3072$):

1. **Exact stabilizer and coset index ($4^3$):**
   - $\operatorname{Stab}_{G_{\mathrm{sp}}}(L_1) = \bigl(\mathbb{Z}_4 \times (2\mathbb{Z}_4)^2\bigr) \rtimes D_{4h}$ has exact order $16 \times 16 = 256$ (pure translation stabilizer $\mathbb{Z}_4 \times (2\mathbb{Z}_4)^2$ of order $16$; origin-fixing point stabilizer $D_{4h}$ of order $16$).
   - Consequently $|\operatorname{Orbit}(L_1)| = 3072 / 256 = 12$, decomposing cleanly as $3 \text{ axes} \times 4 \text{ transverse parity cosets}$.
2. **Irrep breaking ($E^{++}$) vs. coset restoration:**
   - Counting spatial plaquettes touching $L_1$ in the three coordinate planes $(xy, xz, yz)$ gives `[32, 32, 0]`: every link in $L_1$ touches $2$ plaquettes in each longitudinal plane and $0$ in the transverse plane, producing a nonzero $E^{++}$ quadrupole imbalance $32 + 32 - 2\cdot 0 = 64$ (alongside $p_\perp = \pi$ translations) that mixes $A_1^{++}$ with $E^{++}$ and splits $O_h$ multiplets.
   - Averaging over all $12$ cosets restores `[64/3, 64/3, 64/3]` ($E^{++}$ imbalance $= 0$) and restores full $\mathbb{Z}_L^3 \rtimes O_h$ symmetry.
3. **Source averaging vs. kernel averaging ($1\text{st}$ vs. $2\text{nd}$ order):**
   For coset observables $\{S_r\}_{r=1}^{|O|}$ with $\bar{S} := \frac{1}{|O|}\sum_r S_r$, define
   $$T_{\mathrm{src}}(\theta) := \int d\mu_0\, e^{\theta \bar{S}}, \qquad T_{\mathrm{ker}}(\theta) := \frac{1}{|O|} \sum_{r \in O} \int d\mu_0\, e^{\theta S_r}.$$
   Both $T_{\mathrm{src}}(\theta)$ and $T_{\mathrm{ker}}(\theta)$ commute with $G_{\mathrm{sp}}$ for all $\theta \in \mathbb{R}$. Expanding at $\theta = 0$:
   - **Exact $1\text{st}$-order agreement:** $T_{\mathrm{src}}^{(1)} = \int d\mu_0\,\bar{S} = T_{\mathrm{ker}}^{(1)}$, so every simple eigenvalue (and $\frac{d}{d\theta}\log(\lambda_0/\lambda_1)\big|_0$) agrees identically among single-layer, source-averaged, and kernel-averaged transfers.
   - **$2\text{nd}$-order coset-variance difference:**
     $$T_{\mathrm{ker}}^{(2)} - T_{\mathrm{src}}^{(2)} = \int d\mu_0\,\mathrm{Var}_{\mathrm{coset}}(S) \ge 0 \quad (\text{entrywise}), \qquad \mathrm{Var}_{\mathrm{coset}}(S) := \frac{1}{|O|}\sum_{r \in O} (S_r - \bar{S})^2.$$
   - **Verified on the $4$-site $C_4$ vs. $C_2$ model:** Single-coset $S_A$ breaks $C_4$ ($\|[P_{\mathrm{rot}}, T(0.2)]\|_\infty = 0.254994$) and splits the $k=1,3$ doublet ($|\lambda_2 - \lambda_3| > 0.05$), whereas both $T_{\mathrm{src}}$ and $T_{\mathrm{ker}}$ satisfy $\|[P_{\mathrm{rot}}, T(0.2)]\|_\infty = 0$ and preserve the doublet ($< 10^{-14}$). At $\theta = 0$, $\frac{d}{d\theta}\log(\lambda_0/\lambda_1)\big|_0 = -0.0033133916$ for all three (`one`, `src`, `ker`), while $\frac{d^2}{d\theta^2}\log(\lambda_0/\lambda_1)\big|_0$ differs cleanly (`one = +1.077651`, `src = -0.002012`, `ker = -0.021989`).

### 15.2 Exact Finite-Time Correlator Cumulant Cancellation (Before Any Limit)

Fix any finite lattice volume $V$, coupling $\beta$, and finite Euclidean time extent $M$ steps, with one tilted layer $S$ inserted between gauge-invariant observables $A = \mathcal{O}(t_1)$ and $B = \mathcal{O}(t_2)$. Define $E_\theta[X] := \frac{1}{Z(\theta)}\int d\mu_0\, e^{\theta S} X$ and the connected finite-time correlator $C_M(\theta) := E_\theta[AB] - E_\theta[A]E_\theta[B]$. Writing $\tilde{X} := X - \mathbb{E}_0[X]$ and joint cumulants $\kappa_2(A,B) := \mathbb{E}_0[\tilde{A}\tilde{B}]$, $\kappa_3(A,B,S) := \mathbb{E}_0[\tilde{A}\tilde{B}\tilde{S}]$, and
$$\kappa_4(A,B,S,S) := \mathbb{E}_0[\tilde{A}\tilde{B}\tilde{S}^2] - \kappa_2(A,B)\,\mathrm{Var}_0(S) - 2\,\mathrm{Cov}_0(A,S)\,\mathrm{Cov}_0(B,S),$$
the exact identities hold **before taking $M \to \infty$, $V \to \infty$, or $a \to 0$**:
$$\left.\frac{d}{d\theta}\log C_M(\theta)\right|_{\theta=0} = \frac{\kappa_3(A,B,S)}{\kappa_2(A,B)}, \qquad \left.\frac{d^2}{d\theta^2}\log C_M(\theta)\right|_{\theta=0} = \frac{\kappa_4(A,B,S,S)}{\kappa_2(A,B)} - \left(\frac{\kappa_3(A,B,S)}{\kappa_2(A,B)}\right)^2.$$

The three extensive disconnected pieces cancel algebraically at finite $(V, M, \beta)$:
1. **$\mathbb{E}_0[S]$** cancels identically for **all** $\theta \in \mathbb{R}$ by shift invariance of $E_\theta[\cdot]$ under $S \mapsto S - \mathbb{E}_0[S]$.
2. **$+\mathrm{Var}_0(S)\,\kappa_2(A,B)$** cancels via the partition-function denominator $Z(\theta)$ inside $\frac{d^2}{d\theta^2} E_\theta[\tilde{A}\tilde{B}]\big|_0 = \mathbb{E}_0[\tilde{A}\tilde{B}\tilde{S}^2] - \mathrm{Var}_0(S)\,\kappa_2(A,B)$.
3. **$+2\,\mathrm{Cov}_0(A,S)\,\mathrm{Cov}_0(B,S)$** cancels via the connected subtraction $-E_\theta[\tilde{A}]E_\theta[\tilde{B}]$, whose second derivative at $\theta=0$ is $-2\,\mathrm{Cov}_0(A,S)\,\mathrm{Cov}_0(B,S)$.

### 15.3 $N$-Site Product Cancellation & Coupled-Ring Spatial Decay

1. **Exact $N$-site product transfer ($N \in \{1, 2, 4, 16, 64\}$, $M=4$ blocks, $A, B$ at site $0$):**
   The vacuum mean $\mathbb{E}_0[S] = N \cdot (+0.145861)$ and variance $\mathrm{Var}_0(S) = N \cdot (+0.077193)$ grow linearly as $O(N)$ (`0.1459 -> 9.3351` and `0.0772 -> 4.9403`), whereas both `d1_logC = +0.41399004` and `d2_logC = -0.09683904` remain strictly $N$-independent to machine precision.
2. **Coupled 1D periodic ring ($N \in \{4, 6, 8\}$, $J_{\mathrm{sp}} = 0.25$, $\kappa_t = 0.8$):**
   While $\mathrm{Var}_0(S)$ grows linearly (`0.02089 -> 0.03117 -> 0.03972`), making the unconditional Cauchy–Schwarz centering bound grow as $O(\sqrt{N})$ (`0.06641 -> 0.08410 -> 0.09624`), the spatial contribution $|\kappa_3(A, B, s_x)|/\kappa_2(A,B)$ decays rapidly with ring distance $d = \min(x, N-x)$ (`0.023994 -> 0.003924 -> 0.000254 -> 0.000173 -> 8.57e-5` at $N=8$), keeping $\sum_x |\kappa_3|/\kappa_2$ (`0.027631 -> 0.028456 -> 0.028431`), `d1_logC` (`+0.027631 -> +0.028456 -> +0.028431`), and `d2_logC` (`-0.007435 -> -0.007252 -> -0.007101`) uniformly $O(1)$ in $N$.

### 15.4 Strongest Wilson Volume Bound Under Stated Assumptions vs. Missing $(t_{\mathrm{phys}} \to \infty, a \to 0)$ Estimates

Decomposing the extensive layer tilt as $S = \sum_{x \in \Lambda} S_x$:

1. **Unconditional centering Cauchy–Schwarz bound (finite $V, M, \beta$):**
   Since $\mathbb{E}_0[S]$ cancels identically and $\kappa_3(A,B,S) = \mathbb{E}_0[(\tilde{A}\tilde{B} - \kappa_2)\tilde{S}]$,
   $$\left|\frac{d}{d\theta}\log C_M(0)\right| \le \frac{\sqrt{\mathrm{Var}_0(\tilde{A}\tilde{B})\,\mathrm{Var}_0(S)}}{\kappa_2(A,B)}, \qquad \left|\frac{d^2}{d\theta^2}\log C_M(0)\right| \le \frac{\sqrt{\mathrm{Var}_0(\tilde{A}\tilde{B})\,\mathrm{Var}_0(\tilde{S}^2)}}{\kappa_2(A,B)} + \left(\frac{d}{d\theta}\log C_M(0)\right)^2.$$
   Whenever $\mathrm{Var}_0(S) = O(V)$ (bounded local 2-point variance) and $\mathrm{Var}_0(\tilde{S}^2) = O(V^2)$, this unconditionally improves the naive Kato/Schur bounds from $O(V) \to O(\sqrt{V})$ at 1st order and $O(V^2) \to O(V)$ at 2nd order (without 2-point variance clustering, $\mathrm{Var}_0(S) \le \|S - \mathbb{E}_0[S]\|_\infty^2 = O(V^2)$ reverts to $O(V)$).
2. **Conditional $O(1)$-in-$V$ bound at fixed $(\beta, t_{\mathrm{phys}})$ under Assumption (CD):**
   Assume **summable connected clustering (CD)** of the local cumulants normalized by $\kappa_2(A,B) = C_M(0)$ at fixed $(\beta, t_{\mathrm{phys}})$ uniformly in $V$:
   $$\sum_{x \in \Lambda} \frac{|\kappa_3(A, B, S_x)|}{\kappa_2(A,B)} \le C_3(\beta, t_{\mathrm{phys}}) < \infty, \qquad \sum_{x, y \in \Lambda} \frac{|\kappa_4(A, B, S_x, S_y)|}{\kappa_2(A,B)} \le C_4(\beta, t_{\mathrm{phys}}) < \infty.$$
   Then
   $$\left|\frac{d}{d\theta}\log C_M(0)\right| \le C_3(\beta, t_{\mathrm{phys}}) = O_V(1), \qquad \left|\frac{d^2}{d\theta^2}\log C_M(0)\right| \le C_4(\beta, t_{\mathrm{phys}}) + C_3(\beta, t_{\mathrm{phys}})^2 = O_V(1).$$
   **Regime status:** Valid **unconditionally at strong coupling** $\beta < \beta_{\mathrm{KM}}$ (via cluster/polymer expansion) and **conditional at general $\beta$** (where uniform summable clustering in $V$ is unproved).
3. **Exact estimates still needed as $t_{\mathrm{phys}} \to \infty$ and $a(\beta) \to 0$:**
   - **Signal-normalized clustering as $t_{\mathrm{phys}} \to \infty$:** Because $\kappa_2(A,B) = C_M(0)$ decays exponentially with $t_{\mathrm{phys}}$, keeping $C_3(\beta, t_{\mathrm{phys}})$ and $C_4(\beta, t_{\mathrm{phys}})$ uniform in $t_{\mathrm{phys}}$ requires the connected 3- and 4-point correlators with $S_x$ to decay at least as fast in $t_{\mathrm{phys}}$ as $C_M(0)$ itself and remain spatially summable uniformly in $t_{\mathrm{phys}}$.
   - **Multi-layer $1/(2a)$ vs. $O(a^4)$ UV cancellation as $a \to 0$:** Replacing all $M = t_{\mathrm{phys}}/(2a(\beta))$ two-step transfers across $[0, t_{\mathrm{phys}}]$ (or converting a per-step shift to physical energy via $\frac{1}{2a(\beta)}$) introduces a $1/(2a(\beta))$ factor diverging exponentially in $\beta$. Continuum uniformity requires proving that the bare $O(1/\beta^2)$ (and $O(\beta)$ large-field) local defect $S_x$ cancels down to **$O(a(\beta)^4)$** inside the normalized cumulants.
   - **No gap assumption / finite-time bound $\ne$ mass-gap proof:** A $V$-uniform bound on $\log(C_M(\theta)/C_M(0))$ at finite $t_{\mathrm{phys}}$ does **not** establish a mass gap; extracting a positive physical gap requires uniform exponential decay of $C_M(0)$ and taking $t_{\mathrm{phys}} \to \infty$, $a \to 0$ without assuming an *a priori* spectral gap.

### 15.5 Independent Reproduction Check

Ran a standalone verification script (`verify_sec15.py` in scratch, zero stray repo files) via `D:\glowww\.venv-train\Scripts\python.exe` (`exit 0`):
- **Part (a):** Independently enumerated all $3072$ elements of $\mathbb{Z}_4^3 \rtimes O_h$ on the $192$ links of $4^3$; verified $|L_1|=16$, exact stabilizer factorization $\operatorname{Stab}(L_1) = (\mathbb{Z}_4 \times (2\mathbb{Z}_4)^2) \rtimes D_{4h}$ of order $16 \times 16 = 256$ and index $12$, plaquette plane touches `[32, 32, 0]` (`E++` imbalance `64`) vs. coset average `[64/3, 64/3, 64/3]` (`E++` imbalance `0.0e+00`), and exact $C_4$-model agreement with Rayleigh–Schrödinger analytic formulas and 5-point $O(h^4)$ finite differences (`< 1e-8`, matching saved JSON to `< 1e-5`), confirming $\|T_{\mathrm{ker}}^{(1)} - T_{\mathrm{src}}^{(1)}\| = 0$ and $T_{\mathrm{ker}}^{(2)} - T_{\mathrm{src}}^{(2)} = T_0 \odot \mathrm{Var}_{\mathrm{coset}}(S) \ge 0$ entrywise (`min = 0.0`, `max = 0.18`).
- **Part (b):** SymPy symbolically verified $C_M(0) = \kappa_2(A,B)$, $C_M'(0) = \kappa_3(A,B,S)$, $C_M''(0) = \kappa_4(A,B,S,S)$, the $\log C_M$ derivative formulas, exact shift-invariance ($S \mapsto S - c$) eliminating $\mathbb{E}_0[S]$ for all $\theta$, cancellation of $+\mathrm{Var}_0(S)\kappa_2$ by $Z(\theta)$, and cancellation of $+2\,\mathrm{Cov}_0(A,S)\mathrm{Cov}_0(B,S)$ by $-E_\theta[\tilde{A}]E_\theta[\tilde{B}]$.
- **Part (c):** Independently computed exact Kronecker-product cumulants for $N=1,2,3,4$ (confirming `d1_logC = +0.4139900385`, `d2_logC = -0.0968390416` identical to `1e-12` while $\mathbb{E}_0[S], \mathrm{Var}_0(S)$ scale as $O(N)$) and reproduced all $N=4,6,8$ coupled-ring metrics (`< 1e-12`) plus explicit pair-summed $\sum_{x,y} |\kappa_4(A,B,s_x,s_y)|/\kappa_2 = 0.006815 \to 0.006938 \to 0.006811 = O(1)$.

## 16. Independent Verification: Corrected 2nd-Derivative Bound, Degenerate Projected Perturbations, and Local $E^{++}$ Symmetry Selection

Verified [audit_sec16_bound_and_sector.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_sec16_bound_and_sector.py) and [results_sec16_bound_and_sector.json](file:///D:/yang-mills-mass-gap-lattice/proofs/results_sec16_bound_and_sector.json) (`elapsed_sec = 3.74s` recorded in saved JSON; zero mass-gap claim).

### 16.1 Erratum to Section 15.4: Corrected General 2nd-Derivative Cauchy–Schwarz Bound

In Section 15.4, the general finite-$(V, M, \beta)$ second-derivative Cauchy–Schwarz bound omitted the cross term $\frac{2|\mathrm{Cov}_0(A,S)\,\mathrm{Cov}_0(B,S)|}{|\mathrm{Cov}_0(A,B)|}$ (and absolute value on $\kappa_2(A,B) = \mathrm{Cov}_0(A,B)$) arising from $\kappa_4(A,B,S,S) = \mathrm{Cov}_0(\tilde{A}\tilde{B}, \tilde{S}^2) - 2\,\mathrm{Cov}_0(A,S)\,\mathrm{Cov}_0(B,S)$. Applying Cauchy–Schwarz to $\mathrm{Cov}_0(\tilde{A}\tilde{B}, \tilde{S}^2)$ yields the **corrected general bound**:
$$\left|\frac{d^2}{d\theta^2}\log C_M(0)\right| \le \frac{\sqrt{\mathrm{Var}_0(\tilde{A}\tilde{B})\,\mathrm{Var}_0(\tilde{S}^2)}}{|\mathrm{Cov}_0(A,B)|} + \frac{2\,|\mathrm{Cov}_0(A,S)\,\mathrm{Cov}_0(B,S)|}{|\mathrm{Cov}_0(A,B)|} + \left(\frac{d}{d\theta}\log C_M(0)\right)^2.$$
The omitted Section 15.4 form holds only when $\mathrm{Cov}_0(A,S)\,\mathrm{Cov}_0(B,S) = 0$ (as enforced by the exact $\sigma_{23}$ symmetry in Section 16.3).

- **Explicit bimodal counterexample:** Let $(S, Z) \in \{-1, +1\}^2$ be jointly uniform and set $A = B = S + 0.2\,Z$. Then $\mathrm{Var}_0(\tilde{S}^2) = 0$, $\mathrm{Cov}_0(A,S) = \mathrm{Cov}_0(B,S) = 1$, $\mathrm{Cov}_0(A,B) = 26/25 = 1.04$, and $C_M(\theta) = \mathrm{sech}^2(\theta) + 0.04$. The omitted Section 15.4 bound evaluates to `0.0`, which is **violated** by $\left|\frac{d^2}{d\theta^2}\log C_M(0)\right| = \frac{25}{13} \approx 1.923077$ (`d2_fd = -1.9230769`), while the missing cross term $\frac{2\cdot 1\cdot 1}{26/25} = \frac{25}{13} \approx 1.923077$ restores and saturates the corrected bound (`1.923077`).

### 16.2 Degenerate-Subspace Projection: $T'_{\mathrm{src}} = T'_{\mathrm{ker}}$ vs. Single-Coset $T'_1(L_1)$

Although single-coset $T'_1(L_1)$ and coset-averaged $T'_{\mathrm{src}} = T'_{\mathrm{ker}}$ give the same first-order derivative on simple eigenvalues, they differ as operators ($\|T'_1(L_1) - T'_{\mathrm{src}}\|_2 = 0.6175$ on the $4$-site $C_4$ model) and disagree on degenerate multiplets:
- Projecting onto the 2D degenerate $k=1,3$ doublet $V_{\mathrm{deg}}$ ($\lambda = 1.65$ of $T_0$), $M_{1,\mathrm{src}} = V_{\mathrm{deg}}^T T'_{\mathrm{src}} V_{\mathrm{deg}}$ and $M_{1,\mathrm{ker}} = V_{\mathrm{deg}}^T T'_{\mathrm{ker}} V_{\mathrm{deg}}$ coincide identically (`op_src_ker_err = 0.0`) as the scalar matrix $0.5825\,I_2$ (eigenvalues `[0.5825, 0.5825]`, preserving degeneracy).
- Single-coset $M_{1,\mathrm{one}} = V_{\mathrm{deg}}^T T'_1(L_1) V_{\mathrm{deg}}$ has eigenvalues `[0.0, 1.165]` (splitting the doublet by `1.165`), with $\|M_{1,\mathrm{one}} - M_{1,\mathrm{src}}\|_2 = 0.5825$.

### 16.3 Local 4D $SU(2)$ $E^{++}$ Observable, Exact $\sigma_{23}$ Selection, and Strong vs. Weak Coupling Status

On $4^3 \times 6$ $SU(2)$, pair the local $E^{++}$ observable $O_{E^{++}}(0, t) = \frac{1}{2}\mathrm{tr}\,U_{12}(0,t) - \frac{1}{2}\mathrm{tr}\,U_{13}(0,t)$ ($A$ at $t=1$, $B$ at $t=3$, $\Delta t = 2$) with the 16-link sparse layer $L_1 = \{(x_1, 2j_2, 2j_3; \mu=1)\}$ at $t=2$:

1. **Exact $\sigma_{23}$ vanishing of $\mathbb{E}_0[A], \mathbb{E}_0[B], \mathrm{Cov}_0(A,S), \mathrm{Cov}_0(B,S)$:** Under the coordinate swap $\sigma_{23}: (x_1, x_2, x_3) \mapsto (x_1, x_3, x_2)$, the Wilson measure is invariant, $\sigma_{23}(L_1) = L_1$ identically (making $S(L_1)$ $\sigma_{23}$-even), and $\sigma_{23}(O_{E^{++}}(0,t)) = -O_{E^{++}}(0,t)$ ($\sigma_{23}$-odd). Hence $\mathbb{E}_0[A] = \mathbb{E}_0[B] = \mathrm{Cov}_0(A,S) = \mathrm{Cov}_0(B,S) = 0$ identically at any $(\beta, L, T)$, removing the cross term in Section 16.1 automatically.
2. **Volume-uniform strong-coupling bound (numerator & denominator tracked separately, $\beta < \beta_{\mathrm{KM}}$):**
   - *Numerator ($\kappa_3, \kappa_4$):* Because $A, B, S_e$ are bounded local gauge-invariant functions ($\|A\|_\infty, \|B\|_\infty \le 2$, $\|S_e\|_\infty \le C_{\mathrm{link}}(\beta)$), the convergent Osterwalder–Seiler polymer expansion for $\beta < \beta_{\mathrm{KM}}$ implies $|\kappa_3(A,B,S_e)| \le C_3(\beta) e^{-m_{\mathrm{sc}}(\beta)(\Delta t + \mathrm{dist}_{\mathrm{sp}}(e,0))}$ and $|\kappa_4(A,B,S_e,S_{e'})| \le C_4(\beta) e^{-m_{\mathrm{sc}}(\beta)(\Delta t + \mathrm{dist}_{\mathrm{tree}}(\{0,e,e'\}))}$ with $m_{\mathrm{sc}}(\beta) > 0$ independent of $(L, T)$. Summing over $e \in L_1$ gives $|\kappa_3(A,B,S)| \le K_3(\beta) e^{-m_{\mathrm{sc}}(\beta)\Delta t}$ and $|\kappa_4(A,B,S,S)| \le K_4(\beta) e^{-m_{\mathrm{sc}}(\beta)\Delta t}$ uniformly in $(L, T)$.
   - *Denominator ($\kappa_2$ tracked separately):* At fixed $\Delta t = 2$ and $\beta < \beta_{\mathrm{KM}}$, the leading 8-plaquette strong-coupling tube gives $\kappa_2(A,B) = \frac{1}{2}(I_2(\beta)/I_1(\beta))^8 (1 + O(\beta^2)) \ge c_{\mathrm{den}}(\beta) > 0$ uniformly in $(L, T)$ ($1.0398\times 10^{-6}$ at $\beta = 0.8$). Hence $\left|\frac{d}{d\theta}\log C_M(0)\right|$ and $\left|\frac{d^2}{d\theta^2}\log C_M(0)\right|$ are proved $V$-uniform at fixed $(\beta < \beta_{\mathrm{KM}}, \Delta t = 2)$ without assuming a uniform spectral gap (while growing $\Delta t$ remains unclosed unless the numerator decay matches the $E^{++}$ tube exponent).
   - Raw 250-sweep MC estimates leave $\kappa_2$ statistically `unresolved` ($|\kappa_2| \le 2\,\mathrm{SE}$) at both couplings:
     - $\beta = 0.8$: $\kappa_2 = +8.011\times 10^{-3} \pm 7.239\times 10^{-3}$ ($1.11\,\mathrm{SE}$, `k2_resolved = false`), $\kappa_3 = -8.668\times 10^{-4} \pm 5.728\times 10^{-4}$, $\kappa_4 = +2.626\times 10^{-5}$, $\mathrm{Var}_0(S) = 6.239\times 10^{-3}$, $|\mathrm{Cov}_0(A,S)| = 0$.
     - $\beta = 4.0$: $\kappa_2 = +1.099\times 10^{-3} \pm 7.940\times 10^{-4}$ ($1.38\,\mathrm{SE}$, `k2_resolved = false`), $\kappa_3 = -3.475\times 10^{-5} \pm 7.220\times 10^{-5}$, $\kappa_4 = -5.941\times 10^{-6}$, $\mathrm{Var}_0(S) = 9.140\times 10^{-3}$, $|\mathrm{Cov}_0(A,S)| = 0$.
3. **What remains to be proved at weak coupling / continuum:**
   - **Spatial clustering of $\kappa_3, \kappa_4$ without assuming a mass gap:** Uniform-in-$V$ summability of $\kappa_3(A,B,S_x)$ and $\kappa_4(A,B,S_x,S_y)$ at weak coupling without assuming an *a priori* spectral gap.
   - **$V$-uniform lower bound on denominator $\kappa_2(A,B)$:** A $V$-uniform strictly positive lower bound on $\kappa_2(A,B)$ at fixed $t_{\mathrm{phys}}$ (without inferring upper variance bounds from lower bounds).
   - **UV scaling cancellation ($1/(2a)$ vs. $O(a^4)$):** Proving that the $1/(2a(\beta))$ physical conversion / multi-layer factor cancels against $O(a(\beta)^4)$ suppression in the normalized cumulants as $a \to 0$.

### 16.4 Independent Reproduction Check

Ran a standalone verification script (`verify_sec16.py` in scratch, zero stray repo files) via `D:\glowww\.venv-train\Scripts\python.exe` (`0.022s`, `exit 0`):
- **Part (a):** Exact rational (`Fraction`) and 50-digit `mpmath` 5-point finite-difference verification on the bimodal toy model confirmed $\mathrm{Var}_0(\tilde{S}^2)=0$, $\mathrm{Cov}_0(A,S)=\mathrm{Cov}_0(B,S)=1$, $\mathrm{Cov}_0(A,B)=26/25$, omitted bound `0.0` (violated), and $\left|\frac{d^2}{d\theta^2}\log C_M(0)\right| = 25/13 \approx 1.923077$ saturating the corrected bound (`1.923077`); additionally verified the general corrected inequality across 50 random probability distributions (`< 1e-12`).
- **Part (b):** Independently diagonalized $T_0$ to extract the degenerate $\lambda = 1.65$ doublet $V_{\mathrm{deg}}$, verifying $M_{1,\mathrm{src}} = M_{1,\mathrm{ker}} = 0.5825\,I_2$ (eigenvalues `[0.5825, 0.5825]`), whereas $M_{1,\mathrm{one}}$ yields eigenvalues `[0.0, 1.165]` and $\|M_{1,\mathrm{one}} - M_{1,\mathrm{src}}\|_2 = 0.5825$.
- **Part (c):** Verified $\sigma_{23}(L_1) = L_1$ combinatorially on $4^3$ ($16$ links) and on explicit random $4^3 \times 6$ $SU(2)$ configurations (Wilson action and $S(L_1)$ invariant to `< 1e-12`, $O_{E^{++}}(0,t) \mapsto -O_{E^{++}}(0,t)$ to `< 1e-13`), reproduced the leading strong-coupling 8-plaquette tube $\frac{1}{2}(I_2(0.8)/I_1(0.8))^8 = 1.039807\times 10^{-6}$, and confirmed all saved JSON values and unresolved (`< 2 SE`) status of $\kappa_2$ at $\beta = 0.8, 4.0$.


---

## 17. Strong-Coupling Connected Surfaces, Zero-Momentum vs. Local Correlator Ratio, Wraparound, Order of Limits, and $\beta$-Breakdown

*Script & raw outputs:* `proofs/audit_sec17_tubes_and_momenta.py` (`1.962s`, **zero Monte Carlo sweeps**), `proofs/results_sec17_tubes_and_momenta.json`, independently audited by `verifier-21` (`#173`). Keeps the exact Wilson kernel and the $\sigma_{23}$-odd local $E^{++}$ observable $O_{E^{++}}(\vec x, t) = \frac{1}{2}\mathrm{tr}\,U_{12}(\vec x, t) - \frac{1}{2}\mathrm{tr}\,U_{13}(\vec x, t) = \frac{1}{2}\chi_{1/2}(U_{12}) - \frac{1}{2}\chi_{1/2}(U_{13})$, with **one** tilted layer $L_1 = \{(\vec x, 0; \mu=1) : x_2, x_3 \in 2\mathbb{Z}_L\}$ placed halfway at $t=0$ between $A = O_{E^{++}}(\vec 0, -m)$ and $B = O_{E^{++}}(\vec 0, +m)$ ($\Delta t = 2m$).

### 17.1 Exact Strong-Coupling Leading Tube Coefficient & Minimal Deviations

1. **$SU(2)$ Character Expansion:**
   $$\exp\!\left(\frac{\beta}{2}\mathrm{tr}\,U_p\right) = c_0(\beta)\sum_{j \in \frac{1}{2}\mathbb{Z}_{\ge 0}} (2j+1)\,u_j(\beta)\,\chi_j(U_p), \qquad c_0(\beta) = \frac{2I_1(\beta)}{\beta}, \quad u_j(\beta) = \frac{I_{2j+1}(\beta)}{I_1(\beta)},$$
   with $u_{1/2}(\beta) = I_2(\beta)/I_1(\beta)$ (verified against 50-digit 1D Haar integrals across $\beta \in \{0.4, 0.8, 1.5\}$ and $j \in \{1/2, 1, 3/2\}$ to max error $2.67\times 10^{-51}$).
2. **Exact Closed-$S^2$ Tube Evaluation:**
   For any closed oriented $S^2$ 2-complex of $F$ faces carrying $\chi_j$ with every edge shared by two faces, sequential Haar orthogonality $\int dU\,\chi_j(A U)\chi_j(U^\dagger B) = \frac{1}{2j+1}\chi_j(AB)$ over $F-1$ dual-tree edges leaves $\chi_j(I) = 2j+1$, giving integral $(2j+1)^{2-F}$.
   - For the straight $1\times 1\times \Delta t$ tube in a single plane ($P_{12}$ or $P_{13}$), there are $F_{\mathrm{obs}} = 2$ observable end-caps (weight $\frac{1}{2}\chi_{1/2}$) and $F_{\mathrm{Boltz}} = 4\Delta t$ side plaquettes (weight $2 u_{1/2}(\beta)\chi_{1/2}$), so $F = 4\Delta t + 2$ ($V-E+F = 2$) and the single-plane contribution is
     $$\left(\frac{1}{2}\right)^2 \bigl(2 u_{1/2}(\beta)\bigr)^{4\Delta t} \, 2^{2-(4\Delta t+2)} = \frac{1}{4}\,u_{1/2}(\beta)^{4\Delta t}.$$
   - Adding both orthogonal planes ($P_{12}$ and $P_{13}$, with $(-1)^2 = +1$) gives the exact leading local correlator:
     $$C_{\mathrm{loc}}(\Delta t) = \kappa_2(A, B) = \frac{1}{2}\,u_{1/2}(\beta)^{4\Delta t}\,\bigl(1 + O(u_{1/2}(\beta)^4)\bigr) = \frac{1}{2}\,u_{1/2}(\beta)^{8m}\,\bigl(1 + O(u_{1/2}(\beta)^4)\bigr).$$
     Combinatorial $S^2$ homology ($V-E+F=2$, every link shared by $2$ faces) confirms at $\Delta t = 1$: in-plane spatial hop ($P_{12}(\vec 0,0) \to P_{12}(\hat e_2, 1)$), transverse hop ($P_{12}(\vec 0,0) \to P_{12}(\hat e_3, 1)$), and plane flip ($P_{12}(\vec 0,0) \to P_{13}(\vec 0,1)$) each cost $8 = 4 + 4$ Boltzmann plaquettes ($+4$ extra plaquettes, i.e., relative suppression $u_{1/2}(\beta)^4$ per spatial step), while the $\Delta t = 0$ cross term $P_{12}\leftrightarrow P_{13}$ closes a single cube ($F=6$, giving $-\frac{1}{2} u_{1/2}(\beta)^4$).

### 17.2 Numerator vs. Denominator Decay with One Halfway Tilted Layer ($t=0$)

Because $\sigma_{23}(L_1) = L_1$ and $\sigma_{23}(O_{E^{++}}) = -O_{E^{++}}$ (`Section 16`), $\mathrm{Cov}_0(A, S) = \mathrm{Cov}_0(B, S) = 0$ identically, leaving $\kappa_3(A, B, S) = \mathbb{E}_0[A B \tilde S]$ and $\kappa_4(A, B, S, S) = \mathbb{E}_0[A B \tilde S^2] - \mathbb{E}_0[AB]\,\mathbb{E}_0[\tilde S^2]$.

1. **Failed Route from Section 16 (Naive Kotecký–Preiss Tree Bound):**
   A generic polymer tree bound (`Section 16`) only guarantees $|\kappa_3(A,B,S)| \le K_3(\beta) e^{-m_{\mathrm{sc}}(\beta)\Delta t}$ with a bulk rate $m_{\mathrm{sc}}(\beta) < 4\ln(1/u_{1/2}(\beta))$, which cannot prove boundedness of $\kappa_3/\kappa_2$ as $\Delta t \to \infty$.
2. **Connected-Surface Rate Matching (`same` $u_{1/2}(\beta)^{8m}$ decay):**
   By $SU(2)$ $\mathbb{Z}_2$-center flux conservation across every constant-$t$ slice $t \in (-m, +m)$, every diagram contributing to $\kappa_3$ or $\kappa_4$ must carry a continuous connected fundamental ($j=1/2$) closed tube from $A$ at $t=-m$ to $B$ at $t=+m$ (local gauge-invariant $S_e$ at $t=0$ carries zero net electric flux).
   - **Direct intersection at $t = 0$:** The link $e_0 = (\vec 0, t=0; \mu=1)$ lies directly on **both** straight tubes $P_{12}(\vec 0)$ and $P_{13}(\vec 0)$ and belongs to $L_1$ ($x_2=x_3=0 \in 2\mathbb{Z}_L$). Along the temporal staple loop $M = St_{+0} St_{-0}^\dagger$ coinciding with the straight-tube side faces at $t \in [-1, 1]$, linear $\cos(\psi_M) = \frac{1}{2}\chi_{1/2}(M)$ vanishes on $| \chi_{1/2} |^2$ by $SU(2)$ $3j$-parity (`6.85e-58`, exact $0$), while quadratic $\cos^2(\psi_M)$ (`present in D_{e_0}^2 and log z_1`) has Haar overlap $\int dM \cos^2(\psi_M) |\chi_{1/2}(M)|^2 = \frac{1}{2}$ exact, injecting a nonzero shift directly on the **exact $8m$-plaquette tube** with **zero extra plaquettes** ($-1.115074\times 10^{-4} u_{1/2}^{8m}$ at $\beta = 0.8, c_0 = 20$).
   - **Full layer $L_1$ vs. single-link defect $S_{e_0}$ (with spatial diffusion):** As $\Delta t = 2m$ grows, the 1-tube transfer kernel $W(\vec p) = w_0 + 2w_1\sum_{i=1}^3 \cos p_i$ ($w_0 = u_{1/2}^4$, $w_1 = u_{1/2}^8$, dispersion $E(\vec p) - E(\vec 0) = c_{\mathrm{hop}}|\vec p|^2 + O(|\vec p|^4)$ with $c_{\mathrm{hop}} = \frac{w_1}{w_0 + 6w_1}$) spreads the tube at $t=0$ over a diffusion ball of radius $\sqrt{c_{\mathrm{hop}} m}$.
     - Because the full tilted layer $L_1$ repeats every $2$ sites in $(x_2,x_3)$ (`1/4` of space), all diffusing tubes sample $L_1$ uniformly across its 4 cosets: **both** numerator ($\kappa_3, \kappa_4$) and denominator ($\kappa_2$) share the same $e^{-E(\vec 0)\Delta t}$ (and, for $C_{\mathrm{loc}}$, the same $(4\pi c_{\mathrm{hop}}\Delta t)^{-3/2}$) decay, so at $\beta = 1.6, L=32, \Delta t = 1200$ we find $\kappa_3/\kappa_2 \to \overline{S_{L_1}} = 0.0125 = O(1)$ (while the centered coset-mismatch part $S_{L_1} - \overline{S_{L_1}}$ decays exponentially to $6.77\times 10^{-18}$ via zone-boundary coset modes) and at $\beta = 0.8$ on $T=\infty$, $\kappa_3/\kappa_2 \approx 0.0500$, $\kappa_4/\kappa_2 \approx 0.0025$ uniformly across $\Delta t \in [2, 18]$. Moreover, $S(L_1)$ is pinned to the single time slice $t=0$, so summing linked attachments $\tilde S_{e_1}, \tilde S_{e_2}$ over $L_1$ converges spatially without introducing a factor of $\Delta t$ (unlike tilting all $T$ layers).
     - By contrast, a **single-link** defect $S_{e_0}$ sits only at $\vec x = \vec 0$: in $V \to \infty$ then $\Delta t \to \infty$, it forces the diffusing tube through $\vec 0$ at $t=0$, giving numerator amplitude $G_m(\vec 0)^2 \sim (4\pi c_{\mathrm{hop}} m)^{-3}$ vs. denominator $G_{2m}(\vec 0) \sim (4\pi c_{\mathrm{hop}} (2m))^{-3/2}$, so $\kappa_3^{\mathrm{loc}}(A,B,S_{e_0})/\kappa_2^{\mathrm{loc}}(A,B) \sim 8\,(4\pi c_{\mathrm{hop}}\Delta t)^{-3/2} s_{\mathrm{amp}} \to 0$ (`1.121e-4` at $\beta = 1.6, L = 32, \Delta t = 1200$).

### 17.3 Periodic Wraparound Contamination at Finite $T$

On a periodic temporal torus $T = 2M$ ($\Delta t = 2m \le T$) with $L_1$ at $t=0$ only, the **backward** tube connecting $+m \to T/2 \to T-m \equiv -m$ has length $T - \Delta t$ and bypasses $t=0$:
- At $\beta = 0.8, L = 12, T = 24$:
  - At $\Delta t = T/2 = 12$, the backward tube exactly doubles $\kappa_2^{\mathrm{loc}}$ (`8.096e-35` vs. `4.048e-35`, ratio `2.000000`) while contributing only bridged terms suppressed by at least $O(w_0^m)$ (conservatively proxied by `w0**m * mean(S_L1)` in code; true $t=0$ bridges cost $\ge w_0^{2m}$ or $u_1^{4m}$) to $\kappa_3$, **halving** $\kappa_3/\kappa_2$ (`0.02499` vs. `0.04999`, exact factor `0.500000`).
  - For $\Delta t > T/2$ ($\Delta t = 14, 18$), the backward tube dominates $\kappa_2$ while forward-$L_1$ coupling remains suppressed by $e^{-E(\Delta t - (T-\Delta t))}$, collapsing $\kappa_3/\kappa_2$ to zero (`2.16e-13` at $\Delta t = 14$, `3.37e-28` at $\Delta t = 18$). Keeping wraparound negligible requires $\Delta t \le \frac{T}{2} - \frac{O(1)}{E(\vec 0)}$ (or open/large $T$).

### 17.4 Zero-Momentum Projection vs. Local Correlator & Order of Limits (`NO Uniform Bound`)

On spatial volume $V = L^3$, let $O_{\vec p}(\Delta t) = \frac{1}{\sqrt{V}}\sum_{\vec x \in \Lambda_3} e^{-i\vec p \cdot \vec x} O_{E^{++}}(\vec x, \Delta t)$ (`normalized` so $C_{\vec p = \vec 0}(0) = O_V(1)$) and let $\bar O_0(t) = \frac{1}{V}\sum_{\vec x} O_{E^{++}}(\vec x, t) = \frac{1}{\sqrt{V}} O_{\vec p = \vec 0}(t)$. Translation invariance yields the exact Brillouin-zone identity:
$$C_{\mathrm{loc}}(\Delta t) = \frac{1}{V}\sum_{\vec p \in \mathrm{BZ}_L} C_{\vec p}(\Delta t), \qquad \frac{C_{\vec p = \vec 0}(\Delta t)}{C_{\mathrm{loc}}(\Delta t)} = \left(\frac{1}{V} + \frac{1}{V}\sum_{\vec p \neq \vec 0} \frac{C_{\vec p}(\Delta t)}{C_{\vec p = \vec 0}(\Delta t)}\right)^{-1}, \qquad \frac{C_{\mathrm{loc}}(\Delta t)}{C_{\bar O_0}(\Delta t)} = 1 + \sum_{\vec p \neq \vec 0} \frac{C_{\vec p}(\Delta t)}{C_{\vec p = \vec 0}(\Delta t)}.$$

**Neither normalization admits a two-sided bound on the ratio uniform in both $(V, \Delta t)$:**
1. **Exact growing term & mechanism:** Nearby nonzero momenta $|\vec p| \lesssim (c_{\mathrm{hop}}\Delta t)^{-1/2}$ decay slower than $\Delta E \sim 1/\Delta t$ and form a coherent 3D diffusion cloud. Their contribution to $C_{\mathrm{loc}}(\Delta t)/C_{\vec p = \vec 0}(\Delta t)$ is $\frac{1}{V}\sum_{\vec p} e^{-(E(\vec p)-E(\vec 0))\Delta t} \approx (4\pi c_{\mathrm{hop}}\Delta t)^{-3/2}$ when $1 \ll c_{\mathrm{hop}}\Delta t \ll L^2$, and $\frac{1}{V}$ when $c_{\mathrm{hop}}\Delta t \gg L^2$.
   - In $O_{\vec p = \vec 0}$ normalization: $1 \le \frac{C_{\vec p = \vec 0}(\Delta t)}{C_{\mathrm{loc}}(\Delta t)} \asymp \min\bigl(V,\; (4\pi c_{\mathrm{hop}}\Delta t)^{3/2}\bigr)$ is unbounded above as $(V, \Delta t) \to \infty$ (the exact growing inverse-integral term scales as $(4\pi c_{\mathrm{hop}}\Delta t)^{3/2}$ in $V \to \infty$).
   - In $\bar O_0$ normalization: the exact sum over nearby nonzero momenta $\sum_{\vec p \neq \vec 0} \frac{C_{\vec p}(\Delta t)}{C_{\vec p = \vec 0}(\Delta t)} \sim V\,(4\pi c_{\mathrm{hop}}\Delta t)^{-3/2}$ grows linearly with $V$ at fixed $\Delta t$ (`4.23 -> 32.81 -> 262.46 -> 2099.66` across $L = 4 \to 8 \to 16 \to 32$ at $\beta = 1.6, \Delta t = 40$).
2. **Non-commuting Order of Limits ($\beta = 1.6, c_{\mathrm{hop}} = 0.015751$, $T = 4000$):**
   - **$\lim_{\Delta t \to \infty} \lim_{V \to \infty}$ (`infinite volume first`):** At $\Delta t = 300$, $L = 16$ (`441.63`) and $L = 32$ (`441.64`) have already converged to the infinite-volume curve; at $L = 32, \Delta t = 1200$, $C_{\vec p = \vec 0}/C_{\mathrm{loc}} = 3629.67$ vs. $(4\pi c_{\mathrm{hop}}\Delta t)^{3/2} = 3660.60$ (ratio `0.992`). Nearby momenta $|\vec p| \to 0$ leave a $\Delta t^{-3/2}$ diffusion prefactor on $C_{\mathrm{loc}}(\Delta t)$ (`power-law effective-mass drift` $+\frac{3}{2\Delta t}$), whereas $C_{\vec p = \vec 0}(\Delta t)$ isolates $\vec p = \vec 0$ cleanly.
   - **$\lim_{V \to \infty} \lim_{\Delta t \to \infty}$ (`large time at fixed L first`):** For fixed $L = 4$ ($V=64$), once $\Delta t \gg L^2 / (4\pi^2 c_{\mathrm{hop}})$ (`p_min = 2*pi/L`), only $\vec p = \vec 0$ survives, saturating $C_{\vec p = \vec 0}/C_{\mathrm{loc}} \to 64.00$ (`L=8`: `511.95` at $\Delta t = 1200$) and $C_{\mathrm{loc}}/C_{\bar O_0} \to 1.0000$. Because $c_{\mathrm{hop}}(\beta) \asymp u_{1/2}(\beta)^4$ is tiny at strong coupling, reaching the single-mode regime before hitting periodic wraparound $T/2$ requires $T \gg L^2 / c_{\mathrm{hop}}(\beta)$.

### 17.5 Which Estimates Break When $\beta$ Increases

1. **Polymer / character expansion convergence ($\beta < \beta_{\mathrm{KM}}$):** $u_{1/2}(\beta) = I_2(\beta)/I_1(\beta)$ rises monotonically from $0.19487$ ($\beta = 0.8$) to $0.43313$ ($\beta = 2.0$), $0.50720$ ($\beta = 2.5$), $0.56792$ ($\beta = 3.0$), and $0.65805$ ($\beta = 4.0$), breaking Kotecký–Preiss convergence well below the $SU(2)$ bulk crossover ($\beta \sim 2.0\text{–}2.5$).
2. **Minimal-tube dominance and surface entropy:** The spatial hopping/roughening weight $6 u_{1/2}(\beta)^4$ rises from $0.0087$ ($\beta = 0.8$) and $0.2793$ ($\beta = 2.2$) to cross $1$ at $\beta_* = 3.7522$ (`6 u_{1/2}^4 = 1.1251`, $1 - 6u_{1/2}^4 = -0.1251 < 0$ at $\beta = 4.0$), destroying 1-tube transfer positivity and minimal-surface separation (`+4 plaquettes` no longer suppresses branched surfaces).
3. **Fixed-$(L, T)$ physical box collapse:** Under 1-loop asymptotic scaling $a(\beta) \propto e^{-3\pi^2\beta/11}$, increasing $\beta$ from $2.2$ to $4.0$ shrinks lattice spacing by $a(4.0)/a(2.2) = 7.867\times 10^{-3}$ ($127.1\times$ per side), driving fixed-$(L, T)$ boxes into wraparound and finite-volume deconfinement while changing strong-coupling tight-binding dispersion $E(\vec p)$ into relativistic $a(\beta)\sqrt{m_{\mathrm{phys}}^2 + |\vec p_{\mathrm{phys}}|^2}$ — where controlling $\kappa_3/\kappa_2$ still requires the $1/(2a)$ vs. $O(a^4)$ UV cancellation noted in Section 16.

### 17.6 Independent Reproduction Check

`verifier-21` independently verified all Section 17 claims (`#173`, `verify_sec17.py` in scratch, zero Monte Carlo sweeps, zero stray repo files):
- Exact Haar character ratios ($1.56\times 10^{-61}$), $\int dU \chi_{1/2}^2 = 1$ ($<10^{-50}$), 3D Haar face-merge identity ($4.11\times 10^{-15}$), connected $S^2$ homology ($V-E+F=2$, edge multiplicity $2$) across straight, hopped, plane-flipped ($F=10$), and cross-cube ($F=6$) surfaces, and $S_{e_0}$ Haar couplings (`0` linear to $-1.07\times 10^{-67}$, exact `0.5` quadratic, `tube_shift` match to $4.09\times 10^{-18}$).
- Independent 4-coset momentum contraction matching real-space FFT $G_m^2$ to $6.94\times 10^{-16}$ ($\beta=0.8$) and $3.64\times 10^{-12}$ ($\beta=1.6$), reproducing all wraparound (`2.000000` on $\kappa_2$, `0.500000` on $\kappa_3/\kappa_2$ at $\Delta t = T/2 = 12$; collapse for $\Delta t > T/2$), order-of-limits (`3629.672569` vs. `3660.601169` at $L=32, \Delta t=1200$; $64.0000$ at $L=4, \Delta t=1200$), and $\beta$-breakdown (`beta_* = 3.752195953538085`, `a(4.0)/a(2.2) = 7.86700e-3`) metrics to machine precision.


---

## 18. Exact $SU(2)$ Corrections Beyond the Continuous Spin-$\frac{1}{2}$ Tube, Time-Separation Growth, Eigenvalue Resummation vs. Obstructions, and Full Wilson vs. Diffusion Model

*Script & raw outputs:* `proofs/audit_sec18_wilson_corrections.py` (`0.857s`, **zero Monte Carlo sweeps**), `proofs/results_sec18_wilson_corrections.json`, independently audited by `verifier-22` (`#176`). Corrects Section 17 by separating the exact fixed-$\Delta t$ leading coefficient from the Section 17 diffusion-model predictions and replacing Section 17.2's false center-flux claim.

### 18.1 Disproving the Center-Flux Claim & Smallest Allowed Connected Contributions

1. **Correction to Section 17.2 (Why center-flux conservation does *not* force a continuous spin-$1/2$ tube):**
   - $O_{E^{++}}(\vec x, t) = \frac{1}{2}\mathrm{tr}\,U_{12}(\vec x, t) - \frac{1}{2}\mathrm{tr}\,U_{13}(\vec x, t)$ is invariant under all global $\mathbb{Z}_2$ center transformations $U_0(\vec x, t) \mapsto \pm U_0(\vec x, t)$ on a constant-$t$ slice (`unlike Polyakov loops`). Its net $\mathbb{Z}_2$ electric flux crossing any hyperplane $t_0 \in (-m, +m)$ is $0 \pmod 2$.
   - The character parity rule $\sum_{f \ni e} 2j_f \equiv 0 \pmod 2$ at every link does **not** prevent integer-spin ($j=1$) plaquettes from entering the tube or even carrying the entire bulk propagation with **zero** half-integer links across interior slices.
2. **Exact $SU(2)$ survival of the smallest connected contributions outside the continuous spin-$\frac{1}{2}$ tube family (and full 4D order-by-order classification relative to $\frac{1}{2}u_{1/2}(\beta)^{4\Delta t}$):**
   - **$O(\beta^1) = 0$:** No single $j=1/2$ plaquette can satisfy $\mathbb{Z}_2$ link parity, and on an interior spatial plaquette $P_t$, $\int_{SU(2)} dP\,\chi_{1/2}(P)^3 = 0$.
   - **$O(\beta^2) = O(u_1(\beta))$ — smallest higher-spin correction (`exact`):** Replacing $j=0$ on any single spatial plaquette $P_{12}(\vec 0, t)$ or $P_{13}(\vec 0, t)$ ($t \in \{0, \dots, \Delta t\}$) with **$j=1$** (`weight 3 u_1(\beta)\chi_1`) survives exact Haar integration because $\int_{SU(2)} dP\,\chi_{1/2}(P)^2\chi_1(P) = +1$ (verified via 50-digit Weyl quadrature and the 120-element `2I` 5-design to $10^{-12}$, whereas $\int dP\,\chi_{1/2}^2\chi_{3/2} = 0$). On the isolated $1\times 1$ cylinder, $M_{0,0} = \int dP\,\chi_{1/2}^2 W_{\mathrm{sp}} = 1 + 3u_1(\beta)$ exactly to all orders in $\beta$, yielding the exact $O(\beta^2)$ relative correction:
     $$\Delta_{\beta^2}(\Delta t) = +3(\Delta t + 1)\,u_1(\beta) = \frac{3}{8}(\Delta t + 1)\beta^2 + O(\beta^4).$$
     *(Section 17.1 wrongly wrote $1 + O(u_{1/2}^4)$ for the subleading correction at fixed $\Delta t$.)*
   - **$O(\beta^3) = 0$:** Half-integer/integer parity forbids $O(\beta^3)$.
   - **$O(\beta^4)$ (`within` continuous $j=1/2$ family + double $j=1$ caps):**
     - $12\Delta t$ external side-face bumps (`removing 1 side face, adding 5 external faces of an adjacent 3-cube`, $+12\Delta t\,u_{1/2}(\beta)^4$, all 12 checked by `S^2` homology);
     - $\Delta t + 1$ plane-flips $P_{12} \leftrightarrow P_{13}$ across $[0,1]^3$ (`- (\Delta t + 1)\,u_{1/2}(\beta)^4`, `S^2` homology verified for both endpoint and $\Delta t = 2$ interior $t=1$ flips);
     - Double $j=1$ spatial caps $\binom{\Delta t + 1}{2}(3u_1)^2$.
   - **$O(\beta^6)$ branching & 1-step $j=1$ neck (`breaking` continuous $j=1/2$ flux):**
     - *External branched cube on a side face $P_{10}$:* changing $P_{10}$ to $j=1$ ($3u_1\chi_1$) and attaching $5$ $j=1/2$ faces of an external 3-cube contracts the 5-face box to $2 u_{1/2}^5 \chi_{1/2}(P_{10})$, fusing via $\int dP_{10}\,\chi_{1/2}^2\chi_1 = 1$ to exact relative weight $3u_1(\beta)u_{1/2}(\beta)^4$ per external cube ($12\Delta t$ locations $\implies 36\Delta t\, u_1 u_{1/2}^4$, `1.928443e-6` per cube at $\beta = 0.4$).
     - *1-step $j=1$ neck breaking ALL $j=1/2$ flux across slice $t_0 + \frac{1}{2}$:* converting all $4$ side faces of step $[t_0, t_0+1]$ to $j=1$ ($u_1^4$) and capping $P(t_0), P(t_0+1)$ with $j=1/2$ ($2u_{1/2}$ via $\int dP\,\chi_{1/2}^2\chi_1 = 1$) survives at exact relative weight $8.108600\times 10^{-7}$ per step (`~ 4 u_1^4 / u_{1/2}^2`) at $\beta = 0.4, \Delta t = 3$.
   - **Pure $j=1$ bulk-free counterexample (`O(\beta^{8\Delta t + 2})`):** Fusing observables $A, B$ with their own Boltzmann weights ($u_{1/2}\chi_1$) and connecting $t=0$ to $t=\Delta t$ purely via $4\Delta t$ $j=1$ side faces (zero $j=1/2$ links anywhere in the bulk) survives at exact amplitude $1.422948\times 10^{-28}$ vs. leading $2u_{1/2}^2 u_1^{4\Delta t} = 1.350083\times 10^{-28}$ at $\beta = 0.4, \Delta t = 3$.
   - **Finite-$T$ temporal wraparound:** On a periodic torus of temporal extent $T$, the backward $j=1/2$ tube adds $\frac{1}{2}u_{1/2}(\beta)^{4(T-\Delta t)}$ (`4.379726e-21` at $\beta = 0.4, T=8, \Delta t = 3$).

### 18.2 Time-Separation Growth, Eigenvalue Resummation, and First Obstructions

Expanding $\frac{C_{\mathrm{loc}}(\Delta t)}{\frac{1}{2}u_{1/2}(\beta)^{4\Delta t}}$ at fixed $\Delta t$ is **not uniform in $\Delta t$** because the spatial-cap ($3u_1$), bump ($12 u_{1/2}^4$), and flip ($-u_{1/2}^4$) coefficients grow linearly with $\Delta t$ (and higher powers grow like $\Delta t^k$):
- On the exact $1\times 1$ cylinder ($j \le 3$, converged to $< 10^{-15}$ vs. $j \le 6$) at $\beta = 0.8$:
  - `exact / lead` grows to `4.7457` at $\Delta t = 20$ and `9.9623` (`+896.2%`) at $\Delta t = 30$, where linear truncation $1 + 3(\Delta t+1)u_1$ (`3.3849`) and quadratic truncation (`6.1369`) both break down.
  - Resumming inside the exact sector transfer matrix $T_{\mathrm{col}}(\beta) = \mathrm{diag}(u_j^2)\,M\,\mathrm{diag}(u_j^2)$ absorbs all secular $(\Delta t)^k$ terms into its leading eigenvalue $\lambda_{\mathrm{col}}(\beta) = u_{1/2}(\beta)^4\bigl(1 + 3u_1(\beta) + O(u_1^4/u_{1/2}^2)\bigr)$: `exact / (c0 * lam0^Dt) = 1.000000000000` for $\Delta t \ge 2$.
  - In full 4D at **zero momentum** ($\vec p = \vec 0$) and $\beta < \beta_{\mathrm{OS/KP}}$, cluster expansion absorbs connected and disconnected decorations into the isolated $E^{++}$ eigenvalue $\lambda_{E^{++}}(\vec 0;\beta)/\lambda_{\mathrm{vac}}$ (corrected in Section 19 below against Eq. 2.15 of `arXiv:0710.0512` to $u^4(1 - 2u^2 + \frac{32}{3}u^4 + O(u^6))$, rather than $u^4(1 + 3u_1 + 11u^4)$).

**First Obstructions Against Uniform Absorption:**
1. **Obstruction A (Local correlator $C_{\mathrm{loc}}(\Delta t)$ vs. any single transfer eigenvalue in $V = \infty$):**
   Even where every $\vec p$-block has an isolated eigenvalue, spatial hopping ($O(u_{1/2}^8)$ return hops) widens $\lambda_{E^{++}}(\vec p)$ into a 3D momentum band. Integrating over $\vec p \in [-\pi,\pi]^3$ leaves an irreducible $\Delta t^{-3/2}$ power-law prefactor in $V \to \infty$ (cannot be absorbed into a single exponential $\lambda_*^{\Delta t}$): at $\beta = 1.6, L=64$ (matching $L=128$) and $\Delta t = 1200$, $C_{\mathrm{loc}}(\Delta t)/\bigl(c\,\lambda_{E^{++}}(\vec 0)^{\Delta t}\bigr) = 4.6989\times 10^{-4}$ vs. $(4\pi c_{\mathrm{hop,4D}}\Delta t)^{-3/2} = 4.6392\times 10^{-4}$ (`ratio 1.0129`).
2. **Obstruction B (Full Wilson theory vs. Section 17 diffusion model convergence):**
   - **Important clarification:** Section 17's $\beta_* = 3.7522$ (`where 6 u_{1/2}^4 = 1`) was **only a positivity breakdown of the Section 17 toy diffusion kernel** $W(\vec p) = u_{1/2}^4 + 2 u_{1/2}^8 \sum_i \cos p_i$, which omitted the $O(\beta^2)$ spin-1 caps, disconnected cross-plane terms (`-4u^2`, see Section 19), and the $O(\beta^4)$ side bumps/hops/flips. It is **NOT** a convergence threshold of Wilson lattice gauge theory.
   - *(Correction / retraction in Section 19: Section 18 previously also cited the omitted 1-step root $\beta = 2.2216$ of $3u_1 + 11u_{1/2}^4 = 1$ and $12u_{1/2}^4 = 1$ at $\beta = 2.7351$ alongside an unproved claim regarding the 4D $SU(2)$ Wilson crossover / Osterwalder–Seiler threshold; that unproved crossover threshold claim is removed pending proof of the true Wilson analyticity radius.)*

### 18.3 Independent Reproduction Check

`verifier-22` independently verified all Section 18 results (`#176`, `verify_sec18.py` in scratch, `1.137s`, zero Monte Carlo sweeps, zero stray repo files):
- Verified $\mathbb{Z}_2$ center-flip invariance of $O_{E^{++}}$, all 50-digit Weyl / `2I` slice integrals (`0` for $\chi_{1/2}^3$ and $\chi_{1/2}^2\chi_{3/2}$; `1` for $\chi_{1/2}^2\chi_1$ and $\chi_1^3$), connected $S^2$ homology for $\Delta t=2$ interior flip ($V=16,E=28,F=14$), endpoint flip, and all 12 side-face bumps at $\Delta t=1$ ($F=10$), exact `2I` link contraction for `3*u_1*u_{1/2}^4` branched cubes, and $\beta=0.4, \Delta t=3$ neck/pure-$j=1$/wraparound numbers.
- Confirmed $j_{\max}=3$ vs. $j_{\max}=6$ cylinder convergence ($< 10^{-15}$), $\beta=0.8$ `exact/lead = 4.7457` ($\Delta t=20$) and `9.9623` ($\Delta t=30$) vs. `exact/(c0*lam0^Dt) = 1.000000000000`, Obstruction A (`4.6989e-4` at $L=64, 128$ vs. `4.6392e-4`), Obstruction B threshold roots ($\beta = 2.2216$, $2.7351$, and toy $\beta_* = 3.7522$), and all JSON fields to $< 10^{-11}$.


---

## 19. Vacuum-Normalized Eigenvalue Ratio $u^4(1 - 2u^2 + O(u^4))$, Isolated Cylinder Schur-Complement + Higher-Spin Bounds, Disconnected Cross-Plane Pairs in Full 4D $E^{++}$, and the $O(u^4)$ Series

*Script & raw outputs:* `proofs/audit_sec19_eigenvalue_and_E_sector.py` (`25.986s`, **zero Monte Carlo sweeps**), `proofs/results_sec19_eigenvalue_and_E_sector.json`, independently audited by `verifier-23` (`#179`). Corrects Section 18's claimed full Wilson coefficient against Eq. 2.15 of Langelage–Münster–Philipsen (`arXiv:0710.0512`, *JHEP* 07 (2008) 036) and removes the unproved Wilson crossover threshold claim.

### 19.1 Correction to Eq. 2.15 of `arXiv:0710.0512` and Isolated-Cylinder Schur Complement with Bounded Higher Spins

1. **Exact Bessel inversion & isolated $\{\chi_0, \chi_{1/2}\}$ block:**
   With $u(\beta) = I_2(\beta)/I_1(\beta)$ and $u_1(\beta) = I_3(\beta)/I_1(\beta)$, exact SymPy inversion gives:
   $$3u_1(u) = 2u^2 + \frac{2}{3}u^4 + \frac{16}{45}u^6 + \frac{8}{45}u^8 + O(u^{10}).$$
   On the isolated $1\times 1$ single-plaquette cylinder $T_{\mathrm{col}} = D^{1/2} M D^{1/2}$ ($D = \mathrm{diag}(u_j^4)$, $M_{a,b} = \int_{SU(2)} dP\,\chi_a W_{\mathrm{sp}}\chi_b$), the $\{\chi_0, \chi_{1/2}\}$ subblock $T_{AA}$ has exact entries:
   $$T_{00} = 1, \qquad T_{01} = 2u^3, \qquad T_{11} = u^4\bigl(1 + 3u_1(u)\bigr) = u^4\left(1 + 2u^2 + \frac{2}{3}u^4 + O(u^6)\right).$$
   - Because $T_{01} = 2u^3 \neq 0$, the Schur complement for the excited state subtracts $\frac{T_{01}^2}{T_{00} - \lambda_1} = 4u^6(1 + O(u^4)) = u^4(4u^2 + 0\cdot u^4 + O(u^6))$, **reversing the sign of the $u^2$ coefficient** (`+2u^2 - 4u^2 = -2u^2`) while $\lambda_0 = 1 + 4u^6 + O(u^{10})$:
     $$\frac{\lambda_1^{(2\times 2)}}{\lambda_0^{(2\times 2)}} = u^4\left(1 - 2u^2 + \frac{2}{3}u^4 - \frac{344}{45}u^6 + O(u^8)\right), \qquad -\ln\!\left(\frac{\lambda_1^{(2\times 2)}}{\lambda_0^{(2\times 2)}}\right) = -4\ln u + 2u^2 + \frac{4}{3}u^4 + \frac{404}{45}u^6 + O(u^8).$$
2. **Rigorous operator-norm bound on all higher-spin channels $B = \{j \ge 1\}$:**
   In $L^2(SU(2), dP)$, Parseval gives $\|M(\beta)\|_2 = \sup_{P} W_{\mathrm{sp}}(P) = \frac{\beta e^\beta}{2I_1(\beta)}$, and monotonicity $u_j(\beta) \le u_1(\beta)$ ($j \ge 1$) implies
   $$\|T_{BB}\|_2 \le \frac{\beta e^\beta}{2I_1(\beta)}\,u_1(\beta)^4 = O(u^8), \qquad \|(T_{AB})_{0,\cdot}\|_2 = O(u^6), \qquad \|(T_{AB})_{1/2,\cdot}\|_2 = O(u^7).$$
   Whenever $\|T_{BB}\|_2 < \frac{1}{2}\lambda_1^{(2\times 2)}$ (verified explicitly across $\beta \in [0.05, 1.6]$, e.g., at $\beta = 0.4$: $\|T_{BB}\|_2 = 1.936\times 10^{-9} \le 2.776\times 10^{-9}$; at $\beta = 1.6$: $9.282\times 10^{-5} \le 2.626\times 10^{-4}$), the Schur-complement shift $|\lambda_1^{\mathrm{full}} - \lambda_1^{(2\times 2)}|$ is bounded by $\|T_{AB}\|_F^2 / (\lambda_1^{(2\times 2)} - \|T_{BB}\|_{\mathrm{bound}})$, with exact leading asymptote $\frac{64}{81} u^{10} \approx 0.790\,u^{10} = u^4\cdot O(u^6)$ (verified numerically up to $j_{\max}=6$: $|\lambda_1^{\mathrm{full}} - \lambda_1^{(2\times 2)}|/u^{10} = 0.790$ at $\beta = 0.05$ and $0.854$ at $\beta = 1.6$; $(\lambda_1/\lambda_0/u^4 - 1)/u^2 = -1.999896$ at $\beta = 0.05$). Hence no higher-spin channel $j \ge 1$ enters at $O(u^2)$ or $O(u^4)$.

### 19.2 Actual $\sigma_{23}$-Odd $E^{++}$ Sector in Full 4D (`No` Direct Vacuum Mixing) & $O(u^4)$ Coefficient

In full 4D Wilson theory, the $\sigma_{23}$-odd $E^{++}$ sector is strictly orthogonal to the $\sigma_{23}$-even vacuum ($\langle \Omega | T_{\mathrm{4D}} | E \rangle = 0$ identically), so the isolated-cylinder $T_{01} = 2u^3$ mechanism **cannot** survive as direct vacuum mixing. Instead, the **exact same $-4u^2$ reversal** arises from cross-plane disconnected tube pairs on the **two-plaquette pair** $(P_{12}(\vec x), P_{13}(\vec x))$:
1. **Edge-sharing factorization & 2-plaquette block $T_{\mathrm{1p}} \otimes T_{\mathrm{1p}}$:**
   $P_{12}(\vec 0, t)$ and $P_{13}(\vec 0, t)$ share a single link $e_1 = (\vec 0, t; \mu=1)$, across which exact $SU(2)$ Haar integration factorizes identically (verified on `2I` to max deviation $2.11\times 10^{-13}$). On the tensor product $T_{\mathrm{1p}} \otimes T_{\mathrm{1p}}$ (confirmed $\langle \Omega_{12},\Omega_{13} | T_{\mathrm{1p}}\otimes T_{\mathrm{1p}} | E\rangle = 0$), the single-plaquette cap-to-vacuum amplitude $T_{01} = 2u^3$ mediates the orthogonal cross-plane transition $|P_{12}\rangle|\Omega_{13}\rangle \leftrightarrow |\Omega_{12}\rangle|P_{13}\rangle$ at $+4u^6$ (`while same-plane collision forbids it on a single plaquette, leaving 1 + 3u_1`), so projection onto $|E\rangle = \frac{1}{\sqrt{2}}(|\psi_1\rangle|\psi_0\rangle - |\psi_0\rangle|\psi_1\rangle)$ reverses the sign:
   $$\frac{\lambda_E^{(2\mathrm{p})}}{\lambda_{\mathrm{vac}}^{(2\mathrm{p})}} = \frac{T_{11}T_{00} - T_{01}^2 + O(u^{10})}{\lambda_{\mathrm{vac}}^2} = u^4\left(1 - 2u^2 + \frac{2}{3}u^4 + O(u^6)\right),$$
   yielding connected correlators $C_E^{(2\mathrm{p})}(\Delta t)/(\frac{1}{2}u^{4\Delta t}) = 1 - 4u^2 + \frac{16}{3}u^4$ ($\Delta t=1$), $1 - 6u^2 + 14u^4$ ($\Delta t=2$), and $1 - 8u^2 + \frac{80}{3}u^4$ ($\Delta t=3$). Diagrammatically, at $\vec x \neq \vec 0$ all four disconnected cap pairs cancel $1 + 1 - 1 - 1 = 0$, whereas at $\vec x = \vec 0$ same-plane breaks collide (`0` disconnected cap-pair) while the two cross-plane breaks survive with relative weight $-4u^2$ per slice.
2. **Full 4D connected $O(u^4)$ $S^2$ diagrams & next coefficient:**
   Exhaustive 4D $S^2$ surface enumeration (`all` with $\chi=2$ and edge degree $2$) starting from $P_{12}(\vec 0, 0)$ at $\vec p = \vec 0$ gives:
   - $\Delta t = 0$ ($1$-cube): `P12: 2, P13: 4, P23: 4` $\implies E^{++} = -2$, $A_1^{++} = 10$;
   - $\Delta t = 1$ ($2$-cube, $44$ surfaces): `P12: 20, P13: 12, P23: 12` $\implies E^{++} = +8$, $A_1^{++} = 44$;
   - $\Delta t = 2$ ($3$-cube, $78$ surfaces): `P12: 38, P13: 20, P23: 20` $\implies E^{++} = +18$, $A_1^{++} = 78$.
   Notice every step adds exact slice-slab increments $(12\text{ bumps} + 6\text{ hops} - 8\text{ flips}) = +10\,u^4$ in $E^{++}$ and $+34\,u^4$ in $A_1^{++}$ (`consistent with S_1 = (2,4,4), T_1 = (16,4,4)`). Combining with the 2-plaquette block ($+2u^2 + \frac{4}{3}u^4$ in $-\ln\lambda$):
   $$\frac{\lambda_{E^{++}}(\vec 0; u)}{\lambda_{\mathrm{vac}}(u)} = u^4\left(1 - 2u^2 + \frac{32}{3}u^4 + O(u^6)\right), \qquad m_{E^{++}}(u) = -4\ln u + 2u^2 - \frac{26}{3}u^4 + O(u^6),$$
   and in the $A_1^{++}$ scalar channel ($P_{12} + P_{13} + P_{23}$):
   $$\frac{\lambda_{A_1^{++}}(\vec 0; u)}{\lambda_{\mathrm{vac}}(u)} = u^4\left(1 - 2u^2 + \frac{104}{3}u^4 + O(u^6)\right), \qquad m_{A_1^{++}}(u) = -4\ln u + 2u^2 - \frac{98}{3}u^4 + O(u^6),$$
   recovering Eq. 2.15 ($m_E = -4\ln u + 2u^2 + O(u^4)$) and positive $E^{++}\text{–}A_1^{++}$ splitting $m_{E^{++}} - m_{A_1^{++}} = +24 u^4 + O(u^6) > 0$.

### 19.3 Retraction of Unproved Wilson Crossover Threshold Claim
Removed the unproved Section 18.2 claim tying $\beta = 2.2216$ to the 4D $SU(2)$ Wilson crossover / Osterwalder–Seiler convergence threshold; only rigorous isolated-cylinder Schur bounds ($\|T_{BB}\|_2 < \frac{1}{2}\lambda_1^{(2\times 2)}$ for $\beta \le 1.6$), the distinction against Section 17's toy diffusion kernel threshold $\beta_* = 3.7522$, and the verified strong-coupling series through $O(u^4)$ are asserted.

### 19.4 Independent Reproduction Check

`verifier-23` independently verified all Section 19 derivations (`#179`, scratch `verify_sec19.py`, `2.692s`, zero Monte Carlo sweeps, zero stray repo files) using exact Clebsch–Gordan Bessel sums $M_{a,b} = \sum_{k=|a-b|}^{a+b}(2k+1)u_k(\beta)$:
- Confirmed all SymPy cylinder expansions ($2\times 2$ and $3\times 3$ through $u^6$), exact $\frac{64}{81}u^{10}$ leading $j\ge 1$ Schur shift, and rigorous $\|T_{BB}\|_2$ / Schur-shift bounds across $\beta \in [0.05, 1.6]$ (`< 1e-12`).
- Confirmed `2I` edge-sharing factorization (`max dev 8.46e-13`), $\langle\Omega|T_{\mathrm{2p}}|E\rangle = 0$, $2$-plaquette correlators ($\Delta t=1,2,3$), and exact $4\mathrm{D}$ connected $S^2$ counts on $[-2,2]^3$ ($E^{++} = [-2, 8, 18]$, $A_1^{++} = [10, 44, 78]$), yielding $m_E = -4\ln u + 2u^2 - \frac{26}{3}u^4 + O(u^6)$ and $m_{A_1} = -4\ln u + 2u^2 - \frac{98}{3}u^4 + O(u^6)$ (*noting that `M_A[1,1]` in line 273 of `audit_sec19` used `2u` instead of `4u` from CG `chi_{1/2}^3 = 2 chi_{1/2} + chi_{3/2}`, which only enters overlap $c_{\mathrm{ov}}$ at $O(u^5)$ and leaves all $O(u^4)$ correlators and eigenvalues unchanged*).
