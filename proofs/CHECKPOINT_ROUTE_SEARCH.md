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
