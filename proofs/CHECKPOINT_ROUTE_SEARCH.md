# Checkpoint: Route 1, Adversarial Exterior $\partial B$, and Route 2 Search

- **Branch:** `scratch/positive-time-defect-suppression` (built from `083fe58`)
- **Status:** **NO BREAKTHROUGH YET** — rigorous local counterexample rules out frozen-boundary local conditioning on $B|\partial B$; global `(G)` and spectral-cutoff `(S)` remain unbroken by local lifts yet unproved uniformly in $(\beta, L)$.
- **Verified Scripts (all exit 0, `< 25s`, zero circular assumptions, $\ell > 0$ and $a(\beta)$ kept strictly distinct):**
  - [route_local_quadratic.py](file:///D:/yang-mills-mass-gap-lattice/proofs/route_local_quadratic.py) (`0.91s`)
  - [route_adversarial_ext.py](file:///D:/yang-mills-mass-gap-lattice/proofs/route_adversarial_ext.py) (`9.91s`)
  - [audit_route_checkpoint.py](file:///D:/yang-mills-mass-gap-lattice/proofs/audit_route_checkpoint.py) (`23.79s`)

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

## 4. Exact Verified State & Single Next Step

- **Verified state on `scratch/positive-time-defect-suppression`:**
  - Frozen-boundary local conditioning on $B|\partial B$ is **ruled out** (`route_adversarial_ext.py`, `audit_route_checkpoint.py`).
  - Both global `(G)` $\beta M_R^{(2)} \le C_1 I + C_2 (\ell H_L)^2$ and spectral-cutoff `(S)` $\langle \Psi, \beta R_e \Psi \rangle \le C(\Lambda, \ell)$ remain **open** (unbroken by local lifts, unproved by Route 1/2A/2B).
- **Single next step for the next run:**
  Either **(A)** prove (or refute via a non-perturbative UV-IR state) a **dynamical-boundary local energy / uncertainty inequality** in 4D $SU(2)$ showing that states in $\operatorname{Ran} \mathbf{1}_{[0, \Lambda]}(H_L)$ cannot concentrate $\Omega(\beta^{-2})$ probability on $O(1)$-curvature defects $\{D_e \ge c_0\}$ at a single link without $L^3$ volume factors, **or (B)** pivot the main proof out of unbounded $\operatorname{Ran} \mathbf{1}_{[0, \Lambda]}(H_L)$ into Class I uniformly bounded physical-scale smeared observables.
