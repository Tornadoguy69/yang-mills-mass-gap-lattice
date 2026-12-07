# Novelty Audit and Purely Analytic Frozen-Block Obstruction

**Branch:** `scratch/positive-time-defect-suppression` (built from `db17cce`)  
**Related files:** [`analytic_frozen_block_proof.py`](file:///D:/yang-mills-mass-gap-lattice/proofs/analytic_frozen_block_proof.py), [`route_adversarial_ext.py`](file:///D:/yang-mills-mass-gap-lattice/proofs/route_adversarial_ext.py), [`CHECKPOINT_ROUTE_SEARCH.md`](file:///D:/yang-mills-mass-gap-lattice/proofs/CHECKPOINT_ROUTE_SEARCH.md), [`Fixed-Link-Staple-Errors.md`](file:///D:/yang-mills-mass-gap-lattice/Fixed-Link-Staple-Errors.md)

---

## 1. Scrupulously Honest Novelty Audit

### 1.1 Prior Art Credited to Bhattacharjee–Bhattacharya–Lockwood–Romanov (`2610.00341v5`)
In `hexagon:2610.00341v5` (Fig. 19(b) on p. 117, and §12.5 on pp. 115–126, especially pp. 119 and 124–126), Bhattacharjee, Bhattacharya, Lockwood, and Romanov already identified the **frustrated-exterior mechanism** separating joint bulk bounds from boundary-supremum conditional expectations:
- **Exact mechanism (`2610.00341v5`, Fig. 19(b), p. 117 & §12.5, p. 119):** Fixing a link $e$ and one plaquette $p_0 \ni e$, set all links on the six staples of $e$ to $+I$ except the middle links of the five staples other than $p_0$, which are set to $-I$. Then the staple sum is $I + 5(-I) = -4I$ (our normalization $\beta$ matches their $\beta_W$ in $e^{\frac{\beta_W}{2}\sum_p \operatorname{Re}\operatorname{Tr} Q_p} = e^{-\beta\sum_p E_p}$). The conditional single-link density of $U_e$ is proportional to $e^{-2\beta_W \operatorname{Tr} U_e} = e^{-4\beta_W (U_e)_0}$, driving $U_e \to -I$ and making $p_0$ bad ($\delta(U_{p_0}, I) > \rho$) with conditional probability tending to $1$ as $\beta_W \to \infty$ for every $\rho < 2\sqrt{2}$.
- **Joint vs. conditional separation (`2610.00341v5`, §12.4–12.5, pp. 114–115, 119, 124–126):** Even though joint chessboard estimates make connected clusters of bad cubes rare in unconditional probability (Theorem 12.57, Corollary 12.58, p. 116) and even though the bulk fraction of bad cubes inside a large box tends to $0$ conditionally uniformly over all exteriors (Proposition 12.68 & Corollary 12.69, p. 124), boundary-supremum conditional estimates in `(D)` cannot ignore frustrated exteriors; moreover, exteriors with no calm completion are the typical case at fixed physical scale along $\beta_W \sim b\log(1/a)$ (Proposition 12.71, pp. 125–126).

### 1.2 Explicit Disclaimers of Novelty
We explicitly **disclaim novelty** for:
1. **The frustrated-exterior single-link mechanism (`staple sum = -4I`, $U_e \to -I$, $p_0$ bad w.p. $\to 1$):** This belongs to `2610.00341v5` (Fig. 19(b) & §12.5, pp. 117, 119, 124–126).
2. **The Stollmann–Voigt / Beurling–Deny resolvent argument** in [`k_resolvent_bound.py`](file:///D:/yang-mills-mass-gap-lattice/proofs/k_resolvent_bound.py) and [`CHECKPOINT_ROUTE_SEARCH.md`](file:///D:/yang-mills-mass-gap-lattice/proofs/CHECKPOINT_ROUTE_SEARCH.md) §5: bounding $V_\beta \le K G_\lambda^{-1}$ via weighted Schur / $C^*$-identity with $K := \operatorname{ess\,sup}_x (G_\lambda V_\beta)(x)$ and removing $|\phi|$ inside $G_\lambda^{-1}$ via Beurling–Deny to obtain $|\langle \phi, \beta M_R^{(2)} \phi\rangle_\mu| \le K \langle \phi, (\lambda I + H_L)\phi\rangle_\mu$ is a standard application of Stollmann–Voigt operator absorption and Dirichlet-form theory, and remains conditional on an unproved uniform-$K$ bound for $j \ge J$.
3. **Fixed-link chessboard / Bessel remainder bounds** in [`Fixed-Link-Staple-Errors.md`](file:///D:/yang-mills-mass-gap-lattice/Fixed-Link-Staple-Errors.md): as noted there, those are project-specific consequences of established multireflection methods (Osterwalder–Seiler, Biskup, Faria da Veiga–O'Carroll).

### 1.3 What Our Frozen-Block Operator Obstruction Adds Beyond `2610.00341v5`
While `2610.00341v5` uses the frustrated exterior as a **single-link conditional Gibbs-law** counterexample (with all six staples of $e$ held fixed to $+I$ and five $-I$'s) to show $p_0$ is bad w.p. $\to 1$ and rule out naive local conditional bounds for `(D)`, our frozen-block construction upgrades this into a **two-slab transfer-operator quadratic-form obstruction** for the six-staple log-weight remainder $\beta M_{R,B|\partial B}^{(2)}$ versus the squared physical Hamiltonian $(\ell H_{B|\partial B})^2$:

1. **Dynamical temporal staples across $t \in \{-1, 0, +1\}$:** On the minimal 4D block $B_{\min} = \{e = (x_0, 1), V(x_0), V(x_0+e_1)\}$ with frozen spatial boundary $\partial B_{\min}$ carrying a $\pi$-flux ($U_1(x_0 + e_2) = -I$, all other boundary spatial links $+I$, and exterior temporal links $+I$), only the four spatial staples are fixed ($a_1=a_2=a_3=+I$, $a_4=-I$, so $A_{\mathrm{sp}} = 2I$). The spatial link $e$ across slices $t \in \{-1, 0, +1\}$ and the endpoint temporal links $V(x_0), V(x_0+e_1)$ remain **fully dynamical**, so the two temporal staples $a_5, a_6 \in SU(2)$ fluctuate freely.
2. **Deterministic 6-staple misalignment across $[-1, +1]$:** For **every** choice of the dynamical temporal staples $a_5, a_6 \in SU(2)$, the triangle inequality enforces $a_e = |2I + a_5 + a_6| \le 4$ and therefore $D_e = (36 - a_e^2)/2 \ge 10$ pointwise everywhere on the two-slab space of $B_{\min}$.
3. **Two-slab quadratic-form obstruction ($\Theta(\beta^2)$ vs. $0$):** Unlike `2610.00341v5` (which tests a single plaquette's badness under a single-link law), the deterministic misalignment $D_e \ge 10$ forces a pointwise lower bound on the non-linearized 6-staple log-weight remainder $R_e \ge \frac{1}{3}\beta - O(\log \beta)$. Testing on the exact conditioned local transfer-matrix ground state $\Omega_{B|\partial B}$ gives
   $$(\ell H_{B|\partial B})^2 \Omega_{B|\partial B} = 0, \qquad \beta \langle \Omega_{B|\partial B}, M_{R, B|\partial B}^{(2)} \Omega_{B|\partial B}\rangle = \Theta(\beta^2) \to +\infty,$$
   rigorously refuting any frozen-boundary local block quadratic bound $\beta M_{R, B|\partial B}^{(2)} \le C_1 I_B + C_2 (\ell H_{B|\partial B})^2$ (identifying the exact blowup of $C(\partial B)$ in our Unconditional Local Block Lemma). As verified in [`route_adversarial_ext.py`](file:///D:/yang-mills-mass-gap-lattice/proofs/route_adversarial_ext.py) and [`CHECKPOINT_ROUTE_SEARCH.md`](file:///D:/yang-mills-mass-gap-lattice/proofs/CHECKPOINT_ROUTE_SEARCH.md), lifting $\partial B_{\min}$ to a periodic torus $T_L^4$ still leaves the global inequalities `(G)` $\beta M_R^{(2)} \le C_1 I + C_2 (\ell H_L)^2$ and `(S)` $\langle \Psi, \beta R_e \Psi\rangle \le C(\Lambda, \ell)$ on $\operatorname{Ran}\mathbf{1}_{[0,\Lambda]}(H_L)$ unbroken.

---

## 2. Purely Analytic Proof of the $B_{\min}$ Frozen-Block Lower Bound (Zero Quadrature, Zero Peter–Weyl Numerics)

Let $SU(2)$ be identified with the unit sphere $S^3 \subset \mathbb{R}^4$ (unit quaternions), with inner product $g \cdot h = \frac{1}{2}\operatorname{Re}\operatorname{Tr}(g h^\dagger) = \langle g, h\rangle_{\mathbb{R}^4}$ and Euclidean norm $|g| = 1$.

### Step 1: Deterministic $D_e \ge 10$ for All $a_5, a_6 \in SU(2)$
On $B_{\min} = \{e = (x_0, 1), V(x_0), V(x_0+e_1)\}$ with $U_1(x_0+e_2) = -I$ and all other exterior spatial links on $\partial B_{\min}$ set to $+I$, the four spatial staples of $e$ are fixed to
$$a_1 = a_2 = a_3 = +I, \qquad a_4 = -I \implies A_{\mathrm{sp}} := a_1 + a_2 + a_3 + a_4 = 2I.$$
For **all** dynamical temporal staples $a_5, a_6 \in SU(2)$ across $t \in \{-1, 0, +1\}$, the 6-staple sum $A_e := \sum_{i=1}^6 a_i = 2I + a_5 + a_6$ satisfies, by the triangle inequality in $\mathbb{R}^4$,
$$0 \le a_e := |A_e| = |2I + a_5 + a_6| \le |2I| + |a_5| + |a_6| = 2 + 1 + 1 = 4.$$
Since $|a_i|^2 = 1$ for $i = 1, \dots, 6$,
$$a_e^2 = \left|\sum_{i=1}^6 a_i\right|^2 = 6 + 2 \sum_{1 \le i < j \le 6} a_i \cdot a_j = 36 - 2 \sum_{1 \le i < j \le 6} (1 - a_i \cdot a_j) = 36 - 2 D_e.$$
Hence $D_e = (36 - a_e^2)/2$, and $a_e \in [0, 4]$ yields deterministically pointwise everywhere on $B_{\min}$:
$$D_e = \frac{36 - a_e^2}{2} \ge \frac{36 - 4^2}{2} = 10.$$

### Step 2: Exact Algebraic Identity and Analytical Bessel Bounds
Recall $Z_1(t) := \int_{SU(2)} e^{t g_0}\, dg = \frac{2 I_1(t)}{t}$ (with $Z_1(0) = 1$), $f(t) := \log Z_1(t)$, and $z(t) := \int_{SU(2)} e^{-t(1 - g_0)}\, dg = e^{-t} Z_1(t)$. The 6-staple log-weight remainder is
$$R_e := \left| f(\beta a_e) - f(6\beta) + \frac{\beta D_e}{6} \right| = \left| f(6\beta) - f(\beta a_e) - \frac{\beta D_e}{6} \right|.$$
We have three exact inputs:
1. **Exact quadratic identity:** Using $D_e = (36 - a_e^2)/2$, for all $a_e \in [0, 4]$,
   $$6 - a_e - \frac{D_e}{6} = 6 - a_e - \frac{36 - a_e^2}{12} = \frac{36 - 12 a_e + a_e^2}{12} = \frac{(6 - a_e)^2}{12} \ge \frac{(6 - 4)^2}{12} = \frac{1}{3}.$$
2. **Upper bound $f(t) \le t$ for all $t \ge 0$:** Since $g_0 \le 1$ on $S^3$, $z(t) = \int_{SU(2)} e^{-t(1 - g_0)}\, dg \le 1$, so $f(t) - t = \log z(t) \le 0$, i.e., $f(\beta a_e) \le \beta a_e$.
3. **Lower bound on $f(6\beta)$ (from [`Fixed-Link-Staple-Errors.md`](file:///D:/yang-mills-mass-gap-lattice/Fixed-Link-Staple-Errors.md) §1):** With $u = 1 - \cos\theta \in [0, 2]$ in the Haar integral $z(s) = \frac{2}{\pi} \int_0^\pi \sin^2\theta\, e^{-s(1-\cos\theta)}\, d\theta = \frac{2}{\pi}\int_0^2 \sqrt{u(2-u)}\, e^{-su}\, du$, restricting to $[0, 1/s] \subset [0, 1]$ for any $s \ge 1$ (where $2 - u \ge 1$ and $e^{-su} \ge e^{-1}$) gives
   $$z(s) \ge \frac{2}{\pi e} \int_0^{1/s} \sqrt{u}\, du = \frac{4}{3\pi e} s^{-3/2}.$$
   Evaluating at $s = 6\beta \ge 1$ (i.e., all $\beta \ge 1/6$) and taking logarithms gives
   $$f(6\beta) = 6\beta + \log z(6\beta) \ge 6\beta - \frac{3}{2}\log(6\beta) - \log\!\left(\frac{3\pi e}{4}\right).$$

### Step 3: Pointwise Lower Bound on $R_e$ and Conditioned Ground-State Obstruction
Combining Steps 1 and 2 via $|x| \ge x$ for all $\beta \ge 1/6$ and all configurations on $B_{\min}$:
$$\begin{aligned}
R_e &\ge f(6\beta) - f(\beta a_e) - \frac{\beta D_e}{6} \\
&\ge \left[6\beta - \frac{3}{2}\log(6\beta) - \log\!\left(\frac{3\pi e}{4}\right)\right] - \beta a_e - \beta \frac{36 - a_e^2}{12} \\
&= \beta \frac{(6 - a_e)^2}{12} - \frac{3}{2}\log(6\beta) - \log\!\left(\frac{3\pi e}{4}\right) \\
&\ge \frac{1}{3}\beta - \frac{3}{2}\log(6\beta) - \log\!\left(\frac{3\pi e}{4}\right).
\end{aligned}$$
On $L^2(SU(2), du)$ for the single spatial link $e \in B_{\min}$, the conditioned 1-slab transfer kernel $K_{B|\partial B}(u, v) = e^{-\frac{\beta}{2} S_s(u)} W_{B|\partial B}(u, v) e^{-\frac{\beta}{2} S_s(v)}$ (with $S_s(u) = 4 - 2u_0$ and $W_{B|\partial B}(u, v) = \int_{SU(2)^2} e^{-\beta S_t(u, V_1, V_2, v)}\, dV_1 dV_2 > 0$) is symmetric, continuous, and strictly positive on compact $SU(2)^2$, and strictly positive as an operator. By Jentzsch's theorem, its top eigenvalue $\lambda_0 > 0$ is simple with strictly positive eigenfunction $\Omega_0(u) > 0$, defining $\mu_{B|\partial B}(du) = \Omega_0(u)^2 du$, Markov operator $T_{B|\partial B} = e^{-a(\beta) H_{B|\partial B}}$, and ground state $\Omega_{B|\partial B} \equiv 1 \in L^2(\mu_{B|\partial B})$. Therefore:
1. $T_{B|\partial B} \Omega_{B|\partial B} = \Omega_{B|\partial B}$, so $H_{B|\partial B} \Omega_{B|\partial B} = 0$ and $(\ell H_{B|\partial B})^2 \Omega_{B|\partial B} = 0$ identically.
2. Since $\langle \Omega_{B|\partial B}, M_{R, B|\partial B}^{(2)} \Omega_{B|\partial B} \rangle_{\mu_{B|\partial B}} = \mathbb{E}_{B|\partial B}[R_e]$ is the expectation of $R_e$ under the conditioned two-slab probability measure $\mathbb{E}_{B|\partial B}$, integrating the pointwise lower bound immediately yields, for all $\beta \ge 1/6$:
   $$\beta \langle \Omega_{B|\partial B}, M_{R, B|\partial B}^{(2)} \Omega_{B|\partial B}\rangle_{\mu_{B|\partial B}} \ge \frac{1}{3}\beta^2 - \frac{3}{2}\beta\log(6\beta) - \beta\log\!\left(\frac{3\pi e}{4}\right) = \frac{1}{3}\beta^2 - O(\beta \log \beta),$$
   which is strictly positive for $\beta \ge 29$ and diverges as $\Theta(\beta^2) \to +\infty$ while $(\ell H_{B|\partial B})^2 \Omega_{B|\partial B} = 0$.

All algebraic identities and analytical Bessel inequalities above are verified symbolically (`sympy`) and at 50-digit precision (`mpmath`, without quadrature or Peter–Weyl numerics) in [`analytic_frozen_block_proof.py`](file:///D:/yang-mills-mass-gap-lattice/proofs/analytic_frozen_block_proof.py).
