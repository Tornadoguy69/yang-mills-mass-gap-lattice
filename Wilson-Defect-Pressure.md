# A local defect pressure bound controls low-energy insertions
2026-12-06 UTC. Original SU(2) Wilson law on a finite spatial torus. No continuum or mass-gap claim.

## Pressure criterion

Let T be the unnormalized one-step physical Wilson transfer, with top eigenpair (rho, psi). Conjugate T/rho by psi to get stationary reversible P=exp(-aH). Consider a bounded nonnegative time-reflection-even insertion B on a two-step block; write b=||B||infty. For s>0, T_s^(2) is the two-step Wilson kernel with the **local block factor** exp(asB) inserted into its path integral, without changing any vacuum factors. Set
    C_s = (log rho(T_s^(2)) - 2 log rho(T))/a.
This uses a possibly non-positive-semidefinite tilted transfer. The kernel is pointwise positive and symmetric; its Perron eigenvalue is the largest eigenvalue and the relevant Rayleigh upper bound. At finite spatial volume the kernels here are compact. Equivalently C_s is the log ratio of partition functions per repeated two-step block, divided by a, in the infinite-time limit (take even block counts to avoid any signed-trace ambiguity).

Define D=(exp(asB)-1)/(as) >= B and d=||D||infty <= b exp(asb). For unit f of spectral energy <= Lambda, put A_D=E[D |f(X0)|^2] and Q_D=E[D conj(f(X-)) f(X+)]. Stationary law throughout. By the earlier midpoint comparison,
    |A_D - Q_D| <= 2 sqrt(delta A_D) + delta,
    delta = 2d(1-exp(-a Lambda)).
Since psi-conjugation of T_s^(2)/rho^2 is P^2+as Q_D as an operator, with Q_D denoting its quadratic form as well,
    Q_D <= (exp(a C_s)-exp(-2a Lambda))/(as) = q.
The inequality A_D <= q + 2sqrt(delta A_D)+delta gives
    E[B|f(X0)|^2] <= A_D <= (sqrt(delta)+sqrt(q+2delta))^2.
C_s >= 0 by testing the nonnegative ground state. Thus a uniform upper bound on C_s for one fixed s>0, plus uniform ab, is sufficient for the midpoint compression (and the original two-slab insertion). For b=O(beta^2) and a beta^2 -> 0, the upper bound tends to (C_s+2 Lambda)/s if C_s has a limit, or gives the corresponding limsup inequality. No endpoint sign assumption on f and no ground-state wavefunction estimates are required. This is a sufficient condition, not an asserted equivalence: C_s also probes higher-energy states. For B=beta R it remains to bound C_s.

## Linear plaquette terms: the pressure bound closes

For a positive linear sum B_lin = sum_j c_j beta E_pj in a fixed spatial star and the two adjacent time slabs, choose the coefficients invariant under time reflection and nonnegative, independent of cutoff/volume. Unlike the quadratic terms, this pressure can be controlled by the workspace's existing chessboard method. Here are details to make the distinction explicit.

Use spatial side L=4*2^k with L>=1+log beta, and periodic time of length m, with m a multiple of four tending to infinity. Choose the spatial block of side four so all source plaquettes are strictly interior in each spatial direction. The star of a single spatial link fits. Repeat the block source every two time steps, leaving the spatial location fixed. Disseminate the entire time-line insertion by successive Cauchy–Schwarz under the three spatial site reflections (not time reflections), using N_s=(L/4)^3 blocks. Reflections of time-oriented plaquettes preserve E. Every source is copied into disjoint spatial interiors; each original plaquette is counted with a bounded total coefficient c, accounting for any adjacent-block repetition. With S=sum_p E_p on the full periodic torus, positivity and E_p>=0 give
    log (Z_line / Z) <= (log Z(beta(1-cas))-log Z(beta))/N_s.
For 0<=cas<=1/2, convexity of log Z as a function of beta bounds the numerator by 2cas [log Z(beta/2)-log Z(beta)].

For completeness the open-box bounds of Fixed-Link-Staple-Errors extend to the rectangular box L^3 x m. With V=L^3 m, M_t=3V+1 and M_o=3V-3L^2 m-L^3+1 are the non-tree link counts. Drop the wrap plaquettes and use the same triangular Haar integration for the upper bound z(beta/2)^M_o; use the deficit triangle inequality for the torus lower bound z(24 beta)^M_t. The two single-link estimates consequently give
    log Z(beta/2)-log Z(beta) <= C V [1+(3/L+1/m) log beta].
The same constants work for rectangular side lengths; the only new term is the factor 1/m from the temporal seam. Dividing the chessboard bound by m/2 repeated blocks, then by a, gives C_s<=C' s uniformly in eligible L,beta as m->infinity. It follows that the linear conditional temporal moments and linear spatial deficits in the midpoint majorant are uniformly bounded on each fixed low-energy cutoff whenever a beta is bounded. This is a bound on a state-weighted insertion, not just a vacuum Lp estimate.

## What remains open

The majorant for beta R additionally contains (beta E_p)^2. Bounding it by 2 beta (beta E_p) loses one power of beta. The argument above does **not** prove a uniform tilted pressure for quadratic plaquette deficits or for beta R itself, and does not establish a physical scaling law for a(beta). The next concrete target is a local line-tilt estimate retaining the quadratic tail without globally replacing it by that worst-case linear bound. A finite reversible-matrix test checks only the pressure criterion, not the Wilson chessboard bound.

Transfer framework: M. Lüscher, Commun. Math. Phys. 54 (1977), https://doi.org/10.1007/BF01614090. Chessboard inequality: M. Biskup, Theorem 5.8, https://www.math.ucla.edu/~biskup/PDFs/papers/Biskup-Prague-notes.pdf#page=44.
