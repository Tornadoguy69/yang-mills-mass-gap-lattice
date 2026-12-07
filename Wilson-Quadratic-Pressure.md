# Uniform quadratic defect pressure for the original Wilson transfer
2026-12-07 UTC. Proof checkpoint. This closes the **single local insertion** estimate under the indicated cutoff condition, not a repeated blocking argument or a mass-gap proof.

**Claim.** Let $E_p=1-\operatorname{ReTr}(U_p)/2$, $u_p=\beta E_p$, with $\beta\ge1$, on the original periodic SU(2) Wilson law. Use a spatial side $L=4\cdot 2^k\ge1+\log\beta$, a physical transfer time step (a>0), and a two-step time-reversal invariant nonnegative weight $B\le C_*\sum_{p\in\mathcal S}(u_p+u_p^2)$, where `S` is the fixed spatial link star in the middle slice. In particular one can take $B=\beta R$ for the six-staple log-weight error. Along any trajectory with $a\beta^2$ bounded, for each fixed physical spectral cutoff $\Lambda$ the original error has compressed transfer norm $O_\Lambda(\beta^{-1})$. Constants may depend on the bound on $a\beta^2$, and no cutoff trajectory is derived here.

## 1. Squared deficits in a *perturbed* comparison measure

Use a rectangular torus $L^3\times m$, where $m=4\cdot 2^j$. Write
`Z_eps = integral exp[-sum_p u_p + eps sum_p v_p]`, with `v_p=u_p+u_p^2`.
The elementary bound $0\le u_p\le 2\beta$ gives $v_p\le(1+2\beta)u_p$.
For $0\le\epsilon(1+2\beta)\le1/4$, the perturbed action remains at least $3\sum_p u_p/4$.

The perturbed law has **site** reflection positivity in all four directions (no link-plane positivity asserted). For a reflection across two opposite planes through sites, condition on links lying in the planes. Every elementary plaquette is supported in one closed half; the boundary-only factors split equally. The two conditional integrals over non-boundary links are conjugate, including reversal of oriented links under reflection. The action is homogeneous and $E_p$ is invariant under inversion. Thus the full integral of a test function times its reflected conjugate is an integral of squared moduli. This works for the nonlinear plaquette weight itself and does not assume a character expansion with nonnegative coefficients.

Fix a plaquette $p$. Shift the side-four tiling so $p$ is strictly interior in all four coordinates. Disseminating `exp(u_p/4)` by the site-reflection chessboard inequality gives, with (N=V/4^4) and (V=L^3m),

    E_eps exp(u_p/4)
      <= [ E_eps exp((1/4) sum_{q in D} u_q) ]^(1/N)
      <= [ Z_W(beta/2) / Z_W(beta) ]^(1/N).

There are $N$ distinct plaquettes in the reflected set $D$, because its copies belong to disjoint interiors. In the last inequality the extra term removes at most another quarter of the original action, while $Z_\epsilon\ge Z_W(\beta)$. The known rectangular free-energy sandwich from Wilson-Defect-Pressure.md bounds the log of the last expression by $C[1+(3/L+1/m)\log\beta]$. In particular this is uniform with $m,L\ge1+\log\beta$. For each fixed $\beta,L$, taking $j\to\infty$ meets the temporal requirement. Since $(u+u^2)e^{-u/4}$ is bounded for nonnegative $u$, the first derivative of the *homogeneous* log partition function obeys

    d log Z_eps / d eps = sum_p E_eps v_p <= K V

throughout the indicated interval; there are six plaquettes per site. Hence `log(Z_eps/Z_0) <= K V eps`. Direct pointwise reduction of $v_p$ to a linear deficit in this last step would lose a factor of beta. It is used only to keep the perturbed law in the range where it has a uniform local exponential moment.

## 2. The time-line tilt, then the low-energy compression

In the periodic path integral, insert `exp(a s B)` every two time steps at one spatial link. To invoke the spatial chessboard inequality, treat this entire time line as one test factor; its spatial support fits in the strict interior of a side-four block. Disseminating only in the three spatial directions, with (N_s=(L/4)^3), gives

    log(Z_line/Z_0) <= (log Z_disseminated - log Z_0)/N_s
                    <= log(Z_eps/Z_0)/N_s <= K V eps / N_s,
    eps = c a s.

The finite constant (c) accounts for $C_*$ and the bounded repeat multiplicity of each plaquette. Reflected sources have disjoint spatial interiors, and any time repetition at a block edge is at most bounded by the original star size times the number of overlapping two-step blocks. All comparisons use nonnegative weights. With $a\beta^2$ bounded and $\beta\ge1$, choose one fixed (s>0) small enough that `c a s(1+2 beta) <= 1/4` everywhere along the trajectory. Then divide by (m/2) blocks and $a$, obtaining a uniform bound $C_s\le 2\cdot4^3 K c s$ for the pressure of the **local** two-step insertion.

The subsequence $m=4\cdot2^j$ realizes the same Perron pressure, since the finite-spatial-volume two-step kernel is strictly positive, symmetric and compact and the trace uses even powers. The auxiliary homogeneous perturbed model need not have a positive-semidefinite one-step transfer. Apply the pressure-to-midpoint criterion from Wilson-Defect-Pressure.md: $b=\|B\|_\infty\le C\beta^2$, (a b) is bounded, and consequently the midpoint form (E[B|f(X_0)|^2]) is uniformly bounded on unit vectors of energy at most $\Lambda$. The midpoint comparison bounds the absolute endpoint form as well. By self-adjointness this proves the compressed operator-norm claim after dividing by $\beta$. For $a\beta^2\to0$, the compressed forms for the insertion $B$ also agree to (o(1)).

## Checks and limits

- This upgrades the earlier **linear** source bound to the quadratic plaquette majorant, for the original Wilson transfer at a fixed physical energy cutoff. It makes no claim on the whole Hilbert space, finite temporal realizations of ground vectors, arbitrary frozen boundaries, or on blocked laws.
- The pressure is per *one spatial location*, not divided by the whole spatial volume after taking the transfer limit. The factor (N_s) comes from spatial dissemination before that limit.
- No estimates on a physical mass or gap are assumed or inferred. A one-link error $O(1/\beta)$ does not bound the accumulation from eliminating many links, and this argument does not imply the perturbed or blocked action retains the hypotheses needed to iterate.
- Next: test a genuinely multi-link replacement, including higher-order connected terms, and determine which norm could control their accumulated error at a blocking step. Do not multiply the fixed-link error by volume and call the resulting estimate uniform.

Cross-check: `check_quadratic_pressure.py` verifies reflected plaquette counts/strict interiors and the action comparisons numerically. It is not a Wilson simulation or a substitute for the inequalities. Chessboard method: [Fröhlich–Israel–Lieb–Simon](https://www.math.caltech.edu/SimonPapers/93.pdf); partition approach: [Chatterjee](https://arxiv.org/abs/1602.01222); physical transfer: [Lüscher](https://doi.org/10.1007/BF01614090).
