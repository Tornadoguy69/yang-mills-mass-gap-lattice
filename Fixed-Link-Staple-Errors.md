# Fixed-link staple errors under the periodic Wilson law

## Result and scope

For four-dimensional SU(2) Wilson gauge theory with weight exp(−β Σ_p E_p), E_p=1−ReTr(U_p)/2, take a periodic torus of side L=4·2^n, n≥1, and β≥1. At any fixed link the anchored exact six-staple log weight differs from its first-order pair interaction by R. For each fixed 1≤p<∞,

    ||R||_p ≤ C_p/β       when L≥1+log β.

The constants are independent of β, eligible L and link. This gives the same fixed-link bound for subsequential periodic thermodynamic limits for each β. It also controls some insertions, specified below. It does not apply as stated to arbitrary boundary conditions or to a measure obtained by repeated blocking. This is a project-specific consequence of established methods, not a novelty claim or a mass-gap proof.

## 1. A one-plaquette exponential moment

Write S=Σ_p E_p and z(s)=∫ exp[−s(1−ReTr g/2)] dg with normalized Haar. Cut the four wrap seams of the torus and let M_o=3L⁴−4L³+1 count the non-tree links of the resulting open box. For the torus M_t=3L⁴+1. Then

    z(24s)^M_t ≤ Z_torus(s) ≤ z(s)^M_o.

Lower bound: gauge-fix the spanning tree of the open box, also a spanning tree of the torus. The deficit of a plaquette is at most four times the sum of its four link deficits (unit quaternion triangle inequality and Cauchy–Schwarz); each link occurs in six plaquettes. Upper bound: omit wrap plaquettes and apply the open-box triangular Haar change of variables in Volume-Uniform-Staple-Alignment.md; the now-unused wrap links integrate to one. As in that note, z(s)≤√(2/π)s^(−3/2) for s>0 and z(s)≥[4/(3πe)]s^(−3/2) for s≥1.

Tile by blocks of linear side 4, using site reflection planes at multiples of 4. Translate the tiling so the chosen plaquette has all vertices strictly inside the reference block. Use the chessboard inequality on f=exp(βE_p/2). Site-reflection positivity holds directly for Wilson weights: condition on the links lying in the two opposite reflection planes; every elementary plaquette then lies in one closed half, the actions in the two halves are reflected copies, and boundary-only factors can be divided equally. The reflected expectation is an integral of squared moduli. The chessboard reflection/Cauchy–Schwarz argument applies to edge variables with reflection inverting a link if its canonical orientation reverses. Trace deficits are invariant under reversing the plaquette orientation. The reflected copies of the test plaquette are distinct since their vertices are strictly inside distinct blocks. Put N=(L/4)^4. Then

    E exp(β E_p/2) ≤ [E exp((β/2)Σ_disseminated E_p)]^(1/N)
                  ≤ [Z_torus(β/2)/Z_torus(β)]^(1/N).

To check uniformity, put A=√(2/π)·2^(3/2), B=[4/(3πe)]·24^(−3/2). The logarithm of the bound is at most

    [M_o log A − M_t log B + (3/2)(M_t−M_o) log β] / N.

The first two coefficients are bounded in L, and the last term equals 1536 log β/L. Hence the exponential moment is bounded by a constant C₀ independent of the claimed parameters. Constants here are deliberately loose. See [Biskup, Theorem 5.8](https://www.math.ucla.edu/~biskup/PDFs/papers/Biskup-Prague-notes.pdf#page=44) for the chessboard inequality and [Faria da Veiga–O’Carroll](https://arxiv.org/abs/2205.07376) for related multireflection methods for lattice-gauge plaquette sources.

## 2. The local log error

With a_i the k=6 staples, take D=Σ_{i<j}(1−a_i·a_j), u=βD, and a=√(k²−2D). Let Z_1(t)=∫ exp(t g₀) dg. Then R=|log Z_1(βa)−log Z_1(βk)+u/k|. Using the common link as a reference, D≤2(k−1)Σ_{p containing e}E_p. Hölder across the six plaquettes gives E exp(u/120)≤C₀ by Section 1. This uses no independence assumption.

On D≤k²/4, the derivative estimate in Volume-Uniform-Staple-Alignment.md yields R≤[√2 u²/k³+2C u/k²]/β. On all configurations, 0≤(log Z_1)'≤1 and k−a=2D/(k+a)≤2D/k, so R≤u/k. On the excluded region D>k²/4, this gives R≤4u²/(β k³). Hence R≤C₁(u+u²)/β globally. Exponential moments of u give the stated Lp estimate, with C_p=O(p²) as p grows. Also P(R>δ)≤C₂ exp(−c√(βδ)) when βδ≥1 (adjust constants), and the first-moment estimate needs no link averaging.

## 3. Which weighted comparisons follow

* If a normalized density w with respect to this Wilson law satisfies ||w||_q≤K for a fixed q>1, then E[w R]≤KK_q/β by Hölder, with K_q=C_{q/(q−1)} above. More generally this works for signed insertions in absolute value, with the corresponding norm bound.
* If Q has relative entropy H(Q|P)≤K, then E_Q[min(1,R)]≤C(1+K)/√β. Indeed √β min(1,R) ≤ √(βR) ≤ C₃(1+u), so for a fixed sufficiently small λ, E_P exp(λ√β min(1,R)) is uniformly bounded. The entropy variational inequality gives the result. Bounded entropy here is a criterion, not a fact proved for transfer-state densities.

The limit p=∞ is not available: even very rare configurations can produce errors of order β. Nor does multiplying by a local insertion in the original measure automatically give a transfer-form comparison after blocking. A next check is whether positive-physical-time smoothing controls the density of reconstructed low-energy states at an insertion, uniformly in cutoff and volume, or whether this comparison needs a different norm. Nothing here rules out states concentrated on rare configurations.
