# Low-energy equivalence to a midpoint multiplication form

2026-12-06 UTC. Scope: original finite-spatial-volume Wilson ground-state transfer and stationary two-sided path; not a finite periodic time trace, not a blocked flow, and not a continuum mass-gap proof.

## Result

Let P=exp(-aH) be the physical reversible ground-state Markov transfer. Write X_-, X_0, X_+ for three consecutive stationary spatial slices. Let B=βR be the nonnegative, reflection-even two-slab local insertion, with deterministic bound b=||B||∞ ≤ Cβ². Its self-adjoint end-to-end form is Q(f)=E[B overline(f(X_-)) f(X_+)], not assumed positive. Define

    W(x)=E[B|X_0=x],  A(f)=E[B |f(X_0)|²]=<f,Wf>.

For any unit f of spectral energy ≤ Λ, put δ=2b(1-exp(-aΛ))≤2CaΛβ². Then

    |Q(f)-A(f)| ≤ 2 sqrt(δ A(f)) + δ.

In fact take d_±=f(X_±)-f(X_0). Spectral calculus and stationarity give E|d_±|²=2<f,(I-P)f>≤2(1-exp(-aΛ)); hence E[B |d_±|²]≤δ. Expand the endpoint product at f(X_0). Cauchy–Schwarz in path measure weighted by B gives the two square-root terms and the δ term. The proof works for complex f and any bounded nonnegative real B with the stated symmetry. It does not require a positivity-preserving fractional transfer power or any density domination.

Set U=||ΠΛ W ΠΛ|| and J=||ΠΛ βM ΠΛ||, where M inserts R. Then J≤U+2 sqrt(δU)+δ, and, since A−2 sqrt(δA)−δ≤J,

    U ≤ (sqrt(δ) + sqrt(J+2δ))².

Thus the original insertion and the midpoint multiplication have equivalent uniform boundedness whenever aΛβ² is bounded uniformly. If aΛβ²→0 and either family is uniformly bounded, their compressed operators converge to one another in norm, with the same bound 2 sqrt(δU)+δ on the norm difference. The estimate is volume-independent. An assumed or separately established cutoff trajectory is needed; this does not prove a(β).

## How to exploit the midpoint

Conditioning on the entire central time slice makes the future and past Wilson half-paths independent in the stationary ground-state construction. For the spatial fixed link e at that slice, the four spatial plaquette deficits E_p are then already determined, and the two temporal plaquettes belong to opposite half-paths. In particular the pointwise staple bound βR≤C[(βD)+(βD)²] with D≤10 Σ_{p containing e} E_p yields

    W ≤ C' [Σ_{p spatial in star(e)} (βE_p + (βE_p)²)
             + Σ_{p temporal in star(e)} E[βE_p + (βE_p)² | X_0]].

We used (Σ q_i)²≤6 Σ q_i²; no independence is needed for that inequality. The temporal terms only need one-side conditional second moments, not the two-sided bridge. The two are equal for time-reflected plaquettes under the stationary law. Controlling the low-energy compressions of these one-slab and spatial terms would suffice, but remains open; the displayed upper bound is not necessary. In particular the conditional future law retains the true Wilson vacuum factors and is not the product Haar-temporal increment law.

This gives a cutoff-state equivalence, unlike the earlier pointwise end-row occupation criterion (which is only sufficient). It avoids proving any worst-case return estimates merely to move the insertion from the two-slab path to a local slice multiplication form. It does not assert a new general transfer-matrix construction or novelty in probability inequalities; the advance is the application and explicit cutoff error on this insertion.

Source for physical Wilson transfer framework: M. Lüscher, Commun. Math. Phys. 54 (1977), DOI https://doi.org/10.1007/BF01614090. Numerical cross-check uses arbitrary positive reversible finite-state chains and a random endpoint-symmetric path weight, including complex cutoff test vectors and direct matrix checks. It is verification of algebra, not 4D numerical evidence.
