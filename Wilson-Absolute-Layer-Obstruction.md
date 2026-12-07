# Sharp absolute one-link error and an obstruction to summing over a layer
2026-12-07 UTC. Original periodic four-dimensional SU(2) Wilson law. This is an obstruction to absolute-error summation, not to the signed, normalized blocking operation.

## Claim

Let R_e be the absolute anchored log-weight error of the first-order six-staple approximation from Fixed-Link-Staple-Errors.md. There are positive constants c0,c1 and beta0, independent of volume and link, such that for beta>=beta0,

    P_W(R_e >= c0/beta) >= c1.

The lower bound also holds conditional on all links except one specified outer link of the staple star. Consequently the previous O(1/beta) bound for the mean is sharp (for the earlier eligible volumes). In particular a layer of N links costs at least c0 c1 N/beta if the errors are summed in absolute value, even in the original Wilson vacuum. No independence between errors is needed.

## Proof

1. **Find one source of unavoidable angular variation.** Let the six oriented unit quaternion staples be A_1,...,A_6 and D=sum_{i<j}(1-A_i dot A_j). In one chosen plaquette incident to e, let e' be the edge parallel and opposite to e. For torus side at least four, e' occurs in A_1 and not in the other five. Condition on every link other than e'. Because the Wilson action couples a single link to six staples, the conditional density of e', with respect to Haar on S^3, is proportional to exp(lambda q dot n) with 0<=lambda<=6 beta and n a unit direction (irrelevant when lambda=0). Left/right multiplication by fixed unit quaternions and quaternion inversion are orthogonal maps on S^3. Thus the same conditional density description holds for A_1, with a possibly different direction.

2. **A cap of radius proportional to beta^(-1/2) cannot capture all the probability.** Write S=A_2+...+A_6, D_5=sum_{2<=i<j}(1-A_i dot A_j). If |S|<=5/2, then D=D_5+5-A_1 dot S>=5/2. Otherwise v=S/|S| is fixed under the conditioning and

       D=D_5+(5-|S|)+|S|(1-A_1 dot v) >= (5/2)(1-A_1 dot v).

   For any fixed K>0, the probability of the cap {1-A_1 dot v<K/beta} is at most its probability for the density centered at v and lambda=6 beta. For fixed lambda, apply the layer-cake formula to the density: each superlevel set is a cap centered at n, and its intersection with the test cap has Haar measure at most the smaller of the two measures, attained if their centers agree. The aligned cap probability is then increasing in lambda by the monotone likelihood ratio of the scalar deficit y=1-A_1 dot v. At lambda=6 beta the chance of y in [K/beta,(K+1)/beta] is bounded below independently of beta>=K+1:

       numerator >= (2/pi) exp[-6(K+1)] sqrt(K) beta^(-3/2)
       denominator z(6 beta) <= sqrt(2/pi)(6 beta)^(-3/2).

   Here the Haar deficit density is (2/pi)sqrt(y(2-y)), and on the stated interval y<=1. For any fixed M>0 use K=2M/5, and enlarge beta0 so that 5/2>=M/beta in the first case. This proves a uniform positive lower bound on P(D>=M/beta | all links except e').

3. **That spread forces a nonvanishing first-order truncation error.** Put k=6, x=sqrt(k^2-2D), and F(t)=log integral_{S^3} exp(t q_0)dHaar(q). The signed error is

       G(D)=F(beta x)-F(beta k)+beta D/k; R_e=|G(D)|.

   For D<=k^2/4 and beta>=1, the earlier one-variable bound F'(t)>=1-C/t gives

       G(D) <= beta(x-k)+beta D/k+C log(k/x)
            <= -beta D^2/(2k^3)+(2C/k^2)D.

   The last step uses sqrt(1-z)<=1-z/2-z^2/8 for 0<=z<=1, and -log(1-z)<=2z for z<=1/2. Choose M>=max(1,8Ck). Then on M/beta<=D<=k^2/4, G(D)<=-beta D^2/(4k^3)<=-M^2/(4k^3 beta). For D>=k^2/4, use F(beta x)<=beta x and F(beta k)>=beta k+log(c)-(3/2)log(beta k) from the elementary one-link integral. They give G(D)<=-beta k/32+(3/2)log(beta k)-log(c), which is <=-beta k/64 after raising beta0. Both regimes yield R_e>=c0/beta on the event in step 2. No large- or small-plaquette concentration result was needed for the lower bound.

## Consequence for parallel blocking

On a four-dimensional torus first, take the middle-slice parallel layer from Wilson-Energy-Form-and-Parallel-Layer.md, containing N=L^3/4 links. Each local error is a function only of retained links when the layer is integrated exactly. The finite-time uniform lower estimate passes to the stationary vacuum by the finite-spatial-volume transfer limit, for the continuous bounded function R_e (equivalently one may pass the bound on its expectation). Testing with the unit constant ground-state vector f=1 gives

       E_vac sum_{e in layer} R_e >= c N/beta.

The same argument works for the layer's subset in a fixed positive physical volume, where N is of order a^(-3) if the box contains that volume. Along beta->infinity with a beta^2 bounded, a^(-3)/beta diverges. Therefore no bound using only the absolute sum can make the error from replacing a macroscopic layer small in this form norm. The signed errors may cancel and the vacuum energy may shift; this result neither bounds nor rules out a vacuum-normalized comparison. An honest next target is the centered signed source and its response in excited states, or a blocking approximation that preserves more than the first-order term.

Checks: the companion script verifies the unique outer-link geometry, the elementary signed-error comparison against the exact one-link integral, and the Haar cap tail scaling. It is not a Wilson Monte Carlo or an independent proof. Standard one-link conditional underlying step 1: [Creutz, Phys. Rev. D 21, 2308](https://doi.org/10.1103/PhysRevD.21.2308).
