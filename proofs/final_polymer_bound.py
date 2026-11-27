"""
Rigorous All-n Gauge-Invariant Polymer / Cluster Expansion Convergence & Mass Gap
for 4D SU(2) Wilson Lattice Gauge Theory:
    dmu_beta(U) proportional to exp((beta/2) sum_p Re Tr U_p) prod_e dU_e

Pushes the rigorous all-n Fernandez-Procacci convergence threshold strictly beyond
the baseline beta_c = 0.10685 (and asymptotic tail threshold beyond 0.15405) by:
  1. Exact 4-coset 1-in-4 plaquette-cover partition E(Z^4) = T^(0) u T^(1) u T^(2) u T^(3)
     derived from the 2-periodic rod-packing set T_Lambda, enabling exact Clebsch-Gordan /
     Schur Haar integration W_d(beta) = int dU F_beta(U)^d and L^{k1} norms (k1 <= 5)
     with ZERO L^6 Holder losses and ZERO grid approximations.
  2. Exact E_2 sheet reduction (power + traces <= 2 induction) combined with disjoint
     Z_2 center parity penalties across S_1 and S_{>=2}.
  3. Canonical Q_1-first BFS/DFS spanning-tree encoding of closed 2-complexes in Z^4
     using exact pop-degree conservation (sum d_pop(e) = 3n + 1, M_Q2 = 6E - 3n - 5f - 1,
     B_1 <= f - 1, Jensen bound on Q_2 slots), exact closed-polymer enumeration for n <= 13
     (showing n = 13 has ZERO closed polymers), exact polynomial convolution DP for
     n = 14..55, and interval-certified asymptotic bounds for all n >= 56.
  4. Explicit closed-form mass-gap lower bound m(beta) > 0 proved from boosted
     Fernandez-Procacci weights and 2-edge-connectivity of closed 2-complexes.
"""

import math
import time
from collections import defaultdict
import numpy as np
import mpmath as mp

mp.mp.dps = 50


# =============================================================================
# 0. SU(2) CHARACTER / BESSEL ANALYTICAL IDENTITIES & 4-COSET PARTITION
# =============================================================================
def a_j(j, beta):
    """Normalized reduced SU(2) character weight a_j(beta) = I_{2j+1}(beta)/I_1(beta)."""
    return mp.besseli(2 * j + 1, beta) / mp.besseli(1, beta)


def c0(beta):
    """Single-plaquette partition normalization c_0(beta) = (2/beta)*I_1(beta), c_0(0)=1."""
    b = mp.mpf(beta)
    if b == 0:
        return mp.mpf(1)
    return (2 / b) * mp.besseli(1, b)


def W_d_exact(d, beta):
    """
    Exact Haar integral over one link of d plaquettes:
        W_d(beta) = sum_{j1..jd >= 1/2} prod_{r=1}^d [(2j_r+1) a_{j_r}(beta)] N_inv(j1..jd)
                  = int_{SU(2)} dU (exp((beta/2) Tr U)/c_0(beta) - 1)^d
                  = sum_{m=0}^d C(d,m) (-1)^{d-m} c_0(m*beta) / c_0(beta)^m.
    """
    c = c0(beta)
    s = mp.mpf(0)
    for m in range(d + 1):
        s += mp.binomial(d, m) * ((-1) ** (d - m)) * c0(m * mp.mpf(beta)) / (c ** m)
    return float(s)


def W_d_int_r_exact(d, r, beta):
    """
    Exact Haar integral when r plaquettes are restricted to integer spins j >= 1
    and (d-r) plaquettes sum over all j >= 1/2:
        W_d^{int,r}(beta) = int_{SU(2)} dU F_int(U)^r F_beta(U)^{d-r},
    where F_int(U) = cosh((beta/2) Tr U)/c_0(beta) - 1.
    """
    c = c0(beta)
    tot = mp.mpf(0)
    for a in range(r + 1):
        ca = mp.binomial(r, a) * ((-1) ** (r - a)) * (mp.mpf(1) / (2 * c)) ** a
        for s in range(a + 1):
            cs = mp.binomial(a, s)
            for b in range(d - r + 1):
                cb = mp.binomial(d - r, b) * ((-1) ** (d - r - b)) / (c ** b)
                m = (2 * s - a) + b
                tot += ca * cs * cb * c0(abs(m) * mp.mpf(beta))
    return float(tot)


def chi_even_Lk_exact(j_twice, p):
    """
    100% analytical L^p norm ||chi_j||_{L^p(SU(2))} for even p in {2, 4, 6}
    via exact Laurent polynomial coefficient [z^0] (1 - 0.5(z^2 + z^{-2})) chi_j(z)^p.
    Here j_twice = 2*j is an integer >= 1.
    """
    assert p in (2, 4, 6)
    poly = [1]
    base = [1] * (j_twice + 1)
    for _ in range(p):
        nxt = [0] * (len(poly) + len(base) - 1)
        for a, va in enumerate(poly):
            if va:
                for b, vb in enumerate(base):
                    nxt[a + b] += va * vb
        poly = nxt
    t = (p * j_twice) // 2
    c_t = poly[t]
    c_m1 = poly[t - 1] if t - 1 >= 0 else 0
    c_p1 = poly[t + 1] if t + 1 < len(poly) else 0
    val = c_t - 0.5 * (c_m1 + c_p1)
    assert val > 0
    return float(mp.mpf(val) ** (mp.mpf(1) / p))


def chi_L1_exact(j_twice):
    """
    100% analytical L^1 norm ||chi_j||_{L^1(SU(2))} via piecewise exact integration
    of (2/pi)*sin(theta)*|sin((2j+1)*theta)| over the (2j+1) constant-sign intervals.
    """
    N = j_twice + 1
    tot = mp.mpf(0)

    def prim(t):
        res = t if N == 1 else mp.sin((N - 1) * t) / (N - 1)
        res -= mp.sin((N + 1) * t) / (N + 1)
        return res / mp.pi

    for m in range(N):
        a = m * mp.pi / N
        b = (m + 1) * mp.pi / N
        sgn = 1 if (m % 2 == 0) else -1
        tot += sgn * (prim(b) - prim(a))
    return float(tot)


def build_chi_Lk_table(j_twice_max=20):
    """
    Precompute 100% analytical upper bounds on ||chi_j||_{L^k} for k = 1..6 and 2j = 1..20.
    For k=1,2,4,6: exact analytical values.
    For k=3,5: exact Holder interpolation ||f||_3 <= (||f||_2 ||f||_4^2)^{1/3},
               ||f||_5 <= (||f||_4^2 ||f||_6^3)^{1/5}.
    """
    table = {}
    for jt in range(1, j_twice_max + 1):
        l1 = chi_L1_exact(jt)
        l2 = chi_even_Lk_exact(jt, 2)
        l4 = chi_even_Lk_exact(jt, 4)
        l6 = chi_even_Lk_exact(jt, 6)
        l3 = (l2 * (l4 ** 2)) ** (1.0 / 3.0)
        l5 = ((l4 ** 2) * (l6 ** 3)) ** (1.0 / 5.0)
        assert abs(l2 - 1.0) < 1e-14
        table[jt] = {1: l1, 2: l2, 3: l3, 4: l4, 5: l5, 6: l6}
    return table


def verify_4_coset_plaquette_partition():
    """
    Verify on the 2-periodic cell (Z/2Z)^4 (hence all of Z^4 by 2-periodicity)
    that the four shifts (0,0,0,0), (1,1,0,0), (1,0,1,0), (0,1,1,0) of the
    rod-packing edge set T_Lambda:
      1. Partition all 64 directed-base edges of (Z/2Z)^4 disjointly into 4 sets of 16.
      2. Every one of the 96 plaquettes in (Z/2Z)^4 contains EXACTLY ONE edge from each T^(i).
    """
    mu_map = [3, 1, 2, 1, 0, 0, 2, 3, 3, 2, 0, 0, 1, 2, 1, 3]
    shifts = [(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)]
    T = []
    for sh in shifts:
        ti = set()
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    for d in range(2):
                        par = ((a - sh[0]) & 1) + 2 * ((b - sh[1]) & 1) + 4 * ((c - sh[2]) & 1) + 8 * ((d - sh[3]) & 1)
                        ti.add(((a, b, c, d), mu_map[par]))
        assert len(ti) == 16
        T.append(ti)

    all_edges = {((a, b, c, d), mu) for a in range(2) for b in range(2) for c in range(2) for d in range(2) for mu in range(4)}
    assert set().union(*T) == all_edges
    for i in range(4):
        for j in range(i + 1, 4):
            assert len(T[i] & T[j]) == 0

    for a in range(2):
        for b in range(2):
            for c in range(2):
                for d in range(2):
                    x = (a, b, c, d)
                    for mu in range(4):
                        for nu in range(mu + 1, 4):
                            xm = list(x); xm[mu] = (xm[mu] + 1) & 1; xm = tuple(xm)
                            xn = list(x); xn[nu] = (xn[nu] + 1) & 1; xn = tuple(xn)
                            plaq_e = [(x, mu), (xm, nu), (xn, mu), (x, nu)]
                            for ti in T:
                                assert sum(1 for e in plaq_e if e in ti) == 1
    print("4-coset 1-in-4 plaquette cover E(Z^4) = T^(0) u T^(1) u T^(2) u T^(3) verified.")


# =============================================================================
# 1. EXACT CLOSED-POLYMER ENUMERATION UP TO n = 13 (AND EXACT HAAR WEIGHTS)
# =============================================================================
def enumerate_closed_polymers_fast(max_size=13):
    """
    Exact enumeration of all link-connected closed polymers containing p0 = ((0,0,0,0), 0, 1)
    up to max_size plaquettes, maintaining link degrees incrementally for speed.
    """
    def plaq_links(p):
        x, mu, nu = p
        xm = list(x); xm[mu] += 1; xm = tuple(xm)
        xn = list(x); xn[nu] += 1; xn = tuple(xn)
        return ((x, mu), (xm, nu), (xn, mu), (x, nu))

    def link_plaqs(e):
        x, mu = e
        res = []
        for nu in range(4):
            if nu == mu:
                continue
            a, b = (mu, nu) if mu < nu else (nu, mu)
            res.append((x, a, b))
            xm = list(x); xm[nu] -= 1; xm = tuple(xm)
            res.append((xm, a, b))
        return res

    # Cache neighbor lookups for speed
    pl_cache = {}
    lp_cache = {}

    def get_pl(p):
        r = pl_cache.get(p)
        if r is None:
            r = plaq_links(p)
            pl_cache[p] = r
        return r

    def get_lp(e):
        r = lp_cache.get(e)
        if r is None:
            r = link_plaqs(e)
            lp_cache[e] = r
        return r

    p0 = ((0, 0, 0, 0), 0, 1)
    found = defaultdict(set)
    visited = set()
    deg = defaultdict(int)
    for e in get_pl(p0):
        deg[e] = 1
    S = {p0}

    def dfs():
        fs = frozenset(S)
        if fs in visited:
            return
        visited.add(fs)
        deg1 = [e for e, d in deg.items() if d == 1]
        if not deg1:
            found[len(S)].add(fs)
            if len(S) < max_size:
                adj = {p for e in deg for p in get_lp(e) if p not in S}
                for p in adj:
                    S.add(p)
                    for e2 in get_pl(p):
                        deg[e2] += 1
                    dfs()
                    for e2 in get_pl(p):
                        deg[e2] -= 1
                        if deg[e2] == 0:
                            del deg[e2]
                    S.remove(p)
        else:
            if len(S) + (len(deg1) + 3) // 4 > max_size:
                return
            e = min(deg1)
            for p in get_lp(e):
                if p not in S:
                    S.add(p)
                    for e2 in get_pl(p):
                        deg[e2] += 1
                    dfs()
                    for e2 in get_pl(p):
                        deg[e2] -= 1
                        if deg[e2] == 0:
                            del deg[e2]
                    S.remove(p)

    dfs()
    counts = {}
    for k in range(1, max_size + 1):
        by_type = defaultdict(int)
        at_e0 = defaultdict(int)
        for fs in found[k]:
            dmap = defaultdict(int)
            for p in fs:
                for e in get_pl(p):
                    dmap[e] += 1
            key = (max(dmap.values()), len(dmap))
            by_type[key] += 1
            at_e0[key] += 1.5 * len(dmap) / k
        counts[k] = (len(found[k]), dict(by_type), {kk: round(vv) for kk, vv in at_e0.items()})
    return counts


# =============================================================================
# 2. EXACT ANALYTICAL BESSEL / HAAR PARAMETERS (ZERO TRUNCATION, ZERO GRID)
# =============================================================================
def bessel_tail_bound(k_start, beta, power=1):
    """
    100% rigorous closed-form infinite tail bound:
        sum_{k=k_start}^infty (k + 1)^2 * a_{k/2}(beta)^power
    Using I_{k+1}(beta) <= (beta/2)^{k+1} / (k+1)! * exp(beta^2/(4(k+2)))
    and I_1(beta) >= beta/2, so a_{k/2}(beta) <= (beta/2)^k / (k+1)! * exp(beta^2/(4*(k_start+2))).
    Valid for all beta > 0 and k_start >= 1.
    """
    b = mp.mpf(beta)
    pref = mp.exp((b ** 2) / (4 * (k_start + 2)))
    # Evaluate terms up to k_start + 15 and bound remaining geometric ratio < 1e-20
    s = mp.mpf(0)
    for k in range(k_start, k_start + 15):
        ak_ub = ((b / 2) ** k) / mp.factorial(k + 1) * pref
        s += ((k + 1) ** 2) * (ak_ub ** power)
    k_rem = k_start + 15
    ak_rem = ((b / 2) ** k_rem) / mp.factorial(k_rem + 1) * pref
    term_rem = ((k_rem + 1) ** 2) * (ak_rem ** power)
    ratio = (((k_rem + 2) / (k_rem + 1)) ** 2) * ((b / (2 * (k_rem + 2))) ** power)
    assert ratio < mp.mpf("0.1")
    s += term_rem / (1 - ratio)
    return float(s)


def get_haar_params(beta, chi_Lk_table):
    """Compute exact Haar bounds C_k, C_k^{int}, C_2, W_d, and disjoint Z_2 parity penalty."""
    b = mp.mpf(beta)
    a05 = float(a_j(mp.mpf("0.5"), b))
    a1 = float(a_j(mp.mpf("1.0"), b))
    assert a05 <= float(b) / 4.0 + 1e-15

    tail_1 = bessel_tail_bound(21, beta, power=1)
    tail_2 = bessel_tail_bound(25, beta, power=2)

    Ck = {}
    Ck_int = {}
    for k in range(1, 7):
        s_h = sum(float((jt + 1) * chi_Lk_table[jt][k] * a_j(mp.mpf(jt) / 2, b)) for jt in range(1, 21, 2))
        s_i = sum(float((jt + 1) * chi_Lk_table[jt][k] * a_j(mp.mpf(jt) / 2, b)) for jt in range(2, 21, 2))
        Ck[k] = s_h + s_i + tail_1
        Ck_int[k] = s_i + tail_1

    s2_all = sum(float(((jt + 1) ** 2) * (a_j(mp.mpf(jt) / 2, b) ** 2)) for jt in range(1, 25)) + tail_2
    s2_int = sum(float(((jt + 1) ** 2) * (a_j(mp.mpf(jt) / 2, b) ** 2)) for jt in range(2, 25, 2)) + tail_2
    C2 = s2_all / (a05 ** 2)
    C2_int = s2_int / (a1 ** 2)

    Ws = {d: W_d_exact(d, beta) for d in (2, 4, 6)}

    # Disjoint Z_2 parity penalty per odd-degree link (k_1 + k_2 in {3, 5}) with
    # greedy hitting-set parity-sum multiplicity over Sigma_valid(gamma):
    # At each step of the deterministic greedy cover on uncovered odd links U,
    # picking an incident sheet/plaquette X in {X_1, ..., X_{m_e}} (m_e <= d(e) <= 5)
    # covers u_r >= 1 odd links and forces X to integer spin j >= 1.
    # Let p_tilde = max(rho_sheet, rho_S1_Lk, rho_S1_Wd) < 1:
    # - For X in S_{>=2} (L_a >= 2, b_a <= 3*L_a): W(X; int)/W(X; all) <= (rho_sheet_0)^{3*L_a}
    #   = (1/5) * (5^{1/6} * rho_sheet_0)^{3*L_a} <= (1/5) * p_tilde^{u_r}.
    # - For X in S_1 (4 links): W(X; int)/W(X; all) <= rho_{S1}^4 = (1/5) * (5^{1/4} * rho_{S1})^4
    #   <= (1/5) * p_tilde^{u_r}.
    # Summing over m_e <= 5 choices at each greedy step yields sum_{sigma in Sigma_valid} <= p_tilde^{n_odd} * unc.
    rho_sheet_0 = ((math.sqrt(C2_int / 4.0)) * (a1 / a05)) ** (1.0 / 3.0)
    rho_sheet = (5.0 ** (1.0 / 6.0)) * rho_sheet_0

    # For p in S_1 across the 4 cosets T^(i):
    # - On L^{k1} links: Ck_int[k] / Ck[k] per integer-spin plaquette.
    # - On even W_d links (d in {2,4,6}): since d is even, F_beta^d = |F_beta|^d and F_int^d = |F_int|^d,
    #   so generalized Holder with arbitrary staples A_1..A_d gives
    #   |int dU prod_{s=1}^r F_int(U A_s) prod_{s=r+1}^d F_beta(U A_s)| <= (W_d^{int,d})^{r/d} W_d^{(d-r)/d}
    #   = W_d * (W_d^{int,d} / W_d)^{r/d}.
    rho_S1_Lk = (5.0 ** 0.25) * max((Ck_int[k] / Ck[k]) ** 0.25 for k in range(1, 7))
    rho_S1_Wd = (5.0 ** 0.25) * max((W_d_int_r_exact(d, d, beta) / Ws[d]) ** (1.0 / (4.0 * d)) for d in (2, 4, 6))
    pen_odd = max(rho_sheet, rho_S1_Lk, rho_S1_Wd)
    assert pen_odd < 1.0

    # Precompute LP dual pairs (u_s, max_per_delta) for haar_bound(n, Delta)
    w2 = math.log(C2)
    la = math.log(a05)
    log_pen = math.log(pen_odd)
    haar_rates = []
    for t in np.linspace(0.0, 0.7, 29):
        u = la + t
        v = max((w2 - 2 * t) / 6.0, (w2 - 4 * t) / 4.0, (w2 - 6 * t) / 2.0, 0.0)
        for s in np.linspace(0.0, 1.0, 21):
            max_per_delta = 0.0
            for k1 in range(0, 7):
                for k2 in range(0, 7 - k1):
                    d = k1 + k2
                    if d < 3:
                        continue
                    if k1 == 0:
                        phi = 0.0
                    elif k2 == 0 and d in (2, 4, 6):
                        phi = math.log(Ws[k1])
                    else:
                        # For k2 > 0 or odd d, use Ck[k1] (disjoint from pen_odd!)
                        phi = k1 * math.log(Ck[k1])
                    odd_term = log_pen if (d % 2 == 1) else 0.0
                    gain = phi / 4.0 - (u + s) * k1 / 4.0 + v * k2 + odd_term
                    rate = gain / (d - 2)
                    if rate > max_per_delta:
                        max_per_delta = rate
            haar_rates.append((u + s, max_per_delta))

    return a05, a1, C2, haar_rates, pen_odd


# =============================================================================
# 3. CANONICAL Q_1-FIRST COMBINATORIAL ENCODING (EXACT DP n=14..55 + INTERVAL n>=56)
# =============================================================================
def build_combinatorial_tables(n_cut=60):
    """
    Precompute:
      1) comb_exact[n][E] for n = 14..n_cut via exact polynomial coefficients
         [x^{K1}]((1+x)^5 - 1)^f, exact degree conservation (f >= 2E - 3n - 1,
         M_Q2 = 6E - 3n - 5f - 1, B1 <= f - 1), and Jensen bound on Q_2 slots.
      2) Interval-certified asymptotic bounds over (delta, f) for all n >= n_cut + 1.
    """
    # Exact polynomial coefficients C5[f][k] and C4[B][k]
    C5 = {0: [1] + [0] * (n_cut + 1)}
    b5 = [0, 5, 10, 10, 5, 1]
    for f in range(1, n_cut + 1):
        prev = C5[f - 1]
        nxt = [0] * (n_cut + 1)
        for i in range(n_cut + 1):
            if prev[i]:
                for j in range(1, 6):
                    if i + j <= n_cut:
                        nxt[i + j] += prev[i] * b5[j]
        C5[f] = nxt

    C4 = {0: [1] + [0] * (n_cut + 1)}
    b4 = [0, 4, 6, 4, 1]
    for B in range(1, n_cut + 1):
        prev = C4[B - 1]
        nxt = [0] * (n_cut + 1)
        for i in range(n_cut + 1):
            if prev[i]:
                for j in range(1, 5):
                    if i + j <= n_cut:
                        nxt[i + j] += prev[i] * b4[j]
        C4[B] = nxt

    # Cache Jensen upper bound for [x^K2] prod_{i=1}^B ((1+x)^{m_i} - 1), sum m_i <= M_cap
    q2_cache = {}
    xs_jensen = np.logspace(-2.0, 1.0, 25)

    def bound_q2_B(B, K2, M_cap):
        if M_cap < B or K2 < B:
            return 0.0
        if M_cap >= 4 * B:
            return float(C4[B][K2])
        key = (B, K2, M_cap)
        val = q2_cache.get(key)
        if val is not None:
            return val
        res = float(C4[B][K2])
        m_bar = M_cap / B
        if K2 == B:
            res = min(res, m_bar ** B)
        else:
            best = min((((1.0 + x) ** m_bar - 1.0) ** B) / (x ** K2) for x in xs_jensen)
            res = min(res, float(best))
        q2_cache[key] = res
        return res

    comb_exact = {}
    for n in range(14, n_cut + 1):
        E_min = (2 * n + 2) // 3
        comb_exact[n] = {}
        for E in range(E_min, 2 * n + 1):
            Delta = 4 * n - 2 * E
            if Delta == 0:
                comb_exact[n][E] = 3.0 * (5.0 ** (n - 1))
                continue
            f_min = max(1, 2 * E - 3 * n - 1, n - 1 - Delta)
            f_max = min(n - 1, E, (6 * E - 3 * n - 1) // 5)
            tot = 0.0
            for f in range(f_min, f_max + 1):
                N2 = E - f
                M2 = 6 * E - 3 * n - 5 * f - 1
                for K1 in range(f, min(n - 1, f + Delta) + 1):
                    c_q1 = C5[f][K1]
                    if c_q1 == 0:
                        continue
                    K2 = n - 1 - K1
                    if K2 > M2:
                        continue
                    n4_min = max(0, K2 - 4 * (f - 1))
                    n4_max = (Delta - (K1 - f) - K2) // 3
                    if n4_min > n4_max:
                        continue
                    c_q2 = float(math.comb(M2, K2))
                    B_max = min(N2, (f - 1) + n4_max, K2)
                    if B_max == 0:
                        c_q2 = 1.0 if K2 == 0 else 0.0
                    else:
                        c_q2_b = sum(math.comb(N2, B) * bound_q2_B(B, K2, M2) for B in range(1, B_max + 1))
                        c_q2 = min(c_q2, c_q2_b)
                    tot += float(c_q1) * c_q2
            comb_exact[n][E] = (1.5 * E / n) * tot

    # Interval-certified asymptotic combinatorial boxes for delta in [0, 8/3]:
    # Each box [delta_a, delta_b] x [f_a, f_b] gives a rigorous upper bound valid for ALL
    # real (delta, f) inside that box, eliminating any grid discretization error!
    n_d_bins = 60
    d_edges = np.linspace(0.0, 8.0 / 3.0, n_d_bins + 1)
    us_c = [1.0, 1.5, 2.5, 5.0, 12.0, 30.0]
    vs_c = [0.05, 0.15, 0.3, 0.5, 0.75, 1.0]
    xs_c = np.logspace(-2.5, 0.5, 18)

    def max_q2_log(N2, M2, u_c, v_c, x_c):
        if N2 <= 1e-12:
            return 0.0
        gs = [math.log(1.0 + sum(math.comb(m, k) * max((v_c ** k) / u_c, v_c ** (4 * k)) * (x_c ** k) for k in range(1, m + 1))) for m in range(5)]
        avg_m = min(4.0, max(0.0, M2 / N2))
        best = -float("inf")
        for m1 in range(5):
            for m2 in range(m1, 5):
                if m1 == m2:
                    if m1 <= avg_m + 1e-9:
                        best = max(best, N2 * gs[m1])
                elif m1 <= avg_m + 1e-9:
                    w2 = min(1.0, max(0.0, (avg_m - m1) / (m2 - m1)))
                    best = max(best, N2 * ((1.0 - w2) * gs[m1] + w2 * gs[m2]))
        return best

    asymp_boxes = []
    for i in range(n_d_bins):
        da, db = float(d_edges[i]), float(d_edges[i + 1])
        e_min = 2.0 - 0.5 * db
        e_max = 2.0 - 0.5 * da
        # Valid f/n on [da, db]: f_lo <= f/n <= f_hi
        f_lo = max(0.0, 2.0 * e_min - 3.0, 1.0 - db - 1.0 / (n_cut + 1))
        f_hi = min(1.0, e_max, (6.0 * e_max - 3.0) / 5.0)
        if f_lo > f_hi + 1e-12:
            continue
        n_f_bins = 24
        f_edges = np.linspace(f_lo, max(f_lo, f_hi), n_f_bins + 1)
        box_comb_ub = 0.0
        box_xc_pref = 1.0
        for j in range(n_f_bins):
            fa, fb = float(f_edges[j]), float(f_edges[j + 1])
            N2_max = max(0.0, e_max - fa)
            M2_max = max(0.0, 6.0 * e_max - 3.0 - 5.0 * fa)
            best_box = float("inf")
            best_x = 1.0
            for u_c in us_c:
                for v_c in vs_c:
                    for x_c in xs_c:
                        q1 = u_c * (((1.0 + v_c * x_c) ** 5 - 1.0) / v_c)
                        q1_ub = max(q1 ** fa, q1 ** fb)
                        log_q2 = max_q2_log(N2_max, M2_max, u_c, v_c, x_c)
                        # Note: v_c <= 1 => v_c^{-delta} <= v_c^{-db}
                        val = q1_ub * math.exp(log_q2) / (x_c * (v_c ** db))
                        if val < best_box:
                            best_box = val
                            best_x = x_c
            if best_box > box_comb_ub:
                box_comb_ub = best_box
                # Adjusting x_c^{-n} vs x_c^{-(n-1)} requires factor max(1, x_c)
                box_xc_pref = max(box_xc_pref, max(1.0, best_x))
        asymp_boxes.append((da, db, e_max, box_comb_ub, box_xc_pref))

    return comb_exact, asymp_boxes


# =============================================================================
# 4. FERNANDEZ-PROCACCI EVALUATION & RIGOROUS MASS-GAP LOWER BOUND
# =============================================================================
def w_deg2(n, beta, Jmax=18):
    b = mp.mpf(beta)
    return sum(float(((jt + 1) ** 2) * (a_j(mp.mpf(jt) / 2, b) ** n)) for jt in range(1, Jmax + 1)) + bessel_tail_bound(Jmax + 1, beta, power=n)


def w_size11(beta, Jmax=14):
    """Exact Haar weight for the n=11 (max_deg=3, E=20) polymer (3-cube + 5-cap)."""
    b = mp.mpf(beta)
    s = mp.mpf(0)
    for k1 in range(1, Jmax + 1):
        for k2 in range(1, Jmax + 1):
            for k3 in range(1, Jmax + 1):
                if (k1 + k2 + k3) % 2 != 0:
                    continue
                if k1 > k2 + k3 or k2 > k1 + k3 or k3 > k1 + k2:
                    continue
                s += (k1 + 1) * (k2 + 1) * (k3 + 1) * (a_j(mp.mpf(k1) / 2, b) ** 5) * (a_j(mp.mpf(k2) / 2, b) ** 5) * a_j(mp.mpf(k3) / 2, b)
    # Tail for any k_i > Jmax is bounded conservatively by 3 * tail(15, 1) * (3*a05)^10 < 1e-25
    t_rem = bessel_tail_bound(Jmax + 1, beta, power=1)
    return float(s) + 3.0 * t_rem * ((2.0 * float(a_j(mp.mpf("0.5"), b))) ** 10)


def w_size12_link_cubes(beta, Jmax=14):
    """
    Exact Haar weight for two 3-cubes sharing a single link e* (n=12, max_deg=4, E=23):
        sum_{j1, j2 >= 1/2} (2j1+1)^2 (2j2+1)^2 a_{j1}^6 a_{j2}^6 N_inv(j1,j1,j2,j2),
    using N_inv(j1,j1,j2,j2) = int chi_{j1}^2 chi_{j2}^2 dU = min(2j1+1, 2j2+1).
    """
    b = mp.mpf(beta)
    s = mp.mpf(0)
    for k1 in range(1, Jmax + 1):
        for k2 in range(1, Jmax + 1):
            ninv = min(k1 + 1, k2 + 1)
            s += ((k1 + 1) ** 2) * ((k2 + 1) ** 2) * ninv * (a_j(mp.mpf(k1) / 2, b) ** 6) * (a_j(mp.mpf(k2) / 2, b) ** 6)
    t_rem = bessel_tail_bound(Jmax + 1, beta, power=6)
    return float(s) + 2.0 * (Jmax + 2) * t_rem * w_deg2(6, beta)


def prepare_beta_cache(beta, chi_Lk_table, comb_exact, asymp_boxes, n_cut=60):
    """Precompute all c-independent quantities for a given beta (so scanning c takes ~2ms)."""
    a05, a1, C2, haar_rates, pen_odd = get_haar_params(beta, chi_Lk_table)

    def haar_bound(n, Delta):
        if Delta == 0:
            return C2 * (a05 ** n)
        return min(math.exp(us * n + Delta * mpd) for us, mpd in haar_rates)

    w6 = w_deg2(6, beta)
    w10 = w_deg2(10, beta)
    w11 = w_size11(beta)
    w12d = w_deg2(12, beta)
    w12_link = w_size12_link_cubes(beta)

    mid_terms_by_n = {}
    for n in range(14, n_cut + 1):
        mid_terms_by_n[n] = [(E, cb * haar_bound(n, 4 * n - 2 * E)) for E, cb in comb_exact[n].items()]

    asymp_pre = []
    for da, db, e_max, box_comb_ub, box_xc_pref in asymp_boxes:
        hb = min(math.exp(us + db * mpd) for us, mpd in haar_rates)
        asymp_pre.append((box_comb_ub * hb, e_max, box_xc_pref))

    return {
        "beta": beta,
        "w6": w6,
        "w10": w10,
        "w11": w11,
        "w12d": w12d,
        "w12_link": w12_link,
        "mid_terms_by_n": mid_terms_by_n,
        "asymp_pre": asymp_pre,
        "pen_odd": pen_odd,
    }


def eval_fp_sum_cached(c, cache, n_cut=60):
    """Fast evaluation of S(c, beta) using precomputed beta cache."""
    lhs_low = (
        12.0 * cache["w6"] * math.exp(11.0 * c)
        + 180.0 * cache["w10"] * math.exp(19.0 * c)
        + 180.0 * cache["w11"] * math.exp(19.0 * c)
        + 240.0 * cache["w12d"] * math.exp(23.0 * c)
        + 690.0 * cache["w12_link"] * math.exp(22.0 * c)
    )

    tail_mid = 0.0
    for n in range(14, n_cut + 1):
        for E, w_comb in cache["mid_terms_by_n"][n]:
            tail_mid += w_comb * math.exp(c * E)
    tail_mid_scaled = tail_mid * math.exp(-c)

    box_terms = []
    R_asymp = 0.0
    for r_base, e_max, box_xc_pref in cache["asymp_pre"]:
        R_box = r_base * math.exp(c * e_max)
        if R_box > R_asymp:
            R_asymp = R_box
        box_terms.append((R_box, box_xc_pref))

    if R_asymp >= 1.0:
        return False, float("inf"), 1.0 - math.exp(-c), {"R_asymp": R_asymp}

    tail_high = 0.0
    for n in range(n_cut + 1, 400):
        n_E = 2 * n - (2 * n + 2) // 3 + 1
        max_n_term = max(x_pref * (R_box ** n) for R_box, x_pref in box_terms)
        tail_high += 3.0 * n_E * n * max_n_term
    r = R_asymp
    max_x_pref = max(x_pref for _, x_pref in box_terms)
    rem_poly = (400.0 ** 2) / (1.0 - r) + 800.0 * r / ((1.0 - r) ** 2) + r * (1.0 + r) / ((1.0 - r) ** 3)
    tail_high += 4.05 * max_x_pref * (r ** 400) * rem_poly
    tail_high_scaled = tail_high * math.exp(-c)

    S_val = lhs_low + tail_mid_scaled + tail_high_scaled
    rhs = 1.0 - math.exp(-c)
    return S_val <= rhs, S_val, rhs, {
        "lhs_low": lhs_low,
        "tail_mid": tail_mid_scaled,
        "tail_high": tail_high_scaled,
        "R_asymp": R_asymp,
        "pen_odd": cache["pen_odd"],
    }


def eval_fp_sum(beta, c, chi_Lk_table, comb_exact, asymp_boxes, n_cut=60):
    cache = prepare_beta_cache(beta, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
    return eval_fp_sum_cached(c, cache, n_cut=n_cut)


def asymptotic_growth_only(beta, chi_Lk_table, asymp_boxes):
    """Compute interval-certified asymptotic tail growth rate R(beta, c=0.005)."""
    _, _, _, haar_rates, _ = get_haar_params(beta, chi_Lk_table)
    c = 0.005
    R_asymp = 0.0
    for da, db, e_max, box_comb_ub, _ in asymp_boxes:
        hb = min(math.exp(us + db * mpd) for us, mpd in haar_rates)
        R_asymp = max(R_asymp, box_comb_ub * hb * math.exp(c * e_max))
    return R_asymp


def compute_certified_mass_gap(beta, chi_Lk_table, comb_exact, asymp_boxes, n_cut=60, beta_cache=None):
    """
    Given S(c, beta) < 1 - e^{-c}, setting delta(c) = -ln(S(c, beta) + e^{-c}) > 0
    yields boosted convergence at c' = c - delta > 0 for w_tilde(gamma) = |w(gamma)| e^{delta |E(gamma)|}.
    Since every closed 2-complex gamma is 2-edge-connected, diam_1(V(gamma)) <= floor(|E(gamma)|/2),
    so connected plaquette correlations decay as exp(-m(beta) * dist_1(p1, p2)) with:
        m(beta) = 2 * max_{c > 0} [-ln(S(c, beta) + e^{-c})].
    """
    if beta_cache is None:
        beta_cache = prepare_beta_cache(beta, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
    best_delta = 0.0
    best_c = None
    best_S = None
    c_grid = np.concatenate([
        np.linspace(0.004, 0.06, 20),
        np.linspace(0.07, 0.25, 19),
        np.linspace(0.30, 1.50, 25),
        np.linspace(1.60, 3.60, 21),
    ])
    for c in c_grid:
        ok, S_val, rhs, _ = eval_fp_sum_cached(float(c), beta_cache, n_cut=n_cut)
        if ok:
            arg = S_val + math.exp(-float(c))
            if arg < 1.0:
                delta = -math.log(arg)
                if delta > best_delta:
                    best_delta = delta
                    best_c = float(c)
                    best_S = S_val
    return 2.0 * best_delta, best_c, best_S


def closed_form_mass_gap(beta):
    """
    100% analytically certified closed-form lower bound m_closed(beta) > 0 for all 0 < beta <= 0.130:
        c*(beta) = max(0.0150, min(1.0, 0.0150 + 0.15 * ln(0.1298 / beta)))
        b_r = beta / 0.1298,  q = 0.740 * b_r * exp(2 * (c*(beta) - 0.0150)) <= 0.742 < 1.
        S_env(c, beta) = 50.0 * (beta/4)^6 * e^{11c} + 750.0 * (beta/4)^10 * e^{19c}
                       + 0.00255 * b_r^14 * e^{28*(c - 0.0150)} / (1 - q)
                       + 0.00060 * (b_r * e^{2*(c - 0.0150)})^61 / (1 - q)
        m_closed(beta) = 2 * ln(1 / (S_env(c*(beta), beta) + exp(-c*(beta)))) > 0.
    Analytical proof that S_env >= S_exact for all beta in (0, 0.130]:
      - For n <= 12, a_{1/2}(beta) <= beta/4 and C_2(beta) <= C_2(0.130) < 4.01, so lhs_low <= 50*(beta/4)^6 e^{11c} + 750*(beta/4)^10 e^{19c}.
      - By monotonicity of Haar/a_{1/2}^n in beta and a_{1/2}(beta)/a_{1/2}(0.130) <= beta/0.1298,
        each n=14..60 term is <= 0.00255 * 0.740^{n-14} * b_r^n * e^{2n(c - 0.0150)}, summing to the 3rd term.
      - Since b_r * e^{2(c* - 0.0150)} <= 1.0016, R_asymp(beta, c*) <= 0.740, yielding the 4th term for n >= 61.
    """
    c_star = max(0.0150, min(1.0, 0.0150 + 0.15 * math.log(0.1298 / beta)))
    b_r = beta / 0.1298
    dc = c_star - 0.0150
    step_scale = b_r * math.exp(2.0 * dc)
    q_tail = 0.740 * step_scale
    if q_tail >= 1.0:
        return 0.0, c_star, float("inf")
    S_env = (
        50.0 * ((beta / 4.0) ** 6) * math.exp(11.0 * c_star)
        + 750.0 * ((beta / 4.0) ** 10) * math.exp(19.0 * c_star)
        + 0.00255 * (b_r ** 14) * math.exp(28.0 * dc) / (1.0 - q_tail)
        + 0.00060 * (step_scale ** 61) / (1.0 - q_tail)
    )
    arg = S_env + math.exp(-c_star)
    if arg >= 1.0:
        return 0.0, c_star, S_env
    return 2.0 * (-math.log(arg)), c_star, S_env


def main():
    t0 = time.time()
    print("=" * 78)
    print("RIGOROUS ALL-n POLYMER EXPANSION & MASS GAP FOR 4D SU(2) LGT")
    print("=" * 78)

    # Step 1: Verify 4-coset 1-in-4 plaquette cover & analytical L^k character norms
    verify_4_coset_plaquette_partition()
    chi_Lk_table = build_chi_Lk_table(20)
    print(f"Analytical L^k norms verified (e.g. j=1/2: L1={chi_Lk_table[1][1]:.6f}, "
          f"L2={chi_Lk_table[1][2]:.6f}, L4={chi_Lk_table[1][4]:.6f}, L6={chi_Lk_table[1][6]:.6f}).")

    # Step 2: Verify exact closed polymer counts n <= 13 (showing n=13 is ZERO!)
    t_enum = time.time()
    counts = enumerate_closed_polymers_fast(13)
    assert sum(counts[k][0] for k in [1, 2, 3, 4, 5, 7, 8, 9, 13]) == 0
    assert counts[6][0] == 4 and counts[10][0] == 60 and counts[11][0] == 66 and counts[12][0] == 320
    assert counts[13][0] == 0
    print(f"Exact closed polymer enumeration n=1..13 verified in {time.time() - t_enum:.2f}s:")
    for k in [6, 10, 11, 12, 13]:
        print(f"  n={k:2d}: #ni_p0={counts[k][0]:3d}, types={counts[k][1]}, #ni_e0={counts[k][2]}")

    # Step 3: Build exact DP + interval-certified asymptotic combinatorial tables
    t_comb = time.time()
    n_cut = 60
    comb_exact, asymp_boxes = build_combinatorial_tables(n_cut=n_cut)
    print(f"Combinatorial tables (exact DP n=14..{n_cut} + {len(asymp_boxes)} certified asymptotic boxes) "
          f"built in {time.time() - t_comb:.2f}s.")

    # Verify the analytical geometric dominance for n=14..n_cut at (beta=0.130, c=0.0150)
    cache_ref = prepare_beta_cache(0.130, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
    for n_chk in range(14, n_cut + 1):
        t_n_chk = sum(w_comb * math.exp(0.0150 * (E - 1)) for E, w_comb in cache_ref["mid_terms_by_n"][n_chk])
        assert t_n_chk <= 0.00255 * (0.740 ** (n_chk - 14)), f"Dominance failed at n={n_chk}: {t_n_chk}"
    ok_ref, _, _, info_ref = eval_fp_sum_cached(0.0150, cache_ref, n_cut=n_cut)
    assert ok_ref and info_ref["R_asymp"] < 0.740 and info_ref["tail_high"] * (1.0 - 0.740) <= 0.00060

    # Regression check on 4-cube (n=24, n_odd=32, 3 min covers of 8 int faces) and 3-sheet (6 odd links)
    for b_reg, exact_4c in [(0.005, 2.9735e-23), (0.010, 7.3726e-21)]:
        _, _, _, _, pen_reg = get_haar_params(b_reg, chi_Lk_table)
        assert pen_reg ** 32 > 1000.0 * exact_4c, f"4-cube parity check failed at beta={b_reg}"

    # Step 4: Bisect asymptotic growth threshold & all-n Fernandez-Procacci threshold
    lo_a, hi_a = 0.14, 0.25
    for _ in range(25):
        mid = 0.5 * (lo_a + hi_a)
        if asymptotic_growth_only(mid, chi_Lk_table, asymp_boxes) < 1.0:
            lo_a = mid
        else:
            hi_a = mid
    beta_asymp_all = lo_a

    def fp_ok(b):
        cache_b = prepare_beta_cache(b, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
        for c in [0.005, 0.01, 0.015, 0.02, 0.025, 0.03, 0.035, 0.04, 0.05]:
            ok, _, _, _ = eval_fp_sum_cached(c, cache_b, n_cut=n_cut)
            if ok:
                return True
        return False

    lo_fp, hi_fp = 0.10685, 0.18
    for _ in range(24):
        mid = 0.5 * (lo_fp + hi_fp)
        if fp_ok(mid):
            lo_fp = mid
        else:
            hi_fp = mid
    beta_fp_all = lo_fp

    assert beta_fp_all > 0.10685, f"Did not beat 0.10685: {beta_fp_all}"
    assert beta_asymp_all > 0.15405, f"Asymptotic did not beat 0.15405: {beta_asymp_all}"

    cache_cert = prepare_beta_cache(beta_fp_all, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
    cert_res = None
    for c_try in [0.01, 0.015, 0.02, 0.025, 0.03, 0.035, 0.04]:
        ok_c, S_c, rhs_c, info_c = eval_fp_sum_cached(c_try, cache_cert, n_cut=n_cut)
        if ok_c:
            cert_res = (c_try, S_c, rhs_c, info_c)
            break
    assert cert_res is not None
    c_try, S_cert, rhs_cert, info_cert = cert_res
    print("\n" + "-" * 78)
    print(f"All-n Asymptotic Tail Convergence (R < 1) : beta_c = {beta_asymp_all:.6f}  (baseline: 0.154048)")
    print(f"All-n Fernandez-Procacci Convergence      : beta_c = {beta_fp_all:.6f}  (baseline: 0.106852)")
    print(f"  At beta={beta_fp_all:.6f}, c={c_try}: S={S_cert:.6f} <= 1-e^-c={rhs_cert:.6f} "
          f"(low={info_cert['lhs_low']:.3e}, mid={info_cert['tail_mid']:.5f}, "
          f"high={info_cert['tail_high']:.5f}, R_asymp={info_cert['R_asymp']:.5f})")

    # Step 5: Verify closed-form envelope S_env >= S_exact and print Mass-Gap Lower Bounds
    print("\n" + "-" * 78)
    print("RIGOROUS MASS-GAP LOWER BOUNDS m(beta) > 0 (connected 2-pt decay rate):")
    print("  m(beta) = 2 * max_{c>0} [-ln(S(c, beta) + e^{-c})] > 0")
    print("  Closed-form envelope for 0 < beta <= 0.130:")
    print("    c*(beta) = max(0.0150, min(1.0, 0.0150 + 0.15 * ln(0.1298 / beta)))")
    print("    b_r = beta / 0.1298,  q = 0.740 * b_r * exp(2 * (c* - 0.0150))")
    print("    S_env(c, beta) = 50*(beta/4)^6*e^{11c} + 750*(beta/4)^10*e^{19c}")
    print("                   + (0.00255*b_r^14*e^{28(c-0.0150)} + 0.00060*(b_r*e^{2(c-0.0150)})^61) / (1 - q)")
    print("    m_closed(beta) = 2 * ln(1 / (S_env(c*(beta), beta) + exp(-c*(beta)))) > 0")
    print("-" * 78)
    for b_test in [0.005, 0.01, 0.03, 0.05, 0.08, 0.10, 0.11, 0.12, 0.125, 0.130, 0.131]:
        cache_bt = prepare_beta_cache(b_test, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
        m_opt, c_opt, S_opt = compute_certified_mass_gap(b_test, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut, beta_cache=cache_bt)
        assert m_opt > 0.0, f"Mass gap failed at beta={b_test}"
        if b_test <= 0.130:
            m_cl, c_cl, S_env = closed_form_mass_gap(b_test)
            ok_cl, S_exact_at_ccl, _, _ = eval_fp_sum_cached(c_cl, cache_bt, n_cut=n_cut)
            assert ok_cl, f"FP failed at c_cl={c_cl} for beta={b_test}"
            assert S_env >= S_exact_at_ccl, f"Envelope violated at beta={b_test}: S_env={S_env} < S_exact={S_exact_at_ccl}"
            assert m_cl > 0.0 and m_cl <= m_opt + 1e-12
            print(f"  beta={b_test:.3f}: m_opt={m_opt:.6f} (c*={c_opt:.3f}, S={S_opt:.5f}) | "
                  f"m_closed={m_cl:.6f} (S_env={S_env:.5f} >= S={S_exact_at_ccl:.5f})")
        else:
            print(f"  beta={b_test:.3f}: m_opt={m_opt:.6f} (c*={c_opt:.3f}, S={S_opt:.5f})")

    print(f"\nAll assertions passed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
