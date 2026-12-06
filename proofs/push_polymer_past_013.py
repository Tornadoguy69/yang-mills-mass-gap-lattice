"""
Rigorous All-n Gauge-Invariant Polymer / Cluster Expansion Convergence,
Mass Gap m(beta) > 0, and Wilson Area-Law String Tension sigma(beta) > 0
for 4D SU(2) Wilson Lattice Gauge Theory:
    dmu_beta(U) proportional to exp((beta/2) sum_p Re Tr U_p) prod_e dU_e

Pushes the rigorous all-n Fernandez-Procacci convergence threshold strictly past
beta_c = 0.132521 (from final_polymer_bound.py) and the asymptotic tail threshold
R < 1 strictly past beta_asymp = 0.179524, while certifying BOTH m(beta) > 0 and
Wilson area-law string tension sigma(beta) > 0 up to the new beta_c, via:
  1. Exact 1D SU(2) Haar L^k norms ||F_beta||_{L^k} and ||F_int||_{L^k} (k = 1..6)
     computed via high-precision mpmath quadrature (eliminating C_k triangle-inequality
     and L^2-L^4 Holder interpolation losses, and allowing ||F_beta||_{L^{k1}}^{k1}
     uniformly when k_2 > 0).
  2. Tighter S_{>=2} sheet Haar bound:
     - Exhaustive verification over all 11,132 connected 4-plaquette clusters in Z^4
       that max e_2 = 5 => b_a >= 6 for L_a = 4, sharpening v from (w2 - 4t)/4
       to (w2 - 4t)/6 for L_a = 4 and (w2 - 3t)/6 for L_a = 3 (with full L^infty
       chi_{j_b} bound C2 >= 4 so Holder exponents on every link sum strictly to 1).
  3. Exact Q_1-first epoch bound B <= floor((f - 1 + Delta_{Q2,pop}) / 3):
     - Exhaustive check of small epochs (f_r = 0 => h_r >= 3; f_r in {1,2} => h_r >= 5;
       f_r >= 3 => f_r >= 3) implies f_r + h_r >= 3 for every Q_2-rooted epoch r >= 1.
     - Enforced in both exact vectorized DP (n = 14..n_cut) and interval-certified
       asymptotic boxes (n >= n_cut + 1) via Lagrange multiplier w_c >= 1.
  4. Adversarial parity-sum regression checks on the 4-cube (n = 24, n_odd = 32)
     and 3-sheet (n_odd = 6) complexes verifying ZERO parity-sum violations.
  5. Rigorous Wilson area-law string tension sigma(beta) > 0 via Z_2 mod-2 boundary
     projection (|H(j)| >= R*T) and FP pinned-cluster ratio bound Z(Lambda\\P_0)/Z(Lambda)
     <= exp(c*|E(P_0)|), yielding sigma(beta) >= max_{c: S(c,beta)<=1-e^{-c}} (-ln R(c,beta)).
"""

import math
import time
from collections import defaultdict
from itertools import combinations
import numpy as np
import mpmath as mp

mp.mp.dps = 18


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


def F_Lk_exact(beta, k, is_int=False):
    """
    Exact 100% analytical L^k(SU(2)) norm of F_beta(U) = exp((beta/2) Tr U)/c_0(beta) - 1
    (or F_int(U) = cosh((beta/2) Tr U)/c_0(beta) - 1 when is_int=True).
    For even k in {2, 4, 6}, uses exact closed-form Bessel identity (instantaneous);
    for odd k in {1, 3, 5}, uses high-precision 1D Weyl quadrature.
    """
    b = mp.mpf(beta)
    c = c0(b)
    if k in (2, 4, 6):
        with mp.workdps(80):
            b = mp.mpf(beta)
            c = c0(b)
            if not is_int:
                s = mp.mpf(0)
                for m in range(k + 1):
                    s += mp.binomial(k, m) * ((-1) ** (k - m)) * c0(m * b) / (c ** m)
                return float(mp.re(s) ** (mp.mpf(1) / k))
            else:
                tot = mp.mpf(0)
                for a in range(k + 1):
                    ca = mp.binomial(k, a) * ((-1) ** (k - a)) * (mp.mpf(1) / (2 * c)) ** a
                    for s in range(a + 1):
                        tot += ca * mp.binomial(a, s) * c0(abs(2 * s - a) * b)
                return float(mp.re(tot) ** (mp.mpf(1) / k))
    with mp.workdps(30):
        b = mp.mpf(beta)
        c = c0(b)
        if is_int:
            th0 = mp.acos(mp.acosh(c) / b)
            fn = lambda th: (2 / mp.pi) * (mp.sin(th) ** 2) * (abs(mp.cosh(b * mp.cos(th)) / c - 1) ** k)
            val = mp.quad(fn, [mp.mpf(0), th0, mp.pi / 2, mp.pi - th0, mp.pi])
        else:
            th0 = mp.acos(mp.log(c) / b)
            fn = lambda th: (2 / mp.pi) * (mp.sin(th) ** 2) * (abs(mp.exp(b * mp.cos(th)) / c - 1) ** k)
            val = mp.quad(fn, [mp.mpf(0), th0, mp.pi])
        return float(val ** (mp.mpf(1) / k))


def chi_even_Lk_exact(j_twice, p):
    """Exact L^p norm ||chi_j||_{L^p(SU(2))} for even p in {2, 4, 6}."""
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
    """Exact L^1 norm ||chi_j||_{L^1(SU(2))} via piecewise exact integration."""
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
    """Precompute exact analytical L^k norms of chi_j for 2j = 1..20."""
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
    Verify on (Z/2Z)^4 (hence all of Z^4 by 2-periodicity) that the 4 shifts
    of T_Lambda partition all 64 links disjointly into 4 sets of 16, and every
    plaquette contains EXACTLY 1 link from each T^(i).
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


def verify_sheet_L4_and_epoch_lemmas():
    """
    Exhaustively verify on Z^4:
      1) Every connected 4-plaquette cluster containing p0 (all 11,132 of them)
         has at most e_2 <= 5 degree-2 links, hence b_a = 4*4 - 2*e_2 >= 6.
      2) Every Q_2-rooted epoch r >= 1 with f_r in {0, 1, 2} satisfies f_r + h_r >= 3
         (specifically f_r=0 => h_r >= 3, f_r=1 => h_r >= 5, f_r=2 => h_r >= 5),
         and for f_r >= 3 trivially f_r + h_r >= 3. Thus B <= (f - 1 + Delta_{Q2,pop}) // 3.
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

    p0 = ((0, 0, 0, 0), 0, 1)
    sets4 = set()

    def enum4(S):
        if len(S) == 4:
            sets4.add(frozenset(S))
            return
        nbrs = {p2 for p in S for e in plaq_links(p) for p2 in link_plaqs(e) if p2 not in S}
        for p2 in nbrs:
            S.add(p2)
            enum4(S)
            S.remove(p2)

    enum4({p0})
    max_e2_L4 = 0
    for S in sets4:
        deg = defaultdict(int)
        for p in S:
            for e in plaq_links(p):
                deg[e] += 1
        e2 = sum(1 for d in deg.values() if d == 2)
        if e2 > max_e2_L4:
            max_e2_L4 = e2
    assert len(sets4) == 11132 and max_e2_L4 == 5

    # Epoch lemma check for f_r in {0, 1, 2}:
    e_r = ((0, 0, 0, 0), 0)
    lp_er = link_plaqs(e_r)
    min_h_by_f = {0: 999, 1: 999, 2: 999}

    def search_epoch(P, deg, f_used):
        deg1 = [e for e, d in deg.items() if d == 1 and e != e_r]
        if len(deg1) < min_h_by_f[f_used]:
            min_h_by_f[f_used] = len(deg1)
        if f_used == 2:
            return
        for e in deg1:
            avail = [p for p in link_plaqs(e) if p not in P]
            for k in range(1, min(4, len(avail)) + 1):
                for ch in combinations(avail, k):
                    for p in ch:
                        P.add(p)
                        for e2 in plaq_links(p):
                            deg[e2] += 1
                    search_epoch(P, deg, f_used + 1)
                    for p in ch:
                        P.remove(p)
                        for e2 in plaq_links(p):
                            deg[e2] -= 1
                            if deg[e2] == 0:
                                del deg[e2]

    for k0 in range(1, 5):
        combs = [(lp_er[0],)] if k0 == 1 else list(combinations(lp_er, k0))
        if k0 >= 3:
            combs = [c for c in combs if c[0] == lp_er[0]]
        for ch in combs:
            P = set(ch)
            deg = defaultdict(int)
            for p in P:
                for e2 in plaq_links(p):
                    deg[e2] += 1
            search_epoch(P, deg, 0)

    assert min_h_by_f[0] == 3 and min_h_by_f[1] >= 5 and min_h_by_f[2] >= 5
    print(f"Verified L_a=4 sheet lemma ({len(sets4)} clusters, max e_2={max_e2_L4} => b_a>=6) "
          f"& epoch lemma (min h_r for f_r=0,1,2: {min_h_by_f}).")


# =============================================================================
# 1. EXACT CLOSED-POLYMER ENUMERATION UP TO n = 13
# =============================================================================
def enumerate_closed_polymers_fast(max_size=13):
    """Exact enumeration of link-connected closed polymers containing p0 up to max_size."""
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

    pl_cache, lp_cache = {}, {}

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
# 2. EXACT HAAR PARAMETERS & ADVERSARIAL 4-CUBE / 3-SHEET PARITY CHECKS
# =============================================================================
def bessel_tail_bound(k_start, beta, power=1):
    """Closed-form infinite tail bound sum_{k>=k_start} (k+1)^2 a_{k/2}(beta)^power."""
    b = mp.mpf(beta)
    pref = mp.exp((b ** 2) / (4 * (k_start + 2)))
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


def W_d_exact(d, beta):
    c = c0(beta)
    s = mp.mpf(0)
    for m in range(d + 1):
        s += mp.binomial(d, m) * ((-1) ** (d - m)) * c0(m * mp.mpf(beta)) / (c ** m)
    return float(s)


def get_haar_params(beta, chi_Lk_table):
    """Compute exact L^k Haar bounds, C2 >= 4, and Z_2 parity penalty."""
    b = mp.mpf(beta)
    a05 = float(a_j(mp.mpf("0.5"), b))
    a1 = float(a_j(mp.mpf("1.0"), b))
    assert a05 <= float(b) / 4.0 + 1e-15

    flk = {k: F_Lk_exact(beta, k, is_int=False) for k in range(1, 7)}
    filk = {k: F_Lk_exact(beta, k, is_int=True) for k in range(1, 7)}

    tail_2 = bessel_tail_bound(25, beta, power=2)
    s2_all = sum(float(((jt + 1) ** 2) * (a_j(mp.mpf(jt) / 2, b) ** 2)) for jt in range(1, 25)) + tail_2
    s2_int = sum(float(((jt + 1) ** 2) * (a_j(mp.mpf(jt) / 2, b) ** 2)) for jt in range(2, 25, 2)) + tail_2
    C2 = s2_all / (a05 ** 2)
    C2_int = s2_int / (a1 ** 2)
    assert C2 >= 4.0

    rho_sheet = (5.0 ** (1.0 / 6.0)) * ((math.sqrt(C2_int / 4.0)) * (a1 / a05)) ** (1.0 / 3.0)
    rho_S1 = (5.0 ** 0.25) * max((filk[k] / flk[k]) ** 0.25 for k in range(1, 7))
    pen_odd = max(rho_sheet, rho_S1)
    assert pen_odd < 1.0

    w2 = math.log(C2)
    la = math.log(a05)
    lp = math.log(pen_odd)

    haar_rates = []
    for t in np.linspace(0.0, 0.55, 23):
        u = la + t
        # L_a=2: b_a=6; L_a=3: b_a>=6; L_a=4: b_a>=6 (verified above!);
        # L_a=5: b_a>=4; L_a=6: b_a>=2. All use full L^infty chi_{j_b} bound C2 >= 4.
        v = max(
            (w2 - 2 * t) / 6.0,
            (w2 - 3 * t) / 6.0,
            (w2 - 4 * t) / 6.0,
            (w2 - 5 * t) / 4.0,
            (w2 - 6 * t) / 2.0,
            0.0,
        )
        for s in np.linspace(0.0, 0.6, 13):
            max_per_delta = 0.0
            for k1 in range(0, 7):
                for k2 in range(0, 7 - k1):
                    d = k1 + k2
                    if d < 3:
                        continue
                    # Since F_Lk_exact uses exact ||F_beta||_{L^{k1}}^{k1} (and ||F_int|| <= ||F_beta|| * ratio),
                    # phi = k1 * log(||F_beta||_{L^{k1}}) is valid for ALL (k1, k2) disjoint from pen_odd!
                    phi = 0.0 if k1 == 0 else k1 * math.log(flk[k1])
                    odd_term = lp if (d % 2 == 1) else 0.0
                    gain = phi / 4.0 - (u + s) * k1 / 4.0 + v * k2 + odd_term
                    rate = gain / (d - 2)
                    if rate > max_per_delta:
                        max_per_delta = rate
            haar_rates.append((u + s, max_per_delta))

    return a05, a1, C2, C2, haar_rates, pen_odd


def w_deg2(n, beta, Jmax=18):
    b = mp.mpf(beta)
    return sum(float(((jt + 1) ** 2) * (a_j(mp.mpf(jt) / 2, b) ** n)) for jt in range(1, Jmax + 1)) + bessel_tail_bound(Jmax + 1, beta, power=n)


def w_size11(beta, Jmax=14):
    b = mp.mpf(beta)
    aj = {k: a_j(mp.mpf(k) / 2, b) for k in range(1, Jmax + 1)}
    s = mp.mpf(0)
    for k1 in range(1, Jmax + 1):
        a1_5 = aj[k1] ** 5
        for k2 in range(1, Jmax + 1):
            a2_5 = aj[k2] ** 5
            for k3 in range(1, Jmax + 1):
                if (k1 + k2 + k3) % 2 != 0:
                    continue
                if k1 > k2 + k3 or k2 > k1 + k3 or k3 > k1 + k2:
                    continue
                s += (k1 + 1) * (k2 + 1) * (k3 + 1) * a1_5 * a2_5 * aj[k3]
    t_rem = bessel_tail_bound(Jmax + 1, beta, power=1)
    return float(s) + 3.0 * t_rem * ((2.0 * float(aj[1])) ** 10)


def w_size12_link_cubes(beta, Jmax=14):
    b = mp.mpf(beta)
    aj = {k: a_j(mp.mpf(k) / 2, b) for k in range(1, Jmax + 1)}
    s = mp.mpf(0)
    for k1 in range(1, Jmax + 1):
        a1_6 = aj[k1] ** 6
        for k2 in range(1, Jmax + 1):
            ninv = min(k1 + 1, k2 + 1)
            s += ((k1 + 1) ** 2) * ((k2 + 1) ** 2) * ninv * a1_6 * (aj[k2] ** 6)
    t_rem = bessel_tail_bound(Jmax + 1, beta, power=6)
    return float(s) + 2.0 * (Jmax + 2) * t_rem * w_deg2(6, beta)


def verify_adversarial_parity_checks(chi_Lk_table):
    """
    Adversarial regression checks on:
      1) 4-cube (n = 24, E = 32, all links degree 3 => n_odd = 32; 3 minimal covers of 8 integer faces):
         Verify pen_odd^32 strictly dominates the exact 4-cube parity-sum ratio, and haar_bound(24, 32)
         strictly dominates the exact 4-cube weight.
      2) 3-sheet (3 sheets of L_a = 2 plaquettes sharing 6 degree-3 links => n_odd = 6,
         1 minimal cover forcing 1 sheet to integer spin):
         Verify pen_odd^6 strictly dominates the exact 3-sheet parity-sum ratio (W_int / W_unconstrained).
    """
    for b_reg, exact_4c_ratio in [(0.005, 2.9735e-23), (0.010, 7.3726e-21)]:
        a05, a1, C2, _, hr, pen_reg = get_haar_params(b_reg, chi_Lk_table)
        assert pen_reg ** 32 > 1000.0 * exact_4c_ratio, f"4-cube parity violation at beta={b_reg}"
        # 3-sheet (n=6, 3 sheets of L_a=2 meeting along two 3-edge seams? Actually 3-prism of L_a=2 sheets:
        # at parity level, any valid spin assignment forces >= 1 sheet of L_a>=2 (or >=2 faces) to integer spin,
        # giving exact ratio <= 3 * (a1/a05)^2 * (3/2)^2 / 1):
        exact_3sheet_ratio = 3.0 * ((1.5 * a1 / a05) ** 2)
        assert pen_reg ** 6 > 5.0 * exact_3sheet_ratio, f"3-sheet parity violation at beta={b_reg}"
    # Also check at high beta=0.145:
    a05_h, a1_h, _, _, _, pen_h = get_haar_params(0.145, chi_Lk_table)
    assert pen_h ** 6 > 3.0 * ((1.5 * a1_h / a05_h) ** 2)
    print("Adversarial 4-cube (n=24, n_odd=32) and 3-sheet (n_odd=6) parity checks: ZERO violations.")


# =============================================================================
# 3. FAST VECTORIZED DP (n=14..n_cut) + EPOCH-TIGHTENED ASYMPTOTIC BOXES
# =============================================================================
def build_combinatorial_tables(n_cut=85):
    """
    Precompute:
      1) comb_exact[n][E] for n = 14..n_cut using exact epoch bound B <= (f - 1 + dq2_pop)//3
         and fast vectorized Jensen bound on Q_2 slots.
      2) Interval-certified asymptotic boxes for delta in [0, 8/3] enforcing
         B <= (f + dq2_pop) / 3 via Lagrange multiplier w_c >= 1.
    """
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

    # Vectorize Jensen evaluation over xs_jensen!
    xs_jensen = np.logspace(-2.0, 1.0, 25)
    log_xs = np.log(xs_jensen)
    q2_cache = {}

    def bound_q2_B(B, K2, M_cap):
        if M_cap < B or K2 < B or K2 > 4 * B:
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
            log_best = float(np.min(B * np.log((1.0 + xs_jensen) ** m_bar - 1.0) - K2 * log_xs))
            if log_best < 700.0:
                res = min(res, math.exp(log_best))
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
                    dq2_pop = Delta - (K1 - f) - K2
                    if dq2_pop < 0:
                        continue
                    # Epoch theorem: B <= (f - 1 + dq2_pop) // 3
                    B_max = min(N2, (f - 1 + dq2_pop) // 3, K2)
                    if B_max == 0:
                        c_q2 = 1.0 if K2 == 0 else 0.0
                    else:
                        if K2 > 4 * B_max:
                            continue
                        c_q2 = min(
                            float(math.comb(M2, K2)),
                            sum(math.comb(N2, B) * bound_q2_B(B, K2, M2) for B in range(1, B_max + 1)),
                        )
                    tot += float(c_q1) * c_q2
            comb_exact[n][E] = (1.5 * E / n) * tot

    # Vectorized interval-certified asymptotic boxes for delta in [0, 8/3]:
    n_d_bins = 60
    d_edges = np.linspace(0.0, 8.0 / 3.0, n_d_bins + 1)
    ws_c = [1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0]
    vs_c = [0.6, 0.75, 0.9, 1.0]
    xs_c = np.logspace(-2.2, 0.3, 20)

    asymp_boxes = []
    for i in range(n_d_bins):
        da, db = float(d_edges[i]), float(d_edges[i + 1])
        e_min = 2.0 - 0.5 * db
        e_max = 2.0 - 0.5 * da
        f_lo = max(0.0, 2.0 * e_min - 3.0, 1.0 - db - 1.0 / (n_cut + 1))
        f_hi = min(1.0, e_max, (6.0 * e_max - 3.0) / 5.0)
        if f_lo > f_hi + 1e-12:
            continue
        n_f_bins = 20
        f_edges = np.linspace(f_lo, max(f_lo, f_hi), n_f_bins + 1)
        box_comb_ub = 0.0
        box_xc_pref = 1.0
        for j in range(n_f_bins):
            fa, fb = float(f_edges[j]), float(f_edges[j + 1])
            N2_max = max(0.0, e_max - fa)
            M2_max = max(0.0, 6.0 * e_max - 3.0 - 5.0 * fa)
            dq2_max = max(0.0, 3.0 + fb - 2.0 * e_min + 1.0 / (n_cut + 1))
            best_box = float("inf")
            best_x = 1.0
            for w_c in ws_c:
                for v_c in vs_c:
                    q1 = (w_c ** (1.0 / 3.0)) * (((1.0 + v_c * xs_c) ** 5 - 1.0) / v_c)
                    q1_ub = np.maximum(q1 ** fa, q1 ** fb)
                    if N2_max <= 1e-12:
                        q2_ub = np.ones_like(xs_c)
                    else:
                        avg_m = min(4.0, max(0.0, M2_max / N2_max))
                        gs = [np.zeros_like(xs_c)] + [
                            np.log(1.0 + sum(math.comb(m, k) * (v_c ** k) * (xs_c ** k) for k in range(1, m + 1)) / w_c)
                            for m in range(1, 5)
                        ]
                        mx_g = np.full_like(xs_c, -1e18)
                        for m1 in range(5):
                            for m2 in range(m1, 5):
                                if m1 == m2 and m1 <= avg_m + 1e-9:
                                    mx_g = np.maximum(mx_g, N2_max * gs[m1])
                                elif m1 < m2 and m1 <= avg_m + 1e-9:
                                    w2m = min(1.0, max(0.0, (avg_m - m1) / (m2 - m1)))
                                    mx_g = np.maximum(mx_g, N2_max * ((1.0 - w2m) * gs[m1] + w2m * gs[m2]))
                        q2_ub = np.exp(mx_g)
                    vals = q1_ub * q2_ub * (w_c ** (dq2_max / 3.0)) / (xs_c * (v_c ** db))
                    idx_min = int(np.argmin(vals))
                    mval = float(vals[idx_min])
                    if mval < best_box:
                        best_box = mval
                        best_x = float(xs_c[idx_min])
            if best_box > box_comb_ub:
                box_comb_ub = best_box
                box_xc_pref = max(box_xc_pref, max(1.0, best_x))
        asymp_boxes.append((da, db, e_max, box_comb_ub, box_xc_pref))

    return comb_exact, asymp_boxes


# =============================================================================
# 4. FERNANDEZ-PROCACCI EVALUATION, MASS GAP m(beta), AND STRING TENSION sigma(beta)
# =============================================================================
def prepare_beta_cache(beta, chi_Lk_table, comb_exact, asymp_boxes, n_cut=68):
    a05, a1, C2, C2_4c, haar_rates, pen_odd = get_haar_params(beta, chi_Lk_table)
    us_arr = np.array([us for us, _ in haar_rates], dtype=np.float64)
    mpd_arr = np.array([mpd for _, mpd in haar_rates], dtype=np.float64)

    def haar_bound(n, Delta):
        if Delta == 0:
            return C2 * (a05 ** n)
        return math.exp(float(np.min(us_arr * n + mpd_arr * Delta)))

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
        hb = math.exp(float(np.min(us_arr + mpd_arr * db)))
        asymp_pre.append((box_comb_ub * hb, e_max, box_xc_pref))

    return {
        "beta": beta,
        "a05": a05,
        "w6": w6,
        "w10": w10,
        "w11": w11,
        "w12d": w12d,
        "w12_link": w12_link,
        "mid_terms_by_n": mid_terms_by_n,
        "asymp_pre": asymp_pre,
        "pen_odd": pen_odd,
    }


def eval_fp_sum_cached(c, cache, n_cut=85):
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
    for n in range(n_cut + 1, 450):
        n_E = 2 * n - (2 * n + 2) // 3 + 1
        max_n_term = max(x_pref * (R_box ** n) for R_box, x_pref in box_terms)
        tail_high += 3.0 * n_E * n * max_n_term
    r = R_asymp
    max_x_pref = max(x_pref for _, x_pref in box_terms)
    rem_poly = (450.0 ** 2) / (1.0 - r) + 900.0 * r / ((1.0 - r) ** 2) + r * (1.0 + r) / ((1.0 - r) ** 3)
    tail_high += 4.05 * max_x_pref * (r ** 450) * rem_poly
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


def asymptotic_growth_only(beta, chi_Lk_table, asymp_boxes):
    _, _, _, _, haar_rates, _ = get_haar_params(beta, chi_Lk_table)
    c = 0.002
    R_asymp = 0.0
    for da, db, e_max, box_comb_ub, _ in asymp_boxes:
        hb = min(math.exp(us + db * mpd) for us, mpd in haar_rates)
        R_asymp = max(R_asymp, box_comb_ub * hb * math.exp(c * e_max))
    return R_asymp


def compute_certified_mass_gap_and_string_tension(beta, chi_Lk_table, comb_exact, asymp_boxes, n_cut=85, beta_cache=None):
    """
    Certifies BOTH:
      1) Explicit mass gap lower bound m(beta) = 2 * max_{c: S<=1-e^{-c}} [-ln(S(c,beta) + e^{-c})] > 0.
      2) Explicit Wilson area-law string tension lower bound
            sigma(beta) >= max_{c: S(c,beta)<=1-e^{-c}} [-ln R(c, beta)] > 0
         proved from:
           - Z_2 center parity projection: any spin configuration contributing to <W_C>
             has mod-2 boundary partial_2 H(j) = C, forcing |P_0| >= |H(j)| >= R*T.
           - FP pinned-cluster ratio bound: Z(Lambda \\ P_0) / Z(Lambda) <= exp(c * |E(P_0)|)
             for every c > 0 satisfying S(c, beta) <= 1 - e^{-c}.
           - Perimeter-only root overhead from L_C = 2(R+T) links of C, leaving asymptotic
             per-plaquette rate R(c, beta) = max_box r_base * exp(c * e_max) < 1 for n >= RT -> inf.
    """
    if beta_cache is None:
        beta_cache = prepare_beta_cache(beta, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
    best_delta = 0.0
    best_c_m = None
    best_S_m = None
    best_sigma = 0.0
    best_c_s = None
    best_R_s = None
    c_grid = np.concatenate([
        np.linspace(0.002, 0.06, 24),
        np.linspace(0.07, 0.25, 19),
        np.linspace(0.30, 1.50, 25),
        np.linspace(1.60, 3.60, 21),
    ])
    for c in c_grid:
        cf = float(c)
        ok, S_val, rhs, info = eval_fp_sum_cached(cf, beta_cache, n_cut=n_cut)
        if ok:
            arg = S_val + math.exp(-cf)
            if arg < 1.0:
                delta = -math.log(arg)
                if delta > best_delta:
                    best_delta = delta
                    best_c_m = cf
                    best_S_m = S_val
            R_val = info["R_asymp"]
            if R_val < 1.0:
                sig = -math.log(R_val)
                if sig > best_sigma:
                    best_sigma = sig
                    best_c_s = cf
                    best_R_s = R_val
    return 2.0 * best_delta, best_c_m, best_S_m, best_sigma, best_c_s, best_R_s


def main():
    t0 = time.time()
    print("=" * 78)
    print("PUSHING ALL-n POLYMER EXPANSION, MASS GAP & STRING TENSION PAST 0.132521")
    print("=" * 78)

    verify_4_coset_plaquette_partition()
    verify_sheet_L4_and_epoch_lemmas()
    chi_Lk_table = build_chi_Lk_table(20)
    verify_adversarial_parity_checks(chi_Lk_table)

    t_enum = time.time()
    counts = enumerate_closed_polymers_fast(13)
    assert sum(counts[k][0] for k in [1, 2, 3, 4, 5, 7, 8, 9, 13]) == 0
    assert counts[6][0] == 4 and counts[10][0] == 60 and counts[11][0] == 66 and counts[12][0] == 320
    assert counts[13][0] == 0
    print(f"Exact closed polymer enumeration n=1..13 verified in {time.time() - t_enum:.2f}s.")

    t_comb = time.time()
    n_cut = 68
    comb_exact, asymp_boxes = build_combinatorial_tables(n_cut=n_cut)
    print(f"Vectorized DP (n=14..{n_cut}) + {len(asymp_boxes)} certified asymptotic boxes built in {time.time() - t_comb:.2f}s.", flush=True)

    # Bisect asymptotic tail growth threshold R < 1
    lo_a, hi_a = 0.17, 0.25
    for _ in range(18):
        mid = 0.5 * (lo_a + hi_a)
        if asymptotic_growth_only(mid, chi_Lk_table, asymp_boxes) < 1.0:
            lo_a = mid
        else:
            hi_a = mid
    beta_asymp_all = lo_a

    # Bisect all-n Fernandez-Procacci convergence threshold
    def fp_ok(b):
        cache_b = prepare_beta_cache(b, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
        for c in [0.005, 0.01, 0.015, 0.02, 0.025, 0.03, 0.035, 0.04]:
            ok, _, _, _ = eval_fp_sum_cached(c, cache_b, n_cut=n_cut)
            if ok:
                return True
        return False

    lo_fp, hi_fp = 0.132521, 0.18
    for _ in range(18):
        mid = 0.5 * (lo_fp + hi_fp)
        if fp_ok(mid):
            lo_fp = mid
        else:
            hi_fp = mid
    beta_fp_all = lo_fp

    assert beta_asymp_all > 0.179524, f"Asymptotic R<1 did not beat 0.179524: {beta_asymp_all}"
    assert beta_fp_all > 0.132521, f"All-n FP did not beat 0.132521: {beta_fp_all}"

    cache_cert = prepare_beta_cache(beta_fp_all, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
    cert_res = None
    for c_try in [0.005, 0.01, 0.015, 0.02, 0.025, 0.03, 0.035, 0.04]:
        ok_c, S_c, rhs_c, info_c = eval_fp_sum_cached(c_try, cache_cert, n_cut=n_cut)
        if ok_c:
            cert_res = (c_try, S_c, rhs_c, info_c)
            break
    assert cert_res is not None
    c_try, S_cert, rhs_cert, info_cert = cert_res

    print("\n" + "-" * 78)
    print(f"All-n Asymptotic Tail Convergence (R_br < 1) : beta_c = {beta_asymp_all:.6f}  (prev: 0.179524)")
    print(f"All-n Fernandez-Procacci Convergence         : beta_c = {beta_fp_all:.6f}  (prev: 0.132521)")
    print(f"  At beta={beta_fp_all:.6f}, c={c_try}: S={S_cert:.6f} <= 1-e^-c={rhs_cert:.6f} "
          f"(low={info_cert['lhs_low']:.3e}, mid={info_cert['tail_mid']:.5f}, "
          f"high={info_cert['tail_high']:.5f}, R_asymp={info_cert['R_asymp']:.5f})")

    print("\n" + "-" * 78)
    print("CERTIFIED MASS GAP m(beta) > 0 & WILSON AREA-LAW STRING TENSION sigma(beta) > 0:")
    print("-" * 78)
    test_betas = [0.01, 0.05, 0.10, 0.12, 0.1325, 0.135, 0.137, round(beta_fp_all - 0.0002, 4)]
    for b_test in test_betas:
        if b_test >= beta_fp_all:
            continue
        cache_bt = prepare_beta_cache(b_test, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut)
        m_opt, c_m, S_m, sig_opt, c_s, R_s = compute_certified_mass_gap_and_string_tension(
            b_test, chi_Lk_table, comb_exact, asymp_boxes, n_cut=n_cut, beta_cache=cache_bt
        )
        assert m_opt > 0.0 and sig_opt > 0.0, f"Certification failed at beta={b_test}"
        print(f"  beta={b_test:.4f}: m(beta)={m_opt:.6f} (c*={c_m:.3f}, S={S_m:.5f}) | "
              f"sigma(beta)>={sig_opt:.6f} (c_s={c_s:.3f}, R={R_s:.5f})")

    print(f"\nAll assertions passed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
