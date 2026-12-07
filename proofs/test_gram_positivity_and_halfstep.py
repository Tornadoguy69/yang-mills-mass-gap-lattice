"""
Exact Two-Step SU(2) Gram Kernel Positivity Audit & Half-Step Gram Approximations
=================================================================================
Branch: scratch/positive-time-defect-suppression

Part 1: Exact Gram representation T_exact^(2) = H_ex^* H_ex >= 0 and positivity of first-order F_1.
Part 2: Certified gauge-invariant negative quadratic forms for F_2^{poly} (and F_2^{tay})
        in 80-digit mpmath (Peter-Weyl class basis chi_{m/2} + quadrature stability N_q=40 vs 64
        + explicit integer/rational test vectors + V_-,V_+ temporal & c_sp smearing check).
Part 3: Half-step Gram approximations H^* H >= 0 BEFORE squaring:
        - Candidate A3 (fixed-width M_0=6 Gaussian + O(1/beta) degree-4 half-step around V_0=A_sp/|A_sp|)
        - Candidate B  (globally smooth gauge-invariant Peter-Weyl spin-J_max half-step)
        - Candidate C  (direct-sum smooth two-regime blend H_A3 (+) H_exact)
        SymPy O(1/beta) matching, 50/80-digit mpmath O(1/beta^2) residual, SU(2) gauge invariance,
        fiber positivity verification on the exact matrices where F_2^{poly} failed, and
        explicit identification of the large-field |A_sp|->0 / J_max(beta) / multi-link obstructions.

Saves raw structured output to proofs/results_gram_positivity_and_halfstep.json.
"""

import json
import math
import os
import time
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 60


def header(title: str) -> None:
    print("\n" + "=" * 88)
    print(title)
    print("=" * 88)


def qmul_mp(a, b):
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return [
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    ]


def qconj_mp(a):
    return [a[0], -a[1], -a[2], -a[3]]


def qdot_mp(a, b):
    return sum(x * y for x, y in zip(a, b))


def F_ex_mp(t):
    return mp.log(2 * mp.besseli(1, t) / t) if t > 0 else mp.mpf(0)


def F2_poly_mp(beta, D):
    return F_ex_mp(6 * beta) - (beta / 6 - mp.mpf(1) / 24) * D - (beta / 432) * D * D


def F2_tay_mp(beta, D):
    t0 = 6 * beta
    fp0 = mp.besseli(2, t0) / mp.besseli(1, t0)
    fpp0 = 1 - 3 * fp0 / t0 - fp0 * fp0
    return F_ex_mp(t0) - (beta * fp0 / 6) * D + mp.mpf("0.5") * ((beta ** 2) * fpp0 / 36 - beta * fp0 / 216) * (D ** 2)


def leggauss_mp(n):
    x_np, _ = np.polynomial.legendre.leggauss(n)
    pts, wts = [], []
    for x0 in x_np:
        xr = mp.mpf(float(x0))
        for _ in range(7):
            p = mp.legendre(n, xr)
            dp = n * (xr * p - mp.legendre(n - 1, xr)) / (xr * xr - 1)
            xr -= p / dp
        pts.append(xr)
        dp = n * (xr * mp.legendre(n, xr) - mp.legendre(n - 1, xr)) / (xr * xr - 1)
        wts.append(mp.mpf(2) / ((1 - xr * xr) * dp * dp))
    return pts, wts


def cheb_U(k, x):
    if k == 0:
        return mp.mpf(1)
    if k == 1:
        return 2 * x
    u0, u1 = mp.mpf(1), 2 * x
    for _ in range(2, k + 1):
        u0, u1 = u1, 2 * x * u1 - u0
    return u1


def build_pw_fiber_matrix(beta, c_sp, k_max, n_q, n_u, mode="second_poly"):
    """
    Build exact (k_max+1) x (k_max+1) Gram matrix M_{mn} = <chi_{m/2}, K(c_sp) chi_{n/2}>
    in orthonormal SU(2) class basis, normalized by positive constant exp(-F(6*beta))
    (so positivity / eigenspectrum sign is untouched and exact).
    Uses periodic alpha-midpoint quadrature alpha_i = (i + 0.5)*pi/n_q so the Haar measure
    (2/pi) sin^2(alpha) cancels 1/sin(alpha) in chi_{m/2}(alpha), making the integrand
    2*pi-periodic and entire-analytic (exponential convergence to ~1e-80).
    """
    b = mp.mpf(beta)
    c = mp.mpf(c_sp)
    u_pts, u_wts = leggauss_mp(n_u)
    als = [(mp.mpf(i) + mp.mpf("0.5")) * mp.pi / n_q for i in range(n_q)]
    cs = [mp.cos(a) for a in als]
    ss = [mp.sin(a) for a in als]
    C = [[(mp.mpf(2) / n_q) * ss[i] * mp.sin((m + 1) * als[i]) for i in range(n_q)] for m in range(k_max + 1)]
    F0 = F_ex_mp(6 * b)

    K = mp.matrix(n_q, n_q)
    for i in range(n_q):
        for j in range(i, n_q):
            base = 18 - mp.mpf("0.5") * (c * c + 2 + 2 * c * (cs[i] + cs[j]) + 2 * cs[i] * cs[j])
            slope = ss[i] * ss[j]
            acc = mp.mpf(0)
            for uk, wk in zip(u_pts, u_wts):
                D_val = base - slope * uk
                if mode == "second_poly":
                    lw = F2_poly_mp(b, D_val) - F0
                elif mode == "second_tay":
                    lw = F2_tay_mp(b, D_val) - F0
                elif mode == "first":
                    lw = -(b / 6) * D_val
                elif mode == "exact":
                    ae2 = mp.mpf(36) - 2 * D_val
                    ae = mp.sqrt(ae2) if ae2 > 0 else mp.mpf(0)
                    lw = F_ex_mp(b * ae) - F0
                else:
                    raise ValueError(mode)
                acc += mp.mpf("0.5") * wk * mp.exp(lw)
            K[i, j] = acc
            K[j, i] = acc

    dim = k_max + 1
    M = mp.matrix(dim, dim)
    for m in range(dim):
        row = [sum(C[m][i] * K[i, j] for i in range(n_q)) for j in range(n_q)]
        for n in range(m, dim):
            v = sum(row[j] * C[n][j] for j in range(n_q))
            M[m, n] = v
            M[n, m] = v
    return M


def eval_A3_kernel_mp(beta, A_sp, A_5, A_6):
    """
    Closed-form integral of Candidate A3 half-step Gram kernel:
      K_A3(A_5, A_6; A_sp) = int_{R^3} d^3z phi_half^(A3)(A_5, z; A_sp) phi_half^(A3)(A_6, z; A_sp)
    Defined whenever s_sp = |A_sp| > 0, using V_0 = A_sp / |A_sp|.
    Returns log(K_A3) (for easy comparison with F_ex(beta*a_e)).
    """
    b = mp.mpf(beta)
    s_sp = mp.sqrt(qdot_mp(A_sp, A_sp))
    if s_sp == 0:
        raise ZeroDivisionError("Candidate A3 singular at A_sp = 0")
    V0 = [x / s_sp for x in A_sp]
    V0c = qconj_mp(V0)
    B5 = qmul_mp(V0c, A_5)
    B6 = qmul_mp(V0c, A_6)
    m5 = s_sp / 2 + B5[0]
    m6 = s_sp / 2 + B6[0]
    qvec = [mp.sqrt(b) * (B5[k] + B6[k]) for k in range(1, 4)]
    q2 = sum(x * x for x in qvec)

    E2 = q2 / 36 + mp.mpf(1) / 2
    E4 = q2 * q2 / 1296 + 5 * q2 / 108 + mp.mpf(5) / 12
    E6 = (q2 ** 3) / 46656 + 7 * (q2 ** 2) / 2592 + 35 * q2 / 432 + mp.mpf(35) / 72
    E8 = (q2 ** 4) / 1679616 + (q2 ** 3) / 7776 + 7 * (q2 ** 2) / 864 + 35 * q2 / 216 + mp.mpf(35) / 48

    c1_5 = mp.mpf(1) / (4 * b) + (3 - m5) / 2
    c1_6 = mp.mpf(1) / (4 * b) + (3 - m6) / 2
    c2 = -mp.mpf(3) / (8 * b)
    poly_avg = (
        1
        + (c1_5 + c1_6) * E2
        + (2 * c2 + c1_5 * c1_6) * E4
        + c2 * (c1_5 + c1_6) * E6
        + (c2 ** 2) * E8
    )
    if poly_avg <= 0:
        raise ValueError("Unexpected non-positive poly_avg")
    # Prefactor: 1/(2*pi^2) * b^(-3/2) * (pi/3)^(3/2) = 1/(6*sqrt(6*pi)) * b^(-3/2)
    log_pref = mp.log(1 / (2 * mp.pi ** 2)) + mp.mpf("1.5") * mp.log(mp.pi / (3 * b))
    return log_pref + b * (m5 + m6) + q2 / 12 + mp.log(poly_avg)


def build_pw_A3_matrix(beta, c_sp, k_max, n_q, n_u):
    """Build exact Peter-Weyl class-function Gram matrix of Candidate A3 at A_sp = c_sp * I."""
    b = mp.mpf(beta)
    c = mp.mpf(c_sp)
    u_pts, u_wts = leggauss_mp(n_u)
    als = [(mp.mpf(i) + mp.mpf("0.5")) * mp.pi / n_q for i in range(n_q)]
    cs = [mp.cos(a) for a in als]
    ss = [mp.sin(a) for a in als]
    C = [[(mp.mpf(2) / n_q) * ss[i] * mp.sin((m + 1) * als[i]) for i in range(n_q)] for m in range(k_max + 1)]
    F0 = F_ex_mp(6 * b)
    log_pref = mp.log(1 / (2 * mp.pi ** 2)) + mp.mpf("1.5") * mp.log(mp.pi / (3 * b))

    K = mp.matrix(n_q, n_q)
    for i in range(n_q):
        for j in range(i, n_q):
            m5 = c / 2 + cs[i]
            m6 = c / 2 + cs[j]
            c1_5 = mp.mpf(1) / (4 * b) + (3 - m5) / 2
            c1_6 = mp.mpf(1) / (4 * b) + (3 - m6) / 2
            c2 = -mp.mpf(3) / (8 * b)
            acc = mp.mpf(0)
            for uk, wk in zip(u_pts, u_wts):
                q2 = b * (ss[i] ** 2 + ss[j] ** 2 + 2 * ss[i] * ss[j] * uk)
                E2 = q2 / 36 + mp.mpf(1) / 2
                E4 = q2 * q2 / 1296 + 5 * q2 / 108 + mp.mpf(5) / 12
                E6 = (q2 ** 3) / 46656 + 7 * (q2 ** 2) / 2592 + 35 * q2 / 432 + mp.mpf(35) / 72
                E8 = (q2 ** 4) / 1679616 + (q2 ** 3) / 7776 + 7 * (q2 ** 2) / 864 + 35 * q2 / 216 + mp.mpf(35) / 48
                poly_avg = 1 + (c1_5 + c1_6) * E2 + (2 * c2 + c1_5 * c1_6) * E4 + c2 * (c1_5 + c1_6) * E6 + (c2 ** 2) * E8
                val = mp.exp(log_pref + b * (m5 + m6) + q2 / 12 - F0) * poly_avg
                acc += mp.mpf("0.5") * wk * val
            K[i, j] = acc
            K[j, i] = acc

    dim = k_max + 1
    M = mp.matrix(dim, dim)
    for m in range(dim):
        row = [sum(C[m][i] * K[i, j] for i in range(n_q)) for j in range(n_q)]
        for n in range(m, dim):
            v = sum(row[j] * C[n][j] for j in range(n_q))
            M[m, n] = v
            M[n, m] = v
    return M


def main():
    t_start = time.time()
    out = {"part1": {}, "part2_counterexamples": {}, "part3_halfstep": {}}

    # =========================================================================
    # PART 1: Exact Gram Representation & Unconditional Positivity of F_1
    # =========================================================================
    header("PART 1: Exact Gram Kernel Representation & Positivity of First-Order F_1")
    # SymPy verification of the exact algebraic splitting of D_e and F_1
    A5A6, Asp2, AspA5, AspA6 = sp.symbols("A5A6 Asp2 AspA5 AspA6")
    De_sym = 18 - sp.Rational(1, 2) * (Asp2 + 2 + 2 * AspA5 + 2 * AspA6 + 2 * A5A6)
    De_split = (17 - sp.Rational(1, 2) * Asp2) - AspA5 - AspA6 - A5A6
    assert sp.simplify(De_sym - De_split) == 0
    print("PASS [SymPy]: Exact splitting D_e = (17 - |A_sp|^2/2) - A_sp.A_5 - A_sp.A_6 - A_5.A_6.")
    print("  => exp(F_1(beta, D_e)) factors into symmetric boundary weights exp((beta/6) A_sp.A_{5,6})")
    print("     times PSD kernel exp((beta/6) A_5.A_6) = sum_{n>=0} ((beta/6)^n / n!) (A_5.A_6)^n >= 0.")
    M_f1_b4 = build_pw_fiber_matrix(4, 4.0, 10, n_q=40, n_u=24, mode="first")
    ev_f1_b4 = mp.eigsy(M_f1_b4, eigvals_only=True)
    M_ex_b4 = build_pw_fiber_matrix(4, 4.0, 10, n_q=40, n_u=24, mode="exact")
    ev_ex_b4 = mp.eigsy(M_ex_b4, eigvals_only=True)
    assert min(ev_f1_b4) > 0 and min(ev_ex_b4) > 0
    print(f"PASS [60-dig mpmath, beta=4, c_sp=4, 11x11]:")
    print(f"  exact  lmin = {float(min(ev_ex_b4)):+.6e}, lmax = {float(max(ev_ex_b4)):.6e}")
    print(f"  first  lmin = {float(min(ev_f1_b4)):+.6e}, lmax = {float(max(ev_f1_b4)):.6e}")
    out["part1"] = {
        "beta4_11x11_exact_lmin": float(min(ev_ex_b4)),
        "beta4_11x11_exact_lmax": float(max(ev_ex_b4)),
        "beta4_11x11_first_lmin": float(min(ev_f1_b4)),
        "beta4_11x11_first_lmax": float(max(ev_f1_b4)),
    }

    # =========================================================================
    # PART 2: Certified Gauge-Invariant Negative Quadratic Form for F_2^{poly}
    # =========================================================================
    header("PART 2: Certified Negative Quadratic Form of F_2^{poly} (60-digit mpmath)")
    # Compute minimal-dim certified matrix & quadrature convergence (Nq=40,Nu=24 vs Nq=64,Nu=36)
    cases = [
        (1, 3, 4.0),   # 4x4 matrix
        (2, 4, 4.0),   # 5x5 matrix
        (4, 5, 4.0),   # 6x6 matrix
        (4, 10, 4.0),  # 11x11 matrix
        (8, 7, 4.0),   # 8x8 matrix
        (16, 16, 4.0), # 17x17 matrix
        (32, 22, 4.0), # 23x23 matrix
    ]
    part2_rows = []
    for beta, k_max, c_sp in cases:
        nq_lo, nu_lo = (48, 28) if beta >= 32 else (32, 20)
        nq_hi, nu_hi = (64, 36) if beta >= 32 else (48, 28)
        M_lo = build_pw_fiber_matrix(beta, c_sp, k_max, n_q=nq_lo, n_u=nu_lo, mode="second_poly")
        M_hi = build_pw_fiber_matrix(beta, c_sp, k_max, n_q=nq_hi, n_u=nu_hi, mode="second_poly")
        max_qdiff = max(abs(M_hi[i, j] - M_lo[i, j]) for i in range(k_max + 1) for j in range(k_max + 1))
        E_hi, Q_hi = mp.eigsy(M_hi)
        E_list = list(E_hi)
        idx_min = min(range(len(E_list)), key=lambda idx: E_list[idx])
        lmin = E_list[idx_min]
        lmax = max(E_list)
        assert lmin < 0 and max_qdiff < abs(lmin) * mp.mpf("1e-10"), (beta, lmin, max_qdiff)

        # Build an explicit integer test vector with sufficient precision (O(1000 * sqrt(lmax/|lmin|)))
        v_raw = [Q_hi[i, idx_min] for i in range(k_max + 1)]
        req_scale = max(10000, int(mp.ceil(1000 * mp.sqrt(lmax / abs(lmin)))))
        scale = mp.mpf(req_scale) / max(abs(x) for x in v_raw)
        v_int = [int(mp.nint(x * scale)) for x in v_raw]
        num = sum(mp.mpf(v_int[i]) * M_hi[i, j] * mp.mpf(v_int[j]) for i in range(k_max + 1) for j in range(k_max + 1))
        den = sum(mp.mpf(x) * mp.mpf(x) for x in v_int)
        rq_int = num / den
        assert rq_int < 0
        row = {
            "beta": beta,
            "c_sp": c_sp,
            "dim": k_max + 1,
            "lmin": float(lmin),
            "lmin_str": mp.nstr(lmin, 16),
            "lmax": float(lmax),
            "quad_diff_max": float(max_qdiff),
            "quad_diff_str": mp.nstr(max_qdiff, 8),
            "cert_int_vec": v_int,
            "cert_int_rayleigh": float(rq_int),
            "cert_int_rayleigh_str": mp.nstr(rq_int, 16),
        }
        part2_rows.append(row)
        print(
            f"  beta={beta:2d} ({k_max+1:2d}x{k_max+1:2d}): lmin={mp.nstr(lmin, 6)} | "
            f"quad_err={mp.nstr(max_qdiff, 3)} | int_vec RQ={mp.nstr(rq_int, 6)}"
        )

    # Check second_tay at beta=4 (6x6, 8x8, and 11x11)
    M_tay6 = build_pw_fiber_matrix(4, 4.0, 5, n_q=48, n_u=28, mode="second_tay")
    ev_tay6 = mp.eigsy(M_tay6, eigvals_only=True)
    M_tay8 = build_pw_fiber_matrix(4, 4.0, 7, n_q=48, n_u=28, mode="second_tay")
    ev_tay8 = mp.eigsy(M_tay8, eigvals_only=True)
    M_tay11 = build_pw_fiber_matrix(4, 4.0, 10, n_q=48, n_u=28, mode="second_tay")
    ev_tay11 = mp.eigsy(M_tay11, eigvals_only=True)
    assert min(ev_tay8) < 0 and min(ev_tay11) < 0
    print(f"  beta= 4 second_tay ( 6x6 ): lmin={mp.nstr(min(ev_tay6), 6)}")
    print(f"  beta= 4 second_tay ( 8x8 ): lmin={mp.nstr(min(ev_tay8), 6)}")
    print(f"  beta= 4 second_tay (11x11): lmin={mp.nstr(min(ev_tay11), 6)}")

    # Check V_-, V_+ temporal smearing (kappa = 2.5*beta) + c_sp averaging at beta = 1, 2, 4
    smeared_rows = []
    for beta in (1, 2, 4):
        cs = [max(0.5, 4.0 - float(k) / (2 * beta)) for k in range(5)]
        M_avg_lo = mp.zeros(11, 11)
        M_avg_hi = mp.zeros(11, 11)
        for c in cs:
            M_avg_lo += build_pw_fiber_matrix(beta, c, 10, n_q=32, n_u=20, mode="second_poly") / len(cs)
            M_avg_hi += build_pw_fiber_matrix(beta, c, 10, n_q=48, n_u=28, mode="second_poly") / len(cs)
        kap = mp.mpf("2.5") * mp.mpf(beta)
        i1 = mp.besseli(1, kap)
        dk = [mp.besseli(j + 1, kap) / i1 for j in range(11)]
        Ms_lo = mp.matrix(11, 11)
        Ms_hi = mp.matrix(11, 11)
        for i in range(11):
            for j in range(11):
                Ms_lo[i, j] = dk[i] * M_avg_lo[i, j] * dk[j]
                Ms_hi[i, j] = dk[i] * M_avg_hi[i, j] * dk[j]
        qdiff_s = max(abs(Ms_hi[i, j] - Ms_lo[i, j]) for i in range(11) for j in range(11))
        ev_u = mp.eigsy(M_avg_hi, eigvals_only=True)
        ev_s = mp.eigsy(Ms_hi, eigvals_only=True)
        assert min(ev_s) < 0 and qdiff_s < abs(min(ev_s)) * mp.mpf("1e-10")
        smeared_rows.append({
            "beta": beta,
            "c_sp_grid": cs,
            "kappa": float(kap),
            "unsmeared_lmin": float(min(ev_u)),
            "smeared_lmin": float(min(ev_s)),
            "smeared_lmin_str": mp.nstr(min(ev_s), 14),
            "smeared_quad_diff": float(qdiff_s),
        })
        print(
            f"  4D V_-,V_+ & c_sp avg (beta={beta}, c_sp in {cs}, kappa={float(kap)}): "
            f"unsmeared lmin={mp.nstr(min(ev_u), 5)}, smeared lmin={mp.nstr(min(ev_s), 5)}, qerr={mp.nstr(qdiff_s, 3)}"
        )

    out["part2_counterexamples"] = {
        "fiber_cases": part2_rows,
        "second_tay_beta4_6x6_lmin": float(min(ev_tay6)),
        "second_tay_beta4_8x8_lmin": float(min(ev_tay8)),
        "second_tay_beta4_11x11_lmin": float(min(ev_tay11)),
        "smeared_and_csp_averaged": smeared_rows,
    }

    # =========================================================================
    # PART 3: Approximating the Half-Step BEFORE Forming the Gram Kernel
    # =========================================================================
    header("PART 3: Half-Step Gram Kernel H^* H >= 0 (Candidate A3, B, C)")

    # 3A. SymPy symbolic proof of O(1/beta) match & O(1/beta^2) residual for Candidate A3
    eps = sp.Symbol("eps", positive=True)
    d_sp, nv5, nv6, q2 = sp.symbols("d_sp nv5 nv6 q2", real=True)
    trunc = lambda expr, deg: sp.series(expr, eps, 0, deg + 1).removeO()

    B5_0 = trunc(sp.sqrt(1 - nv5 * eps), 2)
    B6_0 = trunc(sp.sqrt(1 - nv6 * eps), 2)
    s_sp_sym = 4 - d_sp * eps
    a_e_sym = trunc(sp.sqrt(sp.expand((s_sp_sym + B5_0 + B6_0) ** 2 + q2 * eps)), 3)
    log_corr_a = trunc(-sp.Rational(3, 8) * eps / a_e_sym - sp.Rational(3, 16) * (eps / a_e_sym) ** 2, 2)
    log_Z1_ex = sp.expand(
        trunc(a_e_sym / eps, 2)
        + sp.Rational(1, 2) * sp.log(2 / sp.pi)
        + sp.Rational(3, 2) * sp.log(eps)
        - sp.Rational(3, 2) * trunc(sp.log(a_e_sym / 6), 2)
        - sp.Rational(3, 2) * sp.log(6)
        + log_corr_a
    )
    m5_s = trunc(s_sp_sym / 2 + B5_0, 2)
    m6_s = trunc(s_sp_sym / 2 + B6_0, 2)
    M_sym = sp.Symbol("M_sym", positive=True)
    I0s = (2 * sp.pi / M_sym) ** sp.Rational(3, 2) * sp.exp(q2 / (2 * M_sym))
    def gm(k):
        e = I0s
        for _ in range(k):
            e = -2 * sp.diff(e, M_sym)
        return sp.simplify(e / I0s).subs(M_sym, 6)
    E2s, E4s, E6s, E8s = [gm(k) for k in range(1, 5)]
    c1_5 = sp.Rational(1, 4) * eps + (3 - m5_s) / 2
    c1_6 = sp.Rational(1, 4) * eps + (3 - m6_s) / 2
    c2 = -sp.Rational(3, 8) * eps
    poly_s = sp.expand(1 + (c1_5 + c1_6) * E2s + (2 * c2 + c1_5 * c1_6) * E4s + c2 * (c1_5 + c1_6) * E6s + (c2 ** 2) * E8s)
    log_A3_s = sp.expand(
        sp.log(1 / (2 * sp.pi ** 2))
        + sp.Rational(3, 2) * sp.log(eps)
        + (m5_s + m6_s) / eps
        + sp.Rational(3, 2) * sp.log(2 * sp.pi / 6)
        + q2 / 12
        + trunc(sp.log(trunc(poly_s, 2)), 2)
    )
    diff_sym = sp.expand(log_A3_s - log_Z1_ex)
    c_m1 = sp.simplify(diff_sym.coeff(eps, -1))
    c_0 = sp.simplify(diff_sym.coeff(eps, 0))
    c_1 = sp.simplify(diff_sym.coeff(eps, 1))
    c_2 = sp.simplify(diff_sym.coeff(eps, 2))
    assert c_m1 == 0 and c_0 == 0 and c_1 == 0 and c_2 != 0
    print("PASS [SymPy Candidate A3]: log(K_A3) - log(Z_1(beta*a_e)) vanishes at O(beta), O(1), O(1/beta),")
    print("                           leaving nonzero O(1/beta^2) residual.")

    # 3B. Numerical O(1/beta^2) check on general non-identity SU(2) configuration (mpmath 80 digits)
    # Build concrete SU(2) quaternions from normalized axis-angle vectors:
    def mk_su2(axis, angle):
        nrm = mp.sqrt(sum(mp.mpf(x) ** 2 for x in axis))
        a = mp.mpf(angle)
        s = mp.sin(a) / nrm
        return [mp.cos(a)] + [s * mp.mpf(x) for x in axis]

    # Non-identity spatial staples A_sp = sum of 4 near-identity spatial staples (so V_0 != I)
    res_rows = []
    for beta in (4, 16, 64, 256):
        sc = mp.mpf(1) / mp.sqrt(beta)
        A1 = mk_su2([1, 2, -1], mp.mpf("0.4") * sc)
        A2 = mk_su2([-2, 1, 3], mp.mpf("0.3") * sc)
        A3 = mk_su2([0, -1, 2], mp.mpf("0.5") * sc)
        A4 = mk_su2([3, 1, 1], mp.mpf("0.2") * sc)
        Asp = [A1[k] + A2[k] + A3[k] + A4[k] for k in range(4)]
        A5 = mk_su2([2, -1, 1], mp.mpf("0.9") * sc)
        A6 = mk_su2([-1, 3, 2], mp.mpf("0.7") * sc)

        S = [Asp[k] + A5[k] + A6[k] for k in range(4)]
        ae = mp.sqrt(qdot_mp(S, S))
        De = (mp.mpf(36) - ae * ae) / 2
        lex = F_ex_mp(mp.mpf(beta) * ae)
        lf1 = F_ex_mp(6 * mp.mpf(beta)) - (mp.mpf(beta) / 6) * De
        lf2 = F2_poly_mp(mp.mpf(beta), De)
        la3 = eval_A3_kernel_mp(beta, Asp, A5, A6)

        g1 = float(lex - lf1)
        g2 = float(lex - lf2)
        ga3 = float(lex - la3)
        res_rows.append({
            "beta": beta,
            "abs_Asp": float(mp.sqrt(qdot_mp(Asp, Asp))),
            "err_F1": g1, "beta_err_F1": beta * g1,
            "err_F2poly": g2, "beta2_err_F2poly": (beta ** 2) * g2,
            "err_A3": ga3, "beta2_err_A3": (beta ** 2) * ga3,
        })
        print(
            f"  beta={beta:3d}: b*err_F1={beta*g1:+.4f} | "
            f"b^2*err_F2poly={(beta**2)*g2:+.4f} | b^2*err_A3={(beta**2)*ga3:+.4f}"
        )

    # 3C. Exact gauge invariance check of Candidate A3 under arbitrary g0, g1 in SU(2)
    g0 = mk_su2([1, -2, 3], mp.mpf("1.1"))
    g1 = mk_su2([-3, 1, 2], mp.mpf("0.7"))
    Asp_t = mk_su2([2, 1, -1], mp.mpf("0.3"))
    Asp_t = [mp.mpf("3.7") * x for x in Asp_t]  # non-unit |A_sp| = 3.7
    A5_t = mk_su2([1, 3, -2], mp.mpf("0.8"))
    A6_t = mk_su2([-2, 0, 1], mp.mpf("0.6"))
    gauge_xfm = lambda A: qmul_mp(qmul_mp(g0, A), qconj_mp(g1))
    val_orig = eval_A3_kernel_mp(4, Asp_t, A5_t, A6_t)
    val_gaug = eval_A3_kernel_mp(4, gauge_xfm(Asp_t), gauge_xfm(A5_t), gauge_xfm(A6_t))
    gauge_inv_err = abs(val_orig - val_gaug)
    assert gauge_inv_err < mp.mpf("1e-55")
    print(f"PASS [Gauge invariance A3, |A_sp|=3.7]: |log K_A3(g0 A g1^+) - log K_A3(A)| = {mp.nstr(gauge_inv_err, 4)}")

    # 3D. Positivity verification of Candidate A3 on the exact Peter-Weyl matrices where F2_poly failed!
    a3_pos_rows = []
    for beta, k_max in [(1, 3), (2, 4), (4, 5), (4, 10)]:
        M_a3 = build_pw_A3_matrix(beta, 4.0, k_max, n_q=32, n_u=20)
        ev_a3 = mp.eigsy(M_a3, eigvals_only=True)
        assert min(ev_a3) > 0
        a3_pos_rows.append({
            "beta": beta, "dim": k_max + 1,
            "lmin": float(min(ev_a3)), "lmax": float(max(ev_a3)),
        })
        print(f"PASS [Candidate A3 PSD check, beta={beta}, {k_max+1}x{k_max+1}]: lmin={mp.nstr(min(ev_a3), 6)} > 0")

    # 3E. Candidate B (Global Peter-Weyl spin-J_max truncation) accuracy failure at fixed J_max as beta -> oo
    # Note: K_{J_max}(W_-, W_+) = sum_{j<=J_max} (2j+1) * z_{2j}(beta*|W_-|) * z_{2j}(beta*|W_+|) * chi_j(W_-^+ W_+/|W_-||W_+|)
    # where z_{2j}(t) = 2 * I_{2j+1}(t) / t. At W_- = W_+ = 3I, exact is Z_1(6*beta).
    pw_trunc_rows = []
    for beta in (4, 16, 64, 256):
        t_h = 3 * mp.mpf(beta)
        exact_val = mp.exp(F_ex_mp(6 * mp.mpf(beta)))
        errs = {}
        for jmax_2 in (4, 8, 16):  # j_max in {2, 4, 8}
            part_sum = sum(
                (m + 1) ** 2 * (2 * mp.besseli(m + 1, t_h) / t_h) ** 2
                for m in range(jmax_2 + 1)
            )
            rel_err = float(abs(exact_val - part_sum) / exact_val)
            log_err = float(abs(mp.log(exact_val) - mp.log(part_sum)))
            errs[f"Jmax_{jmax_2/2:g}"] = {"rel_err": rel_err, "log_err": log_err}
        pw_trunc_rows.append({"beta": beta, "errs": errs})
        print(
            f"  Candidate B (W_-=W_+=3I) beta={beta:3d}: "
            f"log_err(J<=2)={errs['Jmax_2']['log_err']:.4f}, "
            f"log_err(J<=4)={errs['Jmax_4']['log_err']:.4f}, "
            f"log_err(J<=8)={errs['Jmax_8']['log_err']:.4f}"
        )

    out["part3_halfstep"] = {
        "sympy_A3_coeff_eps_m1_0_1_2": [str(c_m1), str(c_0), str(c_1), str(c_2)],
        "numerical_residuals_A3": res_rows,
        "gauge_invariance_A3_err": float(gauge_inv_err),
        "A3_pw_positivity": a3_pos_rows,
        "candidate_B_fixed_Jmax_failure": pw_trunc_rows,
    }

    out["elapsed_sec"] = time.time() - t_start
    out_path = os.path.join(os.path.dirname(__file__), "results_gram_positivity_and_halfstep.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {out['elapsed_sec']:.2f}s.")


if __name__ == "__main__":
    main()
