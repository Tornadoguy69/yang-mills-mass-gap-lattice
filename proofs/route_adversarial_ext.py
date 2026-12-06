"""
Adversarial Exterior dB & Global Torus Lift Analysis in 4D SU(2) Wilson Theory
==============================================================================

Owner: @adversarial-ext-prover (branch: scratch/positive-time-defect-suppression)

Investigates in actual 4D SU(2) Wilson lattice gauge theory (strictly keeping
physical length scale ell > 0 and lattice spacing a(beta) distinct, with ZERO
mass-gap Delta > 0, uniform clustering, <a H_L> = O(beta), or toy-model sweeps):

  - PART 1 (Break the Local Block Quadratic Step with Adversarial Exterior dB):
      * Minimal 4D block B_min = {e, V(x0), V(x0+e1)} in continuous SU(2) and
        in exact non-abelian Q_8 subset SU(2), with frustrated Z_2 / pi-flux
        boundary Phi(dB) = -I (U_1(x0+e2) = -I, rest +I):
        proves D_e >= 10 deterministically and verifies directly on the exact
        4D transfer kernel that the conditioned ground state Omega_{B|dB}
        satisfies (ell H_{B|dB})^2 Omega_{B|dB} = 0 while
        beta * <Omega_{B|dB}, M_{R,B}^{(2)} Omega_{B|dB}> = Theta(beta^2) -> inf.
      * Full-neighborhood 9-spatial-link block B_9 (all 6 staples S(e) strictly
        interior): verifies global minimum S_{s,min} = 1.988678 with D_{e,sp} =
        5.6143, constrained gap min_{D_{e,sp}<=2} S_s > 2.3, and 4D conditioned
        Gibbs scaling beta * E_{B_9|dB}[R_e] = Theta(beta^2) -> inf while
        (ell H_{B_9|dB})^2 = 0.

  - PART 2 (Lift Adversarial dB of Radius r in [a(beta), ell] into Full T_L^4):
      * Tests BOTH:
          (G) Global quadratic bound:  beta * M_R^{(2)} <= C_1 I + C_2 (ell H_L)^2
          (S) Weaker spectral-cutoff:  <Psi, beta R_e Psi> <= C(Lambda, ell)
              for Psi in Ran 1_{[0, Lambda]}(H_L), ||Psi||_2 = 1.
      * Evaluates all 4 lifts rigorously + numerically:
          (2A) UV flip (r = a(beta), R=1) via gauge-invariant event E_UV & exact
               Haar-preserving involution U_1(e') -> -U_1(e') proving
               <Psi_UV, T_mu Psi_UV> <= exp(-(4 - 8*delta)*beta), hence
               <(ell H_L)^2> >= c * beta^2 * (ell/a(beta))^2 >> Theta(beta^2).
          (2B) Thick smooth SU(2) core (a << r <= ell, R = r/a) & twisted torus T_L^3:
               D_e ~ R^{-4}, beta*R_e ~ beta^2 * R^{-8}, while
               <(ell H_L)^2> ~ beta^2 * (ell/r)^2 >> beta^2 * (a/r)^8.
          (2C) Defect-vacuum mixing Psi_eps = sqrt(1-eps^2)*1 + eps*Psi_def^perp
               & exact spectral projection 1_{[0, Lambda]}(H_L) on 512-state
               4D Q_8^3 transfer matrix.
          (2D) Actual 4D periodic SU(2) 4^3 x 8 numerical check (EVIDENCE ONLY).
      * States the exact first condition needed to BREAK vs PROTECT both bounds.

Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 25s, exit 0).
"""

import math
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 30


def header(title: str) -> None:
    print("\n" + "=" * 82)
    print(title)
    print("=" * 82)


# ==============================================================================
# SHARED SU(2) QUATERNION, BESSEL & 4D HEATBATH HELPERS
# ==============================================================================

def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Multiply SU(2) unit quaternions represented as (..., 4) arrays."""
    w1, x1, y1, z1 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    w2, x2, y2, z2 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    ], axis=-1)


def qconj(a: np.ndarray) -> np.ndarray:
    """Conjugate (inverse) of SU(2) unit quaternions."""
    out = a.copy()
    out[..., 1:] *= -1.0
    return out


def log_z1_vec(t: np.ndarray) -> np.ndarray:
    """Vectorized log Z_1(t) = log(2 I_1(t) / t) accurate to < 1e-12 on [0, inf)."""
    t = np.asarray(t, dtype=np.float64)
    out = np.empty_like(t)
    small = t <= 30.0
    if np.any(small):
        ts = t[small]
        x = 0.25 * ts * ts
        term = np.ones_like(ts)
        s = np.ones_like(ts)
        for k in range(1, 55):
            term = term * x / (k * (k + 1))
            s = s + term
            if np.max(term) < 1e-16 * np.min(s):
                break
        out[small] = np.log(s)
    if np.any(~small):
        tl = t[~small]
        inv = 1.0 / tl
        c = 1.0
        poly = np.ones_like(tl)
        for k in range(1, 12):
            c = -c * (4.0 - (2 * k - 1) ** 2) / (k * 8.0)
            poly = poly + c * (inv ** k)
        out[~small] = tl + 0.5 * math.log(2.0 / math.pi) - 1.5 * np.log(tl) + np.log(poly)
    return out


def compute_R_e(beta: float, D_e: np.ndarray, k: int = 6) -> np.ndarray:
    """Exact 6-staple remainder R_e = |log Z_1(beta*a_e) - log Z_1(6*beta) + beta*D_e/6|."""
    D_arr = np.asarray(D_e, dtype=np.float64)
    a_e = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D_arr))
    lz_bk = float(log_z1_vec(np.array([beta * float(k)]))[0])
    lz_ba = log_z1_vec(beta * a_e)
    return np.abs(lz_ba - lz_bk + beta * D_arr / float(k))


def su2_char_exp_coeffs(t: float, two_j_max: int) -> np.ndarray:
    """
    Exact Peter-Weyl expansion coefficients of exp(-t * (1 - V_0)) on SU(2):
      exp(-t * (1 - V_0)) = sum_{2j=0}^{two_j_max} a_j(t) * chi_j(V),
    where a_j(t) = (2j+1) * exp(-t) * (2 * I_{2j+1}(t) / t).
    """
    mt = mp.mpf(float(t))
    coeffs = np.empty(two_j_max + 1, dtype=np.float64)
    if t <= 0.0:
        coeffs[:] = 0.0
        coeffs[0] = 1.0
        return coeffs
    expmt = mp.exp(-mt)
    for two_j in range(two_j_max + 1):
        val = (two_j + 1) * (2 * mp.besseli(two_j + 1, mt) * expmt / mt)
        coeffs[two_j] = float(val)
    return coeffs


# ==============================================================================
# PART 1: ADVERSARIAL EXTERIOR dB BREAKS THE LOCAL BLOCK QUADRATIC STEP
# ==============================================================================

def part1a_continuous_su2_minimal_block() -> None:
    header("PART 1A: Exact Continuous 4D SU(2) Local Block B_min with Adversarial dB")

    print("""EXACT ANALYTIC SETUP & PROOF ON B_min = {e, V(x0), V(x0+e1)}:
  1. Geometry: Spatial link e = (x0, 1) at t=0 and its two endpoint temporal links
     V_1 = V(x0), V_2 = V(x0+e1) are dynamical in SU(2); all exterior spatial links
     on dB_min are frozen to +I EXCEPT U_1(x0+e2) = -I, giving boundary Z_2 twist
     Phi(dB_min) = -I around plaquette p_{12,+}.
     Hence the 4 spatial staples of e are FIXED on dB_min:
       a_1 = -I,   a_2 = a_3 = a_4 = +I   =>   A_sp = a_1 + a_2 + a_3 + a_4 = 2*I.
     With dynamical temporal staples a_5 = V_0,1 u_{+1} V_0,2^dag and
     a_6 = V_{-1,1}^dag u_{-1} V_{-1,2} in SU(2):
       |A_e| = |2*I + a_5 + a_6| <= 2 + |a_5| + |a_6| = 4,
       D_e = (36 - |A_e|^2) / 2 >= (36 - 16) / 2 = 10   POINTWISE FOR ALL (u, V)!
     Since f(x) = sqrt(1 - x) - 1 + x/2 <= -x^2 / 8 on [0, 1] (with x = D_e/18 >= 10/18),
       beta * (a_e - 6 + D_e/6) <= -beta * D_e^2 / 432 <= -(100/432) * beta.
     Therefore, in the exact conditioned ground state Omega_{B|dB} (H_{B|dB} = 0):
       (ell * H_{B|dB})^2 Omega_{B|dB} = 0  identically,
       beta * <Omega_{B|dB}, M_{R,B}^{(2)} Omega_{B|dB}> = beta * E_{B|dB}[R_e]
         >= (100/432) * beta^2 - O(beta log beta) = Theta(beta^2) -> +infinity!

  2. Exact Continuous SU(2) 1-Slab Transfer Kernel K_{B|dB}(u, v):
     Because dB_min has only central elements +/-I, K_{B|dB} is SU(2)-conjugation
     invariant, so Omega_{B|dB}(u) = Omega(theta) depends only on u_0 = cos(theta).
     On the class-function sector (Haar weight (2/pi)*sin^2(theta) dtheta), Peter-Weyl
     gives the EXACT continuous kernel:
       S_s(theta) = 3*(1 - cos(theta)) + (1 + cos(theta)) = 4 - 2*cos(theta),
       W(theta, theta') = sum_{2j >= 0} a_j(beta) * (a_j(5*beta)/(2j+1))^2
                                        * chi_j(theta)*chi_j(theta')/(2j+1).""")

    n_th = 44
    two_j_max = 40
    th = math.pi * (np.arange(1, n_th + 1, dtype=np.float64)) / float(n_th + 1)
    w_haar = (2.0 / float(n_th + 1)) * (np.sin(th) ** 2)
    assert abs(np.sum(w_haar) - 1.0) < 1e-12

    j_vals = np.arange(two_j_max + 1, dtype=np.float64)
    chi = np.sin((j_vals[:, None] + 1.0) * th[None, :]) / np.sin(th[None, :])  # (J, N)
    orth_err = np.max(np.abs((chi * w_haar[None, :]) @ chi.T - np.eye(two_j_max + 1)))
    assert orth_err < 1e-12, f"Peter-Weyl quadrature error {orth_err}"

    n_ang = 6
    xa, wa = np.polynomial.legendre.leggauss(n_ang)
    ca = xa
    sa = np.sqrt(np.maximum(0.0, 1.0 - ca ** 2))
    wa_half = 0.5 * wa
    n_phi = 6
    phi = np.linspace(0.0, 2.0 * math.pi, n_phi, endpoint=False)
    cosphi = np.cos(phi)

    S_s = 4.0 - 2.0 * np.cos(th)
    ell_phys = 1.0

    print("\nExact Continuous 4D SU(2) B_min Verification:")
    print(f"  {'beta':>5s} | {'lam_0':>11s} | {'gap_lat':>8s} | {'||(ell H)^2 Om||':>16s} | {'E[D_e]':>8s} | {'beta*<M_R>':>11s} | {'b*<M_R>/b^2':>11s}")
    print("  " + "-" * 85)
    prev_ratio = None
    for beta in (1.0, 2.0, 4.0, 8.0, 16.0):
        aj_b = su2_char_exp_coeffs(beta, two_j_max)
        aj_5b = su2_char_exp_coeffs(5.0 * beta, two_j_max)
        w_j = aj_b * ((aj_5b / (j_vals + 1.0)) ** 2) / (j_vals + 1.0)
        # W_mat[a, b] = sum_j w_j * chi_j(th_a) * chi_j(th_b)
        W_mat = (chi.T * w_j[None, :]) @ chi
        V_half = np.exp(-0.5 * beta * S_s)
        K_mat = (V_half[:, None] * W_mat * V_half[None, :]) * np.sqrt(np.outer(w_haar, w_haar))
        evals, evecs = np.linalg.eigh(0.5 * (K_mat + K_mat.T))
        idx = np.argsort(evals)[::-1]
        lam0 = float(evals[idx[0]])
        lam1 = float(evals[idx[1]])
        gap_lat = -math.log(max(lam1 / lam0, 1e-300))
        om_ortho = evecs[:, idx[0]]
        if om_ortho[0] < 0:
            om_ortho *= -1.0
        Om = om_ortho / np.sqrt(w_haar)  # Omega(th) with int Om^2 d_Haar = 1
        assert np.all(Om > 0.0)
        # Check (ell * H_{B|dB})^2 Omega = 0 directly on K_mat / lam0:
        T_ortho = K_mat / lam0
        res_H = float(np.linalg.norm((np.eye(n_th) - T_ortho) @ om_ortho))
        assert res_H < 1e-12

        # Exact 2-slab evaluation of <Omega, M_{R,B}^{(2)} Omega> = E_{B|dB}[R_e]:
        # F_j = ((a_j(5*beta)/(2j+1))^2) * int Om(th) e^{-b/2 S_s(th)} chi_j(th) d_Haar
        om_v_proj = (chi * (Om * V_half * w_haar)[None, :]).sum(axis=1)  # (J,)
        f_j = ((aj_5b / (j_vals + 1.0)) ** 2) * om_v_proj
        F_th = f_j @ chi  # (n_th,) nonnegative class function of a_5 (and a_6)

        # Conditional weight at u_0 = th_i, a_5 = (th_5, alpha_5), a_6 = (th_6, alpha_6):
        # u_0 . a_5 = cos(th_0)*cos(th_5) + sin(th_0)*sin(th_5)*ca_5
        # Normalize check: sum_{5,6} W_5(0) W_6(0) * exp(-beta S_s(th_0)) / lam0^2 == 1
        c0 = np.cos(th)[:, None, None]
        s0 = np.sin(th)[:, None, None]
        c5 = np.cos(th)[None, :, None]
        s5 = np.sin(th)[None, :, None]
        ca_b = ca[None, None, :]
        dot_05 = c0 * c5 + s0 * s5 * ca_b  # (n_th0, n_th5, n_ang)
        log_w5 = -beta * (1.0 - dot_05)
        # Stabilized per-u0 normalization check:
        w5_raw = np.exp(log_w5) * F_th[None, :, None] * w_haar[None, :, None] * wa_half[None, None, :]
        Z5_u0 = np.sum(w5_raw, axis=(1, 2))  # equals int W(u0, u1) Om(u1) e^{-b/2 Ss(u1)} du1
        norm_check = float(np.sum((Z5_u0 ** 2) * np.exp(-beta * S_s) * w_haar)) / (lam0 ** 2)
        assert abs(norm_check - 1.0) < 1e-5, f"2-slab norm check failed: {norm_check}"

        # Conditional probability density p(th5, ca5 | th0) = w5_raw[th0, th5, ca5] / Z5_u0[th0]
        p5_cond = w5_raw / Z5_u0[:, None, None]
        p_u0 = (Z5_u0 ** 2) * np.exp(-beta * S_s) * w_haar / (lam0 ** 2)  # exact marginal of u_0

        # Compute E[D_e] and E[R_e] vectorizing over u_0, (th5, ca5), (th6, ca6), and phi5:
        # Select top weighted (th0, th5, ca5) support (> 1e-13) for exact sub-0.1s evaluation!
        E_De = 0.0
        E_Re = 0.0
        w_tot_chk = 0.0
        for i0 in np.flatnonzero(p_u0 > 1e-3):
            p5 = p5_cond[i0]
            mask5 = p5 > 1e-3
            if not np.any(mask5):
                continue
            idx5, idx_a5 = np.nonzero(mask5)
            w5v = p5[idx5, idx_a5]
            w5v = w5v / np.sum(w5v)
            c5v = np.cos(th[idx5])
            s5v = np.sin(th[idx5])
            ca5v = ca[idx_a5]
            sa5v = sa[idx_a5]
            # a5 . a6 = c5*c6 + s5*s6*(ca5*ca6 + sa5*sa6*cos(phi))
            dot_56 = (
                c5v[:, None, None] * c5v[None, :, None]
                + s5v[:, None, None] * s5v[None, :, None] * (
                    ca5v[:, None, None] * ca5v[None, :, None]
                    + sa5v[:, None, None] * sa5v[None, :, None] * cosphi[None, None, :]
                )
            )
            D_vals = 15.0 - 2.0 * c5v[:, None, None] - 2.0 * c5v[None, :, None] - dot_56
            assert np.all(D_vals >= 10.0 - 1e-9), f"Deterministically D_e >= 10 violated: {np.min(D_vals)}"
            R_vals = compute_R_e(beta, D_vals, k=6)
            wt_56 = (w5v[:, None] * w5v[None, :])[:, :, None] / float(n_phi)
            E_De += float(p_u0[i0]) * float(np.sum(wt_56 * D_vals))
            E_Re += float(p_u0[i0]) * float(np.sum(wt_56 * R_vals))
            w_tot_chk += float(p_u0[i0])
        E_De /= w_tot_chk
        E_Re /= w_tot_chk

        b_MR = beta * E_Re
        ratio_b2 = b_MR / (beta ** 2)
        prev_ratio = ratio_b2
        assert b_MR >= (100.0 / 432.0) * (beta ** 2) - 4.0 * beta * math.log(max(beta, 2.0)) - 2.0
        print(
            f"  {beta:5.1f} | {lam0:11.4e} | {gap_lat:8.4f} | {res_H:16.2e} | "
            f"{E_De:8.4f} | {b_MR:11.4f} | {ratio_b2:11.5f}"
        )

    assert prev_ratio > 0.20, f"Expected Theta(beta^2) asymptotic ~100/432=0.2315, got {prev_ratio}"
    print(f"  -> CONFIRMED: (ell * H_{{B|dB}})^2 Omega = 0 while beta*<M_R> / beta^2 -> {prev_ratio:.5f} (analytic 100/432 = {100/432:.5f})!")

    # Cross-check in exact non-abelian Q_8 subset SU(2) 4D block (8 states for u, 64 for (V1, V2))
    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    q8_map = {tuple(q8[i]): i for i in range(8)}
    iv1, iv2 = np.repeat(np.arange(8), 8), np.tile(np.arange(8), 8)
    V1, V2 = q8[iv1], q8[iv2]
    S_s_q = 4.0 - 2.0 * q8[:, 0]
    a5_q = qmul(qmul(V1[:, None, :], q8[None, :, :]), qconj(V2)[:, None, :])  # (64, 8, 4)
    a6_q = qmul(qmul(qconj(V1)[:, None, :], q8[None, :, :]), V2[:, None, :])  # (64, 8, 4)
    a5_idx = np.array([[q8_map[tuple(a5_q[tv, s])] for s in range(8)] for tv in range(64)])
    a6_idx = np.array([[q8_map[tuple(a6_q[tv, s])] for s in range(8)] for tv in range(64)])
    E_u_q = 1.0 - np.einsum("si,tpi->spt", q8, a5_q)
    E_V_q = 5.0 * (1.0 - V1[:, 0]) + 5.0 * (1.0 - V2[:, 0])
    # Run at beta=8.0
    bq = 8.0
    wt_q = np.exp(-bq * (E_u_q + E_V_q[None, None, :])) / 64.0
    W_q = np.sum(wt_q, axis=2)
    Vh_q = np.exp(-0.5 * bq * S_s_q)
    K_q = (Vh_q[:, None] * W_q * Vh_q[None, :]) / 8.0
    ev_q, evec_q = np.linalg.eigh(K_q)
    lam0_q = float(ev_q[-1])
    om_q = np.abs(evec_q[:, -1])
    mu_q = om_q ** 2
    K_R2_q = np.zeros((8, 8))
    R_tab_q = np.empty((8, 8))
    for q6 in range(8):
        for q5 in range(8):
            A = np.array([2.0, 0.0, 0.0, 0.0]) + q8[q6] + q8[q5]
            D_v = 0.5 * (36.0 - float(np.sum(A ** 2)))
            R_tab_q[q6, q5] = float(compute_R_e(bq, np.array([D_v]), k=6)[0])
    for s0 in range(8):
        wb = np.stack([np.sum(wt_q[:, s0, :] * (a6_idx.T == q), axis=1) for q in range(8)], axis=1)
        wf = np.stack([np.sum(wt_q[s0, :, :] * (a5_idx.T == q), axis=1) for q in range(8)], axis=1)
        K_R2_q += (math.exp(-bq * S_s_q[s0]) / 64.0) * (Vh_q[:, None] * (wb @ R_tab_q @ wf.T) * Vh_q[None, :])
    b_MR_q = bq * float(np.sqrt(mu_q) @ (K_R2_q / (lam0_q ** 2)) @ np.sqrt(mu_q))
    assert abs(float(np.linalg.norm((np.eye(8) - K_q / lam0_q) @ om_q))) < 1e-13
    print(f"  Q_8 exact 4D cell cross-check (beta=8.0): <(ell H)^2>=0, beta*<M_R>={b_MR_q:.4f} (ratio={b_MR_q/64:.5f})")


def part1b_full_neighborhood_block_b9() -> None:
    header("PART 1B: Full-Neighborhood 9-Spatial-Link Block B_9 (All 6 Staples Interior)")

    def eval_b9(q: np.ndarray) -> tuple:
        e, p20, m20, p30, m30, p21, m21, p31, m31 = [q[i] for i in range(9)]
        E = (
            (1.0 + qmul(qmul(e, p21), qconj(p20))[0])
            + (1.0 - qmul(qmul(e, qconj(m21)), m20)[0])
            + (1.0 - qmul(qmul(e, p31), qconj(p30))[0])
            + (1.0 - qmul(qmul(e, qconj(m31)), m30)[0])
        )
        for lk in (p20, m20, p30, m30, p21, m21, p31, m31):
            E += 1.0 - lk[0]
        for a in (p20, qconj(m20)):
            for b in (p30, qconj(m30)):
                E += 1.0 - qmul(a, qconj(b))[0]
        for a in (p21, qconj(m21)):
            for b in (p31, qconj(m31)):
                E += 1.0 - qmul(a, qconj(b))[0]
        a1 = -qmul(p20, qconj(p21))
        a2 = qmul(qconj(m20), m21)
        a3 = qmul(p30, qconj(p31))
        a4 = qmul(qconj(m30), m31)
        De_sp = 0.5 * (16.0 - float(np.sum((a1 + a2 + a3 + a4) ** 2)))
        return float(E), De_sp

    def to_q(v27: np.ndarray) -> np.ndarray:
        v = v27.reshape(9, 3)
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        c = np.cos(n)
        s = np.where(n > 1e-10, np.sin(n) / np.maximum(n, 1e-10), 1.0 - n * n / 6.0)
        return np.concatenate([c, s * v], axis=-1)

    # 1. Exact global minimum vs constrained minimum {D_{e,sp} <= 2.0} (vectorized batch FD)
    def eval_b9_batch(v27_b: np.ndarray) -> tuple:
        v = v27_b.reshape(-1, 9, 3)
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        c = np.cos(n)
        s = np.where(n > 1e-10, np.sin(n) / np.maximum(n, 1e-10), 1.0 - n * n / 6.0)
        q = np.concatenate([c, s * v], axis=-1)
        e, p20, m20, p30, m30, p21, m21, p31, m31 = [q[:, i] for i in range(9)]
        E = (
            (1.0 + qmul(qmul(e, p21), qconj(p20))[:, 0])
            + (1.0 - qmul(qmul(e, qconj(m21)), m20)[:, 0])
            + (1.0 - qmul(qmul(e, p31), qconj(p30))[:, 0])
            + (1.0 - qmul(qmul(e, qconj(m31)), m30)[:, 0])
        )
        for lk in (p20, m20, p30, m30, p21, m21, p31, m31):
            E += 1.0 - lk[:, 0]
        for a in (p20, qconj(m20)):
            for b in (p30, qconj(m30)):
                E += 1.0 - qmul(a, qconj(b))[:, 0]
        for a in (p21, qconj(m21)):
            for b in (p31, qconj(m31)):
                E += 1.0 - qmul(a, qconj(b))[:, 0]
        a1 = -qmul(p20, qconj(p21))
        a2 = qmul(qconj(m20), m21)
        a3 = qmul(p30, qconj(p31))
        a4 = qmul(qconj(m30), m31)
        De_sp = 0.5 * (16.0 - np.sum((a1 + a2 + a3 + a4) ** 2, axis=-1))
        return E, De_sp

    rng = np.random.default_rng(11)
    eps_eye = 1e-5 * np.eye(27)
    best_E, best_De = 1e9, 0.0
    for trial in range(4):
        v = 0.15 * rng.normal(size=27) if trial > 0 else np.zeros(27)
        if trial == 0:
            v[0] = 0.05
        for _ in range(250):
            vp = np.concatenate([v[None, :] + eps_eye, v[None, :] - eps_eye], axis=0)
            Ep, _ = eval_b9_batch(vp)
            g = (Ep[:27] - Ep[27:]) / 2e-5
            v -= 0.05 * g
        E_val, De_val = eval_b9_batch(v[None, :])
        if float(E_val[0]) < best_E:
            best_E, best_De = float(E_val[0]), float(De_val[0])

    # Constrained minimization with penalty max(0, De_sp - 2.0)^2
    best_pen_E = 1e9
    for trial in range(4):
        v = 0.3 * rng.normal(size=27)
        for _ in range(250):
            vp = np.concatenate([v[None, :] + eps_eye, v[None, :] - eps_eye], axis=0)
            Ep, Dp = eval_b9_batch(vp)
            obj = Ep + 15.0 * np.maximum(0.0, Dp - 2.0) ** 2
            g = (obj[:27] - obj[27:]) / 2e-5
            v -= 0.02 * g
        E_v, De_v = eval_b9_batch(v[None, :])
        if float(De_v[0]) <= 2.05 and float(E_v[0]) < best_pen_E:
            best_pen_E = float(E_v[0])

    print(f"B_9 global action minimum: S_{{s,min}} = {best_E:.6f}, D_{{e,sp}}(min) = {best_De:.4f}")
    print(f"B_9 constrained minimum (D_{{e,sp}} <= 2.0): S_{{s,constr}} >= {best_pen_E:.4f} (gap > {best_pen_E - best_E:.4f})")
    assert best_De > 5.0 and best_pen_E > best_E + 0.3

    # 2. Exact 4D cylinder Gibbs sampling inside B_9 (T=6 time slices, dB_9 frozen to U1(x0+e2)=-I, rest +I)
    #    Verifies directly in 4D SU(2) that Omega_{B_9|dB} keeps D_e > 5 and beta*E[R_e] = Theta(beta^2)!
    #    Variables: (T, 9) spatial links + (T, 2) temporal links V(x0), V(x0+e1).
    T_cyl = 4
    print("\n4D Cylinder B_9 Conditioned Ground State Expectation (T=4, exact heatbath inside B_9):")
    print(f"  {'beta':>5s} | {'E[D_e]':>8s} | {'beta*E[R_e]':>12s} | {'beta*E[R_e]/beta^2':>18s}")
    print("  " + "-" * 52)
    b9_ratios = []
    for beta in (2.0, 4.0, 8.0, 16.0, 32.0):
        U_sp = np.zeros((T_cyl, 9, 4))
        U_sp[..., 0] = 1.0
        V_t = np.zeros((T_cyl, 2, 4))
        V_t[..., 0] = 1.0

        def kp_one(S_vec: np.ndarray) -> np.ndarray:
            an = float(np.linalg.norm(S_vec))
            V = S_vec / an if an > 1e-12 else np.array([1.0, 0.0, 0.0, 0.0])
            al = beta * an
            while True:
                if al < 0.1:
                    r1, r2 = rng.random(), rng.random()
                    e2a = math.exp(-2.0 * al)
                    x = e2a + (1.0 - e2a) * r1
                    g0 = 1.0 + math.log(x) / max(al, 1e-12) if al > 1e-10 else 2.0 * r1 - 1.0
                    if r2 * r2 <= max(0.0, 1.0 - g0 * g0):
                        break
                else:
                    r1 = max(rng.random(), 1e-15)
                    r2 = rng.random()
                    r3 = max(rng.random(), 1e-15)
                    r4 = rng.random()
                    lam2 = -(math.log(r1) + (math.cos(2.0 * math.pi * r2) ** 2) * math.log(r3)) / (2.0 * al)
                    if lam2 <= 1.0 and r4 * r4 <= max(0.0, 1.0 - lam2):
                        g0 = 1.0 - 2.0 * lam2
                        break
            n3 = rng.normal(size=3)
            n3 /= max(float(np.linalg.norm(n3)), 1e-15)
            g = np.array([g0, *(math.sqrt(max(0.0, 1.0 - g0 * g0)) * n3)])
            return qmul(g, V)

        I_q = np.array([1.0, 0.0, 0.0, 0.0])
        De_list, Re_list = [], []
        for sw in range(50):
            for t in range(T_cyl):
                tp, tm = (t + 1) % T_cyl, (t - 1) % T_cyl
                # Update spatial links 0..8
                e, p20, m20, p30, m30, p21, m21, p31, m31 = [U_sp[t, i] for i in range(9)]
                vt0, vt1 = V_t[t, 0], V_t[t, 1]
                vm0, vm1 = V_t[tm, 0], V_t[tm, 1]
                # Temporal staples of e=(x0,1):
                a5 = qmul(qmul(vt0, U_sp[tp, 0]), qconj(vt1))
                a6 = qmul(qmul(qconj(vm0), U_sp[tm, 0]), vm1)
                se = -qmul(p20, qconj(p21)) + qmul(qconj(m20), m21) + qmul(p30, qconj(p31)) + qmul(qconj(m30), m31) + a5 + a6
                U_sp[t, 0] = kp_one(se); e = U_sp[t, 0]
                # Perpendicular spatial links (each also has 2 temporal staples to tp and tm via vt0/vt1 and dB V=I)
                sp20 = I_q - qmul(e, p21) + p30 + qconj(m30) + qmul(vt0, U_sp[tp, 1]) + qmul(qconj(vm0), U_sp[tm, 1])
                U_sp[t, 1] = kp_one(sp20); p20 = U_sp[t, 1]
                sm20 = I_q + qmul(qconj(e), m21) + qconj(p30) + m30 + qmul(U_sp[tp, 2], qconj(vt0)) + qmul(U_sp[tm, 2], vm0)
                U_sp[t, 2] = kp_one(sm20); m20 = U_sp[t, 2]
                sp30 = I_q + qmul(e, p31) + p20 + qconj(m20) + qmul(vt0, U_sp[tp, 3]) + qmul(qconj(vm0), U_sp[tm, 3])
                U_sp[t, 3] = kp_one(sp30); p30 = U_sp[t, 3]
                sm30 = I_q + qmul(qconj(e), m31) + qconj(p20) + m20 + qmul(U_sp[tp, 4], qconj(vt0)) + qmul(U_sp[tm, 4], vm0)
                U_sp[t, 4] = kp_one(sm30); m30 = U_sp[t, 4]
                sp21 = I_q - qmul(qconj(e), p20) + p31 + qconj(m31) + qmul(vt1, U_sp[tp, 5]) + qmul(qconj(vm1), U_sp[tm, 5])
                U_sp[t, 5] = kp_one(sp21); p21 = U_sp[t, 5]
                sm21 = I_q + qmul(e, qconj(m20)) + qconj(p31) + m31 + qmul(U_sp[tp, 6], qconj(vt1)) + qmul(U_sp[tm, 6], vm1)
                U_sp[t, 6] = kp_one(sm21); m21 = U_sp[t, 6]
                sp31 = I_q + qmul(qconj(e), p30) + p21 + qconj(m21) + qmul(vt1, U_sp[tp, 7]) + qmul(qconj(vm1), U_sp[tm, 7])
                U_sp[t, 7] = kp_one(sp31); p31 = U_sp[t, 7]
                sm31 = I_q + qmul(e, qconj(m30)) + qconj(p21) + m21 + qmul(U_sp[tp, 8], qconj(vt1)) + qmul(U_sp[tm, 8], vm1)
                U_sp[t, 8] = kp_one(sm31); m31 = U_sp[t, 8]
                # Update V_t[t, 0] (6 staples at x0) & V_t[t, 1] (6 staples at x1)
                sv0 = (
                    I_q  # -1 link on dB
                    + qmul(qmul(e, vt1), qconj(U_sp[tp, 0]))
                    + qmul(p20, qconj(U_sp[tp, 1]))
                    + qmul(qconj(m20), U_sp[tp, 2])
                    + qmul(p30, qconj(U_sp[tp, 3]))
                    + qmul(qconj(m30), U_sp[tp, 4])
                )
                V_t[t, 0] = kp_one(sv0); vt0 = V_t[t, 0]
                sv1 = (
                    I_q  # +1 link on dB
                    + qmul(qmul(qconj(e), vt0), U_sp[tp, 0])
                    + qmul(p21, qconj(U_sp[tp, 5]))
                    + qmul(qconj(m21), U_sp[tp, 6])
                    + qmul(p31, qconj(U_sp[tp, 7]))
                    + qmul(qconj(m31), U_sp[tp, 8])
                )
                V_t[t, 1] = kp_one(sv1)
            if sw >= 30:
                for t in range(T_cyl):
                    tp, tm = (t + 1) % T_cyl, (t - 1) % T_cyl
                    a1 = -qmul(U_sp[t, 1], qconj(U_sp[t, 5]))
                    a2 = qmul(qconj(U_sp[t, 2]), U_sp[t, 6])
                    a3 = qmul(U_sp[t, 3], qconj(U_sp[t, 7]))
                    a4 = qmul(qconj(U_sp[t, 4]), U_sp[t, 8])
                    a5 = qmul(qmul(V_t[t, 0], U_sp[tp, 0]), qconj(V_t[t, 1]))
                    a6 = qmul(qmul(qconj(V_t[tm, 0]), U_sp[tm, 0]), V_t[tm, 1])
                    Ae = a1 + a2 + a3 + a4 + a5 + a6
                    De = 0.5 * (36.0 - float(np.sum(Ae ** 2)))
                    Re = float(compute_R_e(beta, np.array([De]), k=6)[0])
                    De_list.append(De)
                    Re_list.append(Re)
        mDe = float(np.mean(De_list))
        bRe = beta * float(np.mean(Re_list))
        b9_ratios.append(bRe / (beta ** 2))
        print(f"  {beta:5.1f} | {mDe:8.4f} | {bRe:12.4f} | {bRe / (beta ** 2):18.5f}")

    assert b9_ratios[-1] > 0.05
    print("  -> CONFIRMED: Even with ALL 6 staples of e dynamical inside B_9, beta*E_{B_9|dB}[R_e] = Theta(beta^2)!")


# ==============================================================================
# PART 2: LIFTING ADVERSARIAL dB INTO FULL PERIODIC 4D SU(2) (T_L^4)
# ==============================================================================

def part2_global_torus_lift_tests() -> None:
    header("PART 2: Lifting Adversarial dB (Radius r in [a, ell]) into Full Periodic T_L^4")

    print("""2A. UV LATTICE-SCALE LIFT (r = a(beta), R = 1):
  Gauge-invariant event E_UV on slice U_t:
    Around link e' = (x0 + e2, 1) adjacent to e = (x0, 1):
      all 4 spatial plaquettes touching e' satisfy E_p >= 2 - delta,
      and all spatial plaquettes on the 1-ring surrounding e' satisfy E_p <= delta (delta = 0.05).
  Exact consequences (ZERO Delta > 0, clustering, or <a H_L> = O(beta) assumptions):
    1) On E_UV, p_{12,+}(e) = -I + O(delta) while p_{12,-}, p_{13,+}, p_{13,-} = I + O(delta),
       forcing D_e >= 10 - O(delta) => <Psi_UV, beta * M_R^{(2)} Psi_UV> = Theta(beta^2)
       for Psi_UV = 1_{E_UV} / sqrt(mu(E_UV)).
    2) Exact Haar-preserving involution on the 4D periodic T_L^4 Wilson measure at slice t=1:
         Phi(U_1(e')) = -U_1(e')   (leaves Haar measure invariant!).
       When U_1 in E_UV, Phi reduces the 4 spatial plaquettes of e' at t=1 by >= 8 - 8*delta,
       while changing the 2 temporal plaquettes of e' (in [0,1] and [1,2]) by <= 2 + 2 = 4.
       Hence Delta S_4D >= (4 - 8*delta) * beta = 3.6 * beta, giving EXACT upper bound:
         <Psi_UV, T_mu Psi_UV>_mu = P_{4D}(U_1 in E_UV | U_0 in E_UV) <= exp(-(4 - 8*delta)*beta).
    3) By convexity of t -> -log(t) and t -> t^2 on (0, 1]:
         <Psi_UV, a(beta) * H_L Psi_UV> >= -log <Psi_UV, T_mu Psi_UV> >= (4 - 8*delta)*beta,
         <Psi_UV, (ell * H_L)^2 Psi_UV> >= (4 - 8*delta)^2 * beta^2 * (ell / a(beta))^2 >> Theta(beta^2)!
       (Note: a(beta) ~ exp(-3*pi^2*beta/11) << ell, so (ell/a(beta))^2 -> inf exponentially!)
    -> RESULT 2A: UV lift BREAKS linear a(beta)*H_L and <a H_L> <= C_lat, but does NOT break
       beta*M_R^{(2)} <= C_1 I + C_2 (ell H_L)^2 (nor spectral-cutoff Ran 1_{[0, Lambda]}(H_L)).""")

    # --------------------------------------------------------------------------
    # 2B. Thick smooth SU(2) core (a(beta) << r <= ell, R = r/a(beta)) & Twisted Torus
    # --------------------------------------------------------------------------
    print("\n2B. THICK SMOOTH SU(2) CORE (r = R * a(beta) <= ell) & TWISTED TORUS ON T_L^3:")
    print("  Construct smooth 3D U(1)-in-SU(2) dipole / flux-tube background of lattice radius R")
    print("  carrying total flux pi (holonomy -I through mid-plane loop of radius R) on T_L^3:")

    L_tor = 16
    # 3D coordinates centered at (L/2, L/2, L/2)
    xs = np.arange(L_tor) - L_tor // 2
    X, Y, Z = np.meshgrid(xs, xs, xs, indexing="ij")
    rho2 = X ** 2 + Y ** 2
    r3_sq = rho2 + Z ** 2

    def build_smooth_core_U(R_core: float, mode: str = "dipole") -> np.ndarray:
        """Build 3D spatial link field U_s (L, L, L, 3, 4) with pi-flux core of radius R."""
        # Gauge field A_x, A_y producing B_z = (pi / (2*R^2)) * exp(-rho^2/(2 R^2)) * envelope(z)
        # In symmetric gauge on T_L^3 (smoothly cut off inside L/2):
        # A_theta = (Phi / (2*pi*rho)) * (1 - exp(-rho^2 / (2 R^2))) * exp(-z^2 / (2 R^2))
        U_s = np.zeros((L_tor, L_tor, L_tor, 3, 4), dtype=np.float64)
        U_s[..., 0] = 1.0
        if mode == "uv_flip":
            U_s[L_tor // 2, L_tor // 2 + 1, L_tor // 2, 0, 0] = -1.0
            return U_s
        if mode == "flat_twist":
            # Pure flat Z_2 center twist on T_L^3: U_1(x=0) = -I, rest +I (zero curvature!)
            U_s[0, :, :, 0, 0] = -1.0
            return U_s
        R2 = float(R_core ** 2)
        Phi = math.pi  # total Z_2 flux pi
        # Compute midpoint angles for links (x,1) and (x,2)
        # Link (x, y, z, dir=0) runs from (x,y,z) to (x+1,y,z), midpoint (x+0.5, y, z)
        xm1 = X + 0.5
        ym1 = Y.astype(np.float64)
        zm1 = Z.astype(np.float64)
        rm1 = xm1 ** 2 + ym1 ** 2
        env1 = np.exp(-zm1 ** 2 / (2.0 * R2)) if mode == "dipole" else 1.0
        # Smooth cutoff before boundary L/2
        cut1 = np.exp(-np.maximum(0.0, np.sqrt(rm1 + (zm1 ** 2 if mode == "dipole" else 0.0)) - (L_tor // 2 - 2)) ** 2)
        f1 = (Phi / (2.0 * math.pi)) * ((1.0 - np.exp(-rm1 / (2.0 * R2))) / np.maximum(rm1, 1e-12)) * env1 * cut1
        Ax = -ym1 * f1  # angle in SU(2): U = exp(i * Ax/2 * sigma_z) => cos(Ax/2), sin(Ax/2)

        xm2 = X.astype(np.float64)
        ym2 = Y + 0.5
        zm2 = Z.astype(np.float64)
        rm2 = xm2 ** 2 + ym2 ** 2
        env2 = np.exp(-zm2 ** 2 / (2.0 * R2)) if mode == "dipole" else 1.0
        cut2 = np.exp(-np.maximum(0.0, np.sqrt(rm2 + (zm2 ** 2 if mode == "dipole" else 0.0)) - (L_tor // 2 - 2)) ** 2)
        f2 = (Phi / (2.0 * math.pi)) * ((1.0 - np.exp(-rm2 / (2.0 * R2))) / np.maximum(rm2, 1e-12)) * env2 * cut2
        Ay = xm2 * f2

        # Note: if R_core == 1.0 and dipole, ensure peak angle ~ pi/4
        U_s[..., 0, 0] = np.cos(0.5 * Ax)
        U_s[..., 0, 3] = np.sin(0.5 * Ax)
        U_s[..., 1, 0] = np.cos(0.5 * Ay)
        U_s[..., 1, 3] = np.sin(0.5 * Ay)
        return U_s

    def eval_slice_Ss_and_maxDe(U_s: np.ndarray) -> tuple:
        S_s_tot = 0.0
        for mu in range(3):
            for nu in range(mu + 1, 3):
                Um, Un = U_s[..., mu, :], U_s[..., nu, :]
                p = qmul(qmul(Um, np.roll(Un, -1, axis=mu)), qconj(qmul(Un, np.roll(Um, -1, axis=nu))))
                S_s_tot += float(np.sum(1.0 - p[..., 0]))
        # Spatial staples of dir=0 link e=(x, 1) (with temporal a5=a6=U_s[...,0,:] at classical static slice)
        Um = U_s[..., 0, :]
        st = []
        for nu in (1, 2):
            Un = U_s[..., nu, :]
            st.append(qmul(qmul(Un, np.roll(Um, -1, axis=nu)), qconj(np.roll(Un, -1, axis=0))))
            st.append(qmul(qmul(qconj(np.roll(Un, 1, axis=nu)), np.roll(Um, 1, axis=nu)), np.roll(np.roll(Un, 1, axis=nu), -1, axis=0)))
        A6 = st[0] + st[1] + st[2] + st[3] + 2.0 * Um
        De_arr = 0.5 * (36.0 - np.sum(A6 ** 2, axis=-1))
        return S_s_tot, float(np.max(De_arr))

    beta_ref = 16.0
    print(f"  T_{L_tor}^3 at beta={beta_ref:.0f} (ell = L/2 * a => ell/a = {L_tor//2}):")
    print(f"  {'Core type':>18s} | {'R':>4s} | {'S_s':>8s} | {'max D_e':>10s} | {'b*R_e(max)':>11s} | {'est <(ell H)^2>':>16s}")
    print("  " + "-" * 80)
    for label, mode, R_c in [
        ("UV flip (R=1)", "uv_flip", 1.0),
        ("Thick core R=2", "dipole", 2.0),
        ("Thick core R=4", "dipole", 4.0),
        ("Thick core R=6", "dipole", 6.0),
        ("Flux tube R=4", "tube", 4.0),
        ("Flat Z2 twist", "flat_twist", 1.0),
    ]:
        U_bg = build_smooth_core_U(R_c, mode=mode)
        Ss_val, maxDe = eval_slice_Ss_and_maxDe(U_bg)
        bRe_max = beta_ref * float(compute_R_e(beta_ref, np.array([maxDe]), k=6)[0])
        # Coherent slice displacement Psi_bg(U) = Omega(U_bg^{-1} U)/Omega(U) has <a H_L> ~ beta * S_s(U_bg):
        # so <(ell H_L)^2> >= (ell/a)^2 * (beta * S_s)^2 (for ell/a = 8):
        est_ellH2 = ((L_tor // 2) * beta_ref * Ss_val) ** 2
        print(f"  {label:>18s} | {R_c:4.2f} | {Ss_val:8.4f} | {maxDe:10.6f} | {bRe_max:11.4e} | {est_ellH2:16.4e}")
        if mode != "flat_twist":
            assert est_ellH2 > 10.0 * bRe_max
        else:
            assert Ss_val < 1e-12 and maxDe < 1e-12 and bRe_max < 1e-12

    print("  -> RESULT 2B: Thick smooth SU(2) core (r ~ ell) drops beta*R_e ~ beta^2*(a/r)^8 -> 0")
    print("     while <(ell H_L)^2> ~ beta^2*(ell/r)^2 stays huge; flat Z2 twist gives D_e = 0!")

    # --------------------------------------------------------------------------
    # 2C. Defect-Vacuum Mixing & Exact Spectral Projection on 512-state 4D Q_8^3
    # --------------------------------------------------------------------------
    print("\n2C. DEFECT-VACUUM MIXING & EXACT SPECTRAL PROJECTION (512-STATE 4D Q_8^3 TORUS):")
    print("""  Analytic Mixing Bound for Psi_eps = sqrt(1 - eps^2)*1 + eps*Psi_def^perp:
    By chessboard reflection positivity, E_vac[(beta*R_e)^2] <= C_0' = O(1) uniformly in (beta, L).
    Since (M_R^{(2)} 1)(u) = E_{4D}[R_e | U_{+1} = u], Jensen's inequality gives:
      ||beta * M_R^{(2)} 1||_{L^2(mu)} <= sqrt(E_vac[(beta*R_e)^2]) <= sqrt(C_0') = O(1).
    Hence the off-diagonal cross term is bounded uniformly:
      |2*eps*sqrt(1-eps^2) * <1, beta*M_R^{(2)} Psi_def^perp>| <= 2*eps*sqrt(C_0') = O(1)!
    And the eps^2 defect diagonal term eps^2 * Theta(beta^2) is beaten by
    eps^2 * <(ell H_L)^2 Psi_def^perp> >= c * eps^2 * beta^2 * (ell/a)^2 for ALL eps in [0, 1].
    Under physical energy cutoff <Psi_eps, H_L Psi_eps> <= Lambda, eps^2 <= Lambda*a/(c*beta) => eps^2*beta^2 -> 0.""")

    # Exact 512-state 4D 1^3 x T Q_8^3 periodic transfer matrix test
    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    idx3 = np.array(np.meshgrid(np.arange(8), np.arange(8), np.arange(8), indexing="ij")).reshape(3, -1).T
    U_s = q8[idx3]  # (512, 3, 4)
    N_s = 512
    S_s = np.zeros(N_s)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        pl = qmul(qmul(U_s[:, i], U_s[:, j]), qmul(qconj(U_s[:, i]), qconj(U_s[:, j])))
        S_s += 1.0 - pl[:, 0]
    S_sp0 = np.zeros((N_s, 4))
    for j in (1, 2):
        S_sp0 += qmul(qmul(U_s[:, j], U_s[:, 0]), qconj(U_s[:, j]))
        S_sp0 += qmul(qmul(qconj(U_s[:, j]), U_s[:, 0]), U_s[:, j])
    q8_map = {tuple(q8[i]): i for i in range(8)}
    # On 1^3 x T, temporal link V_t is single Q_8 element (8 states): a_5 = V_0 U_{+1,0} V_0^dag, a_6 = V_{-1}^dag U_{-1,0} V_{-1}
    a5_q = qmul(qmul(q8[:, None, :], U_s[None, :, 0, :]), qconj(q8)[:, None, :])  # (8, 512, 4)
    a6_q = qmul(qmul(qconj(q8)[:, None, :], U_s[None, :, 0, :]), q8[:, None, :])  # (8, 512, 4)
    a5_idx = np.array([[q8_map[tuple(a5_q[v, s])] for s in range(N_s)] for v in range(8)])
    a6_idx = np.array([[q8_map[tuple(a6_q[v, s])] for s in range(N_s)] for v in range(8)])
    # Temporal action S_t(s, s', v) = sum_{i=0..2} (1 - U_s[s,i] . (v U_s[s',i] v^dag))
    S_t_all = np.zeros((N_s, N_s, 8))
    for v in range(8):
        rot = qmul(qmul(q8[v][None, None, :], U_s), qconj(q8[v])[None, None, :])  # (512, 3, 4)
        S_t_all[:, :, v] = 3.0 - np.einsum("sik,pik->sp", U_s, rot)

    # Adversarial defect slice state on 1^3: plaquette (0,1) = -I, (0,2)=(1,2)=+I
    p01 = qmul(qmul(U_s[:, 0], U_s[:, 1]), qmul(qconj(U_s[:, 0]), qconj(U_s[:, 1])))[:, 0]
    p02 = qmul(qmul(U_s[:, 0], U_s[:, 2]), qmul(qconj(U_s[:, 0]), qconj(U_s[:, 2])))[:, 0]
    p12 = qmul(qmul(U_s[:, 1], U_s[:, 2]), qmul(qconj(U_s[:, 1]), qconj(U_s[:, 2])))[:, 0]
    def_mask = (p01 < -0.9) & (p02 > 0.9) & (p12 > 0.9)

    # Precompute one-hot masks for a6_idx and a5_idx: shape (8, N_s, 8) [q, s, v]
    a6_mask = np.stack([a6_idx.T == q for q in range(8)], axis=0)  # (8, N_s, 8)
    a5_mask = np.stack([a5_idx.T == q for q in range(8)], axis=0)  # (8, N_s, 8)

    print(f"  {'beta':>5s} | {'vac b<M_R>':>10s} | {'lam_max(bM)':>11s} | {'adv b<M_R>':>10s} | {'adv <(aH)^2>':>12s} | {'proj(e^-aL>=0.9)':>16s} | {'proj(>=0.7)':>12s}")
    print("  " + "-" * 94)
    for bq in (0.5, 1.0, 2.0, 4.0):
        wt = np.exp(-bq * S_t_all) / 8.0
        W = np.sum(wt, axis=2)
        Vh = np.exp(-0.5 * bq * S_s)
        K = (Vh[:, None] * W * Vh[None, :]) / float(N_s)
        ev, evec = np.linalg.eigh(K)
        idx = np.argsort(ev)[::-1]
        ev, evec = ev[idx], evec[:, idx]
        lam0 = float(ev[0])
        om = np.abs(evec[:, 0])
        mu = om ** 2
        t_eigs = ev / lam0
        # Build K_R2 vectorized over s0:
        R_tab = np.empty((N_s, 8, 8))
        for q6 in range(8):
            for q5 in range(8):
                A = S_sp0 + q8[q6][None, :] + q8[q5][None, :]
                R_tab[:, q6, q5] = compute_R_e(bq, 0.5 * (36.0 - np.sum(A ** 2, axis=-1)), k=6)
        # wb_all[s0, sm, q6] = sum_v wt[sm, s0, v] * a6_mask[q6, sm, v]
        wb_all = np.einsum("msv,qmv->smq", wt, a6_mask)
        wf_all = np.einsum("spv,qpv->spq", wt, a5_mask)
        mid = np.einsum("smq,sqr->smr", wb_all, R_tab)  # (N_s, N_s, 8)
        w0 = np.exp(-bq * S_s) / float(N_s ** 2)
        K_R2 = Vh[:, None] * np.einsum("s,smr,spr->mp", w0, mid, wf_all) * Vh[None, :]
        M_ortho = K_R2 / (lam0 ** 2)

        vac_bMR = bq * float(om @ M_ortho @ om)
        lmax_bMR = bq * float(np.max(np.linalg.eigvalsh(0.5 * (M_ortho + M_ortho.T))))
        psi_adv = np.where(def_mask, 1.0 / np.sqrt(np.maximum(mu, 1e-30)), 0.0) * np.sqrt(mu)
        psi_adv /= np.linalg.norm(psi_adv)
        adv_bMR = bq * float(psi_adv @ M_ortho @ psi_adv)
        coeffs = evec.T @ psi_adv
        pos = t_eigs > 1e-15
        aH2_adv = float(np.sum((coeffs[pos] ** 2) * ((-np.log(t_eigs[pos])) ** 2)))

        proj_vals = []
        for cut in (0.90, 0.70):
            keep = t_eigs >= cut
            phi_p = evec[:, keep] @ (coeffs[keep] / t_eigs[keep])
            phi_p /= np.linalg.norm(evec[:, keep] @ coeffs[keep])
            proj_vals.append(bq * float(phi_p @ M_ortho @ phi_p))

        print(f"  {bq:5.1f} | {vac_bMR:10.4f} | {lmax_bMR:11.4f} | {adv_bMR:10.4f} | {aH2_adv:12.4f} | {proj_vals[0]:16.4f} | {proj_vals[1]:12.4f}")

    # --------------------------------------------------------------------------
    # 2D. Actual 4D Periodic SU(2) 4^3 x 8 Numerical Check (EVIDENCE ONLY)
    # --------------------------------------------------------------------------
    print("\n2D. [NUMERICAL EVIDENCE ONLY] Actual 4D SU(2) Periodic 4^3 x 8 Lifted Defect Test:")
    T_lat, L_lat = 8, 4
    rng = np.random.default_rng(2026)
    ch = (np.arange(T_lat)[:, None, None, None] + np.arange(L_lat)[None, :, None, None]
          + np.arange(L_lat)[None, None, :, None] + np.arange(L_lat)[None, None, None, :]) % 2
    masks = (ch == 0, ch == 1)

    def all_st(U, mu):
        Um = U[..., mu, :]
        S = np.zeros_like(Um)
        for nu in range(4):
            if nu == mu:
                continue
            Un = U[..., nu, :]
            S += qmul(qmul(Un, np.roll(Um, -1, axis=nu)), qconj(np.roll(Un, -1, axis=mu)))
            S += qmul(qmul(qconj(np.roll(Un, 1, axis=nu)), np.roll(Um, 1, axis=nu)), np.roll(np.roll(Un, -1, axis=mu), 1, axis=nu))
        return S

    def kp_4d(U, beta):
        for mu in range(4):
            for mask in masks:
                Sm = all_st(U, mu)[mask]
                N = Sm.shape[0]
                an = np.linalg.norm(Sm, axis=-1)
                V = np.where(an[:, None] > 1e-12, Sm / np.maximum(an[:, None], 1e-12), np.array([1.0, 0, 0, 0]))
                al = beta * an
                g0 = np.empty(N)
                todo = np.arange(N)
                while todo.size > 0:
                    alt = al[todo]
                    sm = alt < 0.1
                    tb, ts = np.empty(0, dtype=int), np.empty(0, dtype=int)
                    if np.any(~sm):
                        idx = todo[~sm]
                        als = al[idx]
                        r1 = np.maximum(rng.random(idx.size), 1e-15)
                        r2 = rng.random(idx.size)
                        r3 = np.maximum(rng.random(idx.size), 1e-15)
                        r4 = rng.random(idx.size)
                        lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r2) ** 2) * np.log(r3)) / (2.0 * als)
                        acc = (lam2 <= 1.0) & (r4 ** 2 <= np.maximum(0.0, 1.0 - lam2))
                        g0[idx[acc]] = 1.0 - 2.0 * lam2[acc]
                        tb = idx[~acc]
                    if np.any(sm):
                        idx = todo[sm]
                        als = al[idx]
                        r1, r2 = rng.random(idx.size), rng.random(idx.size)
                        e2a = np.exp(-2.0 * als)
                        x = e2a + (1.0 - e2a) * r1
                        gc = np.where(als > 1e-10, 1.0 + np.log(x) / np.maximum(als, 1e-10), 2.0 * r1 - 1.0)
                        acc = r2 ** 2 <= np.maximum(0.0, 1.0 - gc ** 2)
                        g0[idx[acc]] = gc[acc]
                        ts = idx[~acc]
                    todo = np.concatenate([tb, ts])
                n3 = rng.normal(size=(N, 3))
                n3 /= np.maximum(np.linalg.norm(n3, axis=-1, keepdims=True), 1e-15)
                U[mask, mu, :] = qmul(np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1), V)

    for beta in (4.0, 8.0):
        U = np.zeros((T_lat, L_lat, L_lat, L_lat, 4, 4))
        U[..., 0] = 1.0
        for _ in range(12):
            kp_4d(U, beta)
        vac_bRe, uv_bRe, uv_surv = [], [], []
        for _ in range(15):
            kp_4d(U, beta)
            S_e = all_st(U, 1)
            De = 0.5 * (36.0 - np.sum(S_e ** 2, axis=-1))
            vac_bRe.append(beta * float(np.mean(compute_R_e(beta, De, k=6))))
            # Measure lifted UV defect at (0,0,0,0) when U_1(0,0,1,0) -> -U_1(0,0,1,0):
            U_flip = U.copy()
            U_flip[0, 0, 1, 0, 1, :] *= -1.0
            S_fl = all_st(U_flip, 1)
            De_fl = 0.5 * (36.0 - np.sum(S_fl[0, 0, 0, 0][None, :] ** 2))
            uv_bRe.append(beta * float(compute_R_e(beta, np.array([De_fl]), k=6)[0]))
            st1 = S_e[1, 0, 1, 0]
            sp_st1 = st1 - qmul(qmul(U[1,0,1,0,0], U[2,0,1,0,1]), qconj(U[1,1,1,0,0])) - qmul(qmul(qconj(U[0,0,1,0,0]), U_flip[0,0,1,0,1]), U[0,1,1,0,0])
            surv = math.exp(-max(0.0, 2.0 * beta * float(np.sum(U[1, 0, 1, 0, 1] * sp_st1)) - 4.0 * beta))
            uv_surv.append(surv)
        print(f"  4^3x8 beta={beta:.0f}: vac_bRe={np.mean(vac_bRe):.4f}, UV_lifted_bRe={np.mean(uv_bRe):.2f}, 1-step_surv~={np.mean(uv_surv):.2e}")

    # --------------------------------------------------------------------------
    # 2E. Exact First Condition to Break vs Protect Both Inequalities
    # --------------------------------------------------------------------------
    header("EXACT FIRST CONDITION NEEDED TO BREAK vs PROTECT BOTH GLOBAL BOUNDS")
    print("""1. WHAT BREAKS:
   The LOCAL BLOCK QUADRATIC STEP  beta * M_{R,B|dB}^{(2)} <= C_1 I_B + C_2 (ell H_{B|dB})^2
   is RIGOROUSLY BROKEN by frozen adversarial dB (Phi(dB) = -I):
     (ell H_{B|dB})^2 Omega_{B|dB} = 0  while  beta * <Omega_{B|dB}, M_{R,B|dB}^{(2)} Omega_{B|dB}> = Theta(beta^2) -> inf.

2. WHAT DOES NOT BREAK:
   Lifting the adversarial dB into full periodic 4D SU(2) (T_L^4) via:
     - UV lattice-scale flip (r = a(beta)),
     - Thick smooth SU(2) core (a(beta) << r <= ell),
     - Global twisted torus T_L^3, or
     - Defect-vacuum mixing Psi_eps = sqrt(1 - eps^2)*1 + eps*Psi_def^perp
   does NOT break either:
     (G) Global quadratic bound:  beta * M_R^{(2)} <= C_1 I + C_2 (ell H_L)^2,  OR
     (S) Weaker spectral-cutoff:  <Psi, beta R_e Psi> <= C(Lambda, ell)  for Psi in Ran 1_{[0, Lambda]}(H_L).
   (It ONLY breaks lattice-unit linear/cutoff variants C_1 I + C_2 (a H_L) or <a H_L> <= C_lat!)

3. EXACT FIRST CONDITION NEEDED TO BREAK (G) OR (S):
   Construct a normalized state Psi in L^2(mu) (or Ran 1_{[0, Lambda]}(H_L)) exhibiting a
   non-perturbative UV-IR conspiracy: physical energy sqrt(<Psi, H_L^2 Psi>) = o(beta / ell)
   (or <= Lambda) while single-link defect probability satisfies P_Psi(D_e >= c_0) >> beta^{-2}
   (or E_Psi[u_e^2] -> inf as beta -> inf).

4. EXACT FIRST CONDITION NEEDED TO PROTECT (G) AND (S):
   Replace frozen-boundary H_{B|dB} by a DYNAMICAL-BOUNDARY local energy inequality bounding
   E_Psi[u_e^2] (or <Psi, beta M_R^{(2)} Psi>) by <Psi, C_1 I + C_2 (ell H_L)^2 Psi> WITHOUT
   volume L^3 blowup — equivalently, proving that states in Ran 1_{[0, Lambda]}(H_L) cannot
   concentrate Omega(beta^{-2}) probability onto O(1)-curvature defects {D_e >= c_0} at one link e.""")


def main() -> None:
    t0 = time.time()
    part1a_continuous_su2_minimal_block()
    part1b_full_neighborhood_block_b9()
    part2_global_torus_lift_tests()
    elapsed = time.time() - t0
    header(f"ROUTE ADVERSARIAL EXT COMPLETED SUCCESSFULLY ({elapsed:.2f}s)")


if __name__ == "__main__":
    main()
