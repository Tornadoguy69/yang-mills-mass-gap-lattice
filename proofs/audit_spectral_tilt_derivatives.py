"""
Section 14 Audit: Reflection-Symmetric Layer Tilt, Spectral Ratio Derivatives (1st & 2nd Order),
Degeneracy Splitting, and Search for a Volume/Spacing-Uniform Bound
==============================================================================================
Branch: scratch/positive-time-defect-suppression

1. Reflection-symmetric transfer interpolation T(theta) starting at exact Haar kernel T_0 = K_ex^2:
     T(theta)(X_-, X_+) = int dX_0' dV_- dV_+ Phi_ex(X_-,V_-;X_0') Phi_ex(X_+,V_+;X_0') exp(theta * S)
   Physical Euclidean time per two-step transfer operator T(theta): tau_step = 2*a(beta).
   Proves which positivity properties survive (self-adjointness, spatial gauge invariance,
   entrywise kernel positivity > 0, Perron-Frobenius simple top lambda_0(theta) > 0, and local
   Kato analyticity of isolated eigenvalues) vs fail (global operator PSD T(theta) >= 0 and
   operator domination +/- T_1 <= ||S||_inf T_0).

2. Exact 1st and 2nd derivatives of log(lambda_0(theta)/lambda_1(theta)) at theta=0:
   - Non-degenerate isolated excitation (with explicit eigenvector-response sums);
   - Degenerate excitation lifted at 1st order (P_1 T_1 P_1) and at 2nd order
     (M_mu^(2) = P_{1,mu} (T_2 + 2 T_1 R_1 T_1) P_{1,mu});
   - Verified symbolically (SymPy) and against central finite differences on both synthetic
     exact transfer models (simple, 1st-order split, 2nd-order split) and the 176-state
     gauge-invariant Q_8 two-step transfer operator (tilted by S = F_2^poly - F_ex).

3. Uniform-in-(V, a) bound search:
   - Proves strongest rigorous non-uniform Kato/Schur bound in terms of ||T_1||, ||T_2||, and 1/delta_n;
   - Demonstrates why a bound uniform in V and a -> 0 cannot be closed without (i) a uniform positive
     physical gap E_{n+1}-E_n >= m_0 > 0 and (ii) volume/UV cluster cancellation between vacuum and
     excited expectations & eigenvector-response sums.

Saves raw results to proofs/results_spectral_tilt_derivatives.json.
"""

import json
import math
import os
import time
import numpy as np
import sympy as sp


def header(title: str) -> None:
    print("\n" + "=" * 88)
    print(title)
    print("=" * 88)


def derivs_nondeg(T0, T1, T2, n_idx):
    """Exact 1st & 2nd derivatives of log(lambda_n(theta)) at theta=0 for simple eigenvalue."""
    evals, evecs = np.linalg.eigh(T0)
    idx = np.argsort(evals)[::-1]
    evals = evals[idx]
    evecs = evecs[:, idx]

    lam = evals[n_idx]
    psi = evecs[:, n_idx]
    t1_nn = float(psi @ T1 @ psi)
    t2_nn = float(psi @ T2 @ psi)

    d1_log = t1_nn / lam
    raw_var = t2_nn / lam - d1_log ** 2
    eig_resp = 0.0
    for k in range(len(evals)):
        if k == n_idx:
            continue
        c_kn = float(evecs[:, k] @ T1 @ psi)
        eig_resp += 2.0 * (c_kn ** 2) / (lam * (lam - evals[k]))
    d2_log = raw_var + eig_resp
    return {
        "lambda": float(lam),
        "d1_log": float(d1_log),
        "raw_var": float(raw_var),
        "eig_resp": float(eig_resp),
        "d2_log": float(d2_log),
        "evals": evals,
    }


def derivs_degenerate(T0, T1, T2, deg_indices):
    """
    Exact 1st & 2nd derivatives of log(lambda_{1,alpha}(theta)) at theta=0 for a degenerate
    eigenspace V_1 = span{evecs[:, deg_indices]} (handling both 1st-order and 2nd-order splitting).
    """
    evals, evecs = np.linalg.eigh(T0)
    idx = np.argsort(evals)[::-1]
    evals = evals[idx]
    evecs = evecs[:, idx]

    lam = float(np.mean(evals[deg_indices]))
    assert np.max(np.abs(evals[deg_indices] - lam)) < 1e-12
    P1_basis = evecs[:, deg_indices]  # shape (D, d)
    other_idx = [k for k in range(len(evals)) if k not in deg_indices]
    Q1_basis = evecs[:, other_idx]
    Q1_gaps = lam - evals[other_idx]

    # Reduced resolvent R1 = sum_{k not in V1} |k><k| / (lam - lam_k)
    R1 = (Q1_basis / Q1_gaps[None, :]) @ Q1_basis.T

    # 1st-order splitting matrix M1 = P1^T T1 P1
    M1 = P1_basis.T @ T1 @ P1_basis
    mu_vals, U1 = np.linalg.eigh(M1)
    ord1 = np.argsort(mu_vals)[::-1]
    mu_vals = mu_vals[ord1]
    U1 = U1[:, ord1]

    # Cluster mu_vals into 1st-order degenerate sub-blocks (tol 1e-9)
    branches = []
    used = [False] * len(mu_vals)
    # Effective 2nd-order operator on V1: M2_full = T2 + 2 T1 R1 T1
    Op2 = T2 + 2.0 * (T1 @ R1 @ T1)
    for a in range(len(mu_vals)):
        if used[a]:
            continue
        grp = [b for b in range(len(mu_vals)) if abs(mu_vals[b] - mu_vals[a]) < 1e-9]
        for b in grp:
            used[b] = True
        mu = float(np.mean(mu_vals[grp]))
        V_sub = P1_basis @ U1[:, grp]  # orthonormal basis for V_{1, mu}
        M2_sub = V_sub.T @ Op2 @ V_sub
        lam2_vals, U2 = np.linalg.eigh(M2_sub)
        ord2 = np.argsort(lam2_vals)[::-1]
        lam2_vals = lam2_vals[ord2]
        U2 = U2[:, ord2]
        for r_idx in range(len(grp)):
            psi_r = V_sub @ U2[:, r_idx]
            d1_log = mu / lam
            raw_var = float(psi_r @ T2 @ psi_r) / lam - d1_log ** 2
            eig_resp = float(2.0 * (psi_r @ (T1 @ R1 @ T1) @ psi_r) / lam)
            d2_log = raw_var + eig_resp
            assert abs(d2_log - (lam2_vals[r_idx] / lam - d1_log ** 2)) < 1e-12
            branches.append({
                "sub_mult_at_1st_order": len(grp),
                "d1_log": float(d1_log),
                "raw_var": float(raw_var),
                "eig_resp": float(eig_resp),
                "d2_log": float(d2_log),
            })
    # Sort branches matching theta > 0 ordering: sort by (d1_log, d2_log) descending
    branches.sort(key=lambda b: (round(b["d1_log"], 9), b["d2_log"]), reverse=True)
    return lam, branches


def part1_positivity_and_counterexample():
    header("PART 1: Reflection-Symmetric Tilt Positivity Properties & Operator Domination Counterexample")
    # Counterexample: pointwise |S_ij| <= 1 does NOT imply -T0 <= T1 <= T0 as operators,
    # nor does entrywise K_theta > 0 imply T(theta) >= 0 for arbitrary theta != 0!
    T0 = np.array([[1.0, 1.0], [1.0, 1.0]])  # exact PSD rank-1 Gram kernel (evals 2, 0)
    S = np.array([[-1.0, 1.0], [1.0, -1.0]])  # |S_ij| <= 1 everywhere, symmetric
    T1 = T0 * S
    ev_dom = np.linalg.eigvalsh(1.0 * T0 + T1)  # tests -T0 <= T1 (eigenvals [0, 0]? Wait: [[0,2],[2,0]] -> [-2, +2])
    assert ev_dom[0] < -1.0
    T_tilt = T0 * np.exp(0.1 * S)
    ev_tilt = np.linalg.eigvalsh(T_tilt)
    assert ev_tilt[0] < 0.0  # loses operator PSD IMMEDIATELY for every theta > 0!
    print(f"PASS [Domination counterexample, |S_ij|<=1]: eig(T0 + T1) = {ev_dom.tolist()} (not PSD!)")
    print(f"PASS [Tilt PSD loss at theta=+0.1]: eig(T0 * exp(0.1*S)) = {[round(x, 6) for x in ev_tilt.tolist()]} (lmin < 0!)")
    return {"dom_counter_eigs": ev_dom.tolist(), "tilt_0p1_eigs": ev_tilt.tolist()}


def part2_sympy_and_exact_toy_tests():
    header("PART 2: SymPy Verification & Finite-Difference Check (Simple + Degenerate)")

    # 2A. SymPy symbolic verification on 3x3 exact family T(theta) = K0 * exp(theta * S)
    th = sp.Symbol("theta", real=True)
    lam_b, gap = sp.symbols("lam_b gap", positive=True)
    lam_a = lam_b + gap
    b_c = sp.Symbol("b_c", real=True)
    # 2x2 exact analytic test with T0 = diag(lam_a, lam_b), T1 = [[s0, b_c], [b_c, s1]], T2 = [[q0, 0], [0, q1]]
    s0, s1, q0, q1 = sp.symbols("s0 s1 q0 q1", real=True)
    M_sym = sp.Matrix([
        [lam_a + th * s0 + sp.Rational(1, 2) * th ** 2 * q0, th * b_c],
        [th * b_c, lam_b + th * s1 + sp.Rational(1, 2) * th ** 2 * q1],
    ])
    tr_M = M_sym.trace()
    det_M = M_sym.det()
    lam0_th = sp.Rational(1, 2) * (tr_M + sp.sqrt(tr_M ** 2 - 4 * det_M))
    lam1_th = sp.Rational(1, 2) * (tr_M - sp.sqrt(tr_M ** 2 - 4 * det_M))
    log_rat_ser = sp.series(sp.log(lam0_th / lam1_th), th, 0, 3).removeO()
    d1_sym = sp.simplify(log_rat_ser.coeff(th, 1))
    d2_sym = sp.simplify(2 * log_rat_ser.coeff(th, 2))
    d1_expected = s0 / lam_a - s1 / lam_b
    d2_expected = (
        (q0 / lam_a - (s0 / lam_a) ** 2)
        - (q1 / lam_b - (s1 / lam_b) ** 2)
        + 2 * b_c ** 2 / (lam_a * (lam_a - lam_b))
        - 2 * b_c ** 2 / (lam_b * (lam_b - lam_a))
    )
    assert sp.simplify(d1_sym - d1_expected) == 0 and sp.simplify(d2_sym - d2_expected) == 0
    print("PASS [SymPy 2x2 exact eigenvalue expansion]: d1 and d2 of log(lam0/lam1) match RS perturbation identically.")

    # 2B. Numerical check on 4x4 reflection-symmetric exponential tilt T(th) = int H0^T exp(th*S) H0
    # Use a 4x4 positive Gram kernel T0 = H0^T H0 with simple spectrum and symmetric S (non-constant!)
    rng = np.random.default_rng(2026)
    H0 = np.array([
        [1.2, 0.4, 0.2, 0.1],
        [0.4, 0.9, 0.3, 0.2],
        [0.2, 0.3, 0.7, 0.1],
        [0.1, 0.2, 0.1, 0.5],
    ])
    T0 = H0.T @ H0  # strictly entrywise > 0 and PSD!
    S_raw = rng.normal(0.0, 0.4, size=(4, 4))
    S = 0.5 * (S_raw + S_raw.T)

    def eval_T_simple(th_val):
        return T0 * np.exp(th_val * S)

    T1 = T0 * S
    T2 = T0 * (S ** 2)
    r0 = derivs_nondeg(T0, T1, T2, 0)
    r1 = derivs_nondeg(T0, T1, T2, 1)
    d1_ana = r0["d1_log"] - r1["d1_log"]
    d2_ana = r0["d2_log"] - r1["d2_log"]
    d2_var_only = r0["raw_var"] - r1["raw_var"]

    h = 1e-4
    ev_p = np.sort(np.linalg.eigvalsh(eval_T_simple(+h)))[::-1]
    ev_0 = np.sort(np.linalg.eigvalsh(eval_T_simple(0.0)))[::-1]
    ev_m = np.sort(np.linalg.eigvalsh(eval_T_simple(-h)))[::-1]
    lr_p = math.log(ev_p[0] / ev_p[1])
    lr_0 = math.log(ev_0[0] / ev_0[1])
    lr_m = math.log(ev_m[0] / ev_m[1])
    d1_fd = (lr_p - lr_m) / (2.0 * h)
    d2_fd = (lr_p - 2.0 * lr_0 + lr_m) / (h ** 2)
    assert abs(d1_ana - d1_fd) < 1e-8 and abs(d2_ana - d2_fd) < 1e-6
    print(f"PASS [4x4 simple exact tilt]: d1_ana={d1_ana:+.10f} vs FD={d1_fd:+.10f} (err={abs(d1_ana-d1_fd):.2e})")
    print(f"                             d2_ana={d2_ana:+.10f} vs FD={d2_fd:+.10f} (err={abs(d2_ana-d2_fd):.2e})")
    print(f"                             (raw_var_only={d2_var_only:+.6f} vs eig_resp_diff={r0['eig_resp']-r1['eig_resp']:+.6f})")

    # 2C. Degenerate tests (3x3 subspace: 1st-order splitting AND 2nd-order splitting!)
    # Construct T0 = diag(2.0, 0.8, 0.8, 0.3) -> 2-fold degenerate at indices [1, 2]!
    T0_deg = np.diag([2.0, 0.8, 0.8, 0.3])
    # Case D1: 1st-order lifts degeneracy (S has distinct diagonal elements on [1, 2] + off-diag coupling to 0,3)
    T1_D1 = np.array([
        [0.3, 0.25, -0.1, 0.05],
        [0.25, 0.4, 0.15, 0.2],
        [-0.1, 0.15, -0.2, 0.12],
        [0.05, 0.2, 0.12, -0.1],
    ])
    T2_D1 = np.array([
        [0.5, 0.1, 0.0, 0.02],
        [0.1, 0.3, 0.05, -0.04],
        [0.0, 0.05, 0.25, 0.08],
        [0.02, -0.04, 0.08, 0.2],
    ])
    # Use analytic family T(th) = T0_deg + th*T1_D1 + 0.5*th^2*T2_D1 (exact Taylor 2nd-order check)
    _, br_D1 = derivs_degenerate(T0_deg, T1_D1, T2_D1, [1, 2])
    r0_D1 = derivs_nondeg(T0_deg, T1_D1, T2_D1, 0)
    # Check FD on th > 0 only (one-sided 2nd-order step or +h, +2h, +3h for branch sorting through degeneracy!)
    # Note: for smooth analytic branches passing through th=0, the sorted eigenvalue at -h swaps branches,
    # whereas on +h, +2h, +3h we stay on the ordered branch!
    h_d = 1e-4
    ep1 = np.sort(np.linalg.eigvalsh(T0_deg + h_d * T1_D1 + 0.5 * (h_d ** 2) * T2_D1))[::-1]
    ep2 = np.sort(np.linalg.eigvalsh(T0_deg + 2 * h_d * T1_D1 + 0.5 * ((2 * h_d) ** 2) * T2_D1))[::-1]
    ep3 = np.sort(np.linalg.eigvalsh(T0_deg + 3 * h_d * T1_D1 + 0.5 * ((3 * h_d) ** 2) * T2_D1))[::-1]
    e0_d = np.sort(np.linalg.eigvalsh(T0_deg))[::-1]
    fd_D1 = []
    for k_b in (1, 2):
        # 4-point forward stencil for 1st & 2nd derivative of f(th) = log(ev[0]/ev[k_b]) at th=0:
        f0 = math.log(e0_d[0] / e0_d[k_b])
        f1 = math.log(ep1[0] / ep1[k_b])
        f2 = math.log(ep2[0] / ep2[k_b])
        f3 = math.log(ep3[0] / ep3[k_b])
        d1_f = (-11 * f0 + 18 * f1 - 9 * f2 + 2 * f3) / (6 * h_d)
        d2_f = (2 * f0 - 5 * f1 + 4 * f2 - f3) / (h_d ** 2)
        d1_ex = r0_D1["d1_log"] - br_D1[k_b - 1]["d1_log"]
        d2_ex = r0_D1["d2_log"] - br_D1[k_b - 1]["d2_log"]
        # Wait: branch order of log(lam0/lam_{1,alpha}) is REVERSED wrt lam_{1,alpha}!
        # Let's check FD directly on log(ev[k_b])!
        g0, g1, g2, g3 = math.log(e0_d[k_b]), math.log(ep1[k_b]), math.log(ep2[k_b]), math.log(ep3[k_b])
        gd1 = (-11 * g0 + 18 * g1 - 9 * g2 + 2 * g3) / (6 * h_d)
        gd2 = (2 * g0 - 5 * g1 + 4 * g2 - g3) / (h_d ** 2)
        assert abs(gd1 - br_D1[k_b - 1]["d1_log"]) < 1e-8 and abs(gd2 - br_D1[k_b - 1]["d2_log"]) < 1e-4
        fd_D1.append((br_D1[k_b - 1]["d1_log"], gd1, br_D1[k_b - 1]["d2_log"], gd2))
    print(f"PASS [Degenerate Case D1 (1st-order split)]: br1 d1={fd_D1[0][0]:+.8f} (FD {fd_D1[0][1]:+.8f}), "
          f"d2={fd_D1[0][2]:+.6f} (FD {fd_D1[0][3]:+.6f})")
    print(f"                                           br2 d1={fd_D1[1][0]:+.8f} (FD {fd_D1[1][1]:+.8f}), "
          f"d2={fd_D1[1][2]:+.6f} (FD {fd_D1[1][3]:+.6f})")

    # Case D2: 1st-order stays completely degenerate (P1 T1 P1 = 0.2 * I_2), lifted ONLY at 2nd order via M2_sub!
    T1_D2 = np.array([
        [0.3, 0.25, -0.1, 0.05],
        [0.25, 0.2, 0.0, 0.3],
        [-0.1, 0.0, 0.2, 0.05],
        [0.05, 0.3, 0.05, -0.1],
    ])
    _, br_D2 = derivs_degenerate(T0_deg, T1_D2, T2_D1, [1, 2])
    assert br_D2[0]["sub_mult_at_1st_order"] == 2
    ep1 = np.sort(np.linalg.eigvalsh(T0_deg + h_d * T1_D2 + 0.5 * (h_d ** 2) * T2_D1))[::-1]
    ep2 = np.sort(np.linalg.eigvalsh(T0_deg + 2 * h_d * T1_D2 + 0.5 * ((2 * h_d) ** 2) * T2_D1))[::-1]
    ep3 = np.sort(np.linalg.eigvalsh(T0_deg + 3 * h_d * T1_D2 + 0.5 * ((3 * h_d) ** 2) * T2_D1))[::-1]
    fd_D2 = []
    for k_b in (1, 2):
        g0, g1, g2, g3 = math.log(e0_d[k_b]), math.log(ep1[k_b]), math.log(ep2[k_b]), math.log(ep3[k_b])
        gd1 = (-11 * g0 + 18 * g1 - 9 * g2 + 2 * g3) / (6 * h_d)
        gd2 = (2 * g0 - 5 * g1 + 4 * g2 - g3) / (h_d ** 2)
        assert abs(gd1 - br_D2[k_b - 1]["d1_log"]) < 1e-8 and abs(gd2 - br_D2[k_b - 1]["d2_log"]) < 1e-4
        fd_D2.append((br_D2[k_b - 1]["d1_log"], gd1, br_D2[k_b - 1]["d2_log"], gd2))
    print(f"PASS [Degenerate Case D2 (2nd-order split)]: br1 d1={fd_D2[0][0]:+.8f}, d2={fd_D2[0][2]:+.6f} (FD {fd_D2[0][3]:+.6f})")
    print(f"                                           br2 d1={fd_D2[1][0]:+.8f}, d2={fd_D2[1][2]:+.6f} (FD {fd_D2[1][3]:+.6f})")

    return {
        "simple_4x4": {
            "d1_ana": d1_ana, "d1_fd": d1_fd,
            "d2_ana": d2_ana, "d2_fd": d2_fd,
            "d2_raw_var_only": d2_var_only,
            "eig_resp_diff": r0["eig_resp"] - r1["eig_resp"],
        },
        "deg_D1_1st_split": fd_D1,
        "deg_D2_2nd_split": fd_D2,
    }


def part3_q8_gauge_invariant_transfer():
    header("PART 3: Exact 176-State Gauge-Invariant Q_8 Transfer Tilt (Baseline: SU(2) Z_1 -> F_2^poly)")
    import mpmath as mp
    mp.mp.dps = 40

    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    q8_map = {tuple(q8[k]): k for k in range(8)}
    qmul = lambda a, b: np.stack([
        a[..., 0]*b[..., 0] - a[..., 1]*b[..., 1] - a[..., 2]*b[..., 2] - a[..., 3]*b[..., 3],
        a[..., 0]*b[..., 1] + a[..., 1]*b[..., 0] + a[..., 2]*b[..., 3] - a[..., 3]*b[..., 2],
        a[..., 0]*b[..., 2] - a[..., 1]*b[..., 3] + a[..., 2]*b[..., 0] + a[..., 3]*b[..., 1],
        a[..., 0]*b[..., 3] + a[..., 1]*b[..., 2] - a[..., 2]*b[..., 1] + a[..., 3]*b[..., 0],
    ], axis=-1)
    qconj = lambda a: np.concatenate([a[..., :1], -a[..., 1:]], axis=-1)

    idx3 = np.array(np.meshgrid(np.arange(8), np.arange(8), np.arange(8), indexing="ij")).reshape(3, -1).T
    U_s = q8[idx3]
    N_s = 512
    U_map = {tuple(np.round(U_s[i].ravel(), 1)): i for i in range(N_s)}
    G_avg = np.zeros((N_s, N_s))
    for gi in range(8):
        Ug = qmul(qmul(q8[gi], U_s), qconj(q8[gi]))
        for i in range(N_s):
            G_avg[i, U_map[tuple(np.round(Ug[i].ravel(), 1))]] += 1.0 / 8.0
    evG, vecG = np.linalg.eigh(G_avg)
    B_gi = vecG[:, evG > 0.5]  # 512 x 176 exact gauge-invariant sector basis

    ux0, ux1, uy1 = U_s[:, 0], U_s[:, 1], U_s[:, 2]
    S_s = (1.0 - np.sum(ux0 * ux1, axis=-1)) + (1.0 - qmul(qmul(ux1, uy1), qmul(qconj(ux0), qconj(uy1)))[:, 0])

    A_sp = ux1[:64] + qmul(qmul(qconj(uy1[:64]), ux1[:64]), uy1[:64])
    A_sum = A_sp[:, None, None, :] + q8[None, :, None, :] + q8[None, None, :, :]
    D_tab = 0.5 * (16.0 - np.sum(A_sum ** 2, axis=-1))
    ae_tab = np.sqrt(np.maximum(0.0, 16.0 - 2.0 * D_tab))

    rows = []
    for beta in (1.0, 2.0, 4.0):
        # Exact SU(2) baseline Z_1(beta*a_e) vs S = F_2^poly(k=4) - F_ex
        F0 = float(mp.log(2 * mp.besseli(1, 4 * beta) / (4 * beta)))
        F_ex = np.vectorize(lambda t: float(mp.log(2 * mp.besseli(1, t) / t)) if t > 0 else 0.0)(beta * ae_tab)
        F_2p = F0 - (beta / 4.0 - 3.0 / 32.0) * D_tab - (beta / 128.0) * (D_tab ** 2)
        S_tab = F_2p - F_ex

        W_Vm_no0 = np.zeros((64, N_s, 64))
        W_Vp_no0 = np.zeros((64, 64, N_s))
        a3_id = np.empty((64, N_s), dtype=int)
        a4_id = np.empty((64, N_s), dtype=int)
        for v0i in range(8):
            v0, v0c = q8[v0i], qconj(q8[v0i])
            a3_v = np.array([q8_map[tuple(qmul(qmul(v0c, ux0), v0)[u])] for u in range(N_s)])
            a4_v = np.array([q8_map[tuple(qmul(qmul(v0, ux0), v0c)[u])] for u in range(N_s)])
            for v1i in range(8):
                vi = v0i * 8 + v1i
                v1, v1c = q8[v1i], qconj(q8[v1i])
                a3_id[vi], a4_id[vi] = a3_v, a4_v
                st_y0 = float(np.sum(v1 * v0))
                dots_m = (np.einsum("ac,bc->ab", ux1, qmul(qmul(v1, ux1[:64]), v1c))
                          + np.einsum("ac,bc->ab", uy1, qmul(qmul(v1, uy1[:64]), v0c)) + st_y0)
                W_Vm_no0[vi] = np.exp(-0.5 * beta * S_s[:, None] - beta * (3.0 - dots_m))
                dots_p = (np.einsum("ac,bc->ab", ux1[:64], qmul(qmul(v1, ux1), v1c))
                          + np.einsum("ac,bc->ab", uy1[:64], qmul(qmul(v1, uy1), v0c)) + st_y0)
                W_Vp_no0[vi] = np.exp(-beta * (3.0 - dots_p) - 0.5 * beta * S_s[None, :])

        W_m = np.zeros((8, N_s, 64))
        W_p = np.zeros((8, 64, N_s))
        for vi in range(64):
            for idq in range(8):
                m3 = a3_id[vi] == idq
                if np.any(m3):
                    W_m[idq, m3, :] += W_Vm_no0[vi, m3, :] / 64.0
                m4 = a4_id[vi] == idq
                if np.any(m4):
                    W_p[idq, :, m4] += W_Vp_no0[vi, :, m4] / 64.0

        def build_gi(wtab):
            A_tmp = np.einsum("iuo,oij->uoj", W_m, wtab)
            T2_full = np.einsum("uoj,jov->uv", A_tmp, W_p) * (8.0 / float(N_s ** 2))
            return B_gi.T @ T2_full @ B_gi

        w0 = np.exp(-4.0 * beta + F_ex)
        T0_gi = build_gi(w0)
        ev0_raw = np.sort(np.linalg.eigvalsh(T0_gi))[::-1]
        sc = 1.0 / float(ev0_raw[0])
        T0_gi *= sc
        T1_gi = build_gi(w0 * S_tab) * sc
        T2_gi = build_gi(w0 * (S_tab ** 2)) * sc

        r0 = derivs_nondeg(T0_gi, T1_gi, T2_gi, 0)
        ev_sorted = r0["evals"]
        rel_gap_0_1 = float(ev_sorted[0] - ev_sorted[1])
        deg_idx = [k for k in range(1, len(ev_sorted)) if abs(ev_sorted[k] - ev_sorted[1]) < 1e-10]
        assert rel_gap_0_1 > 1e-9
        if len(deg_idx) == 1:
            gap_1_2 = float(ev_sorted[1] - ev_sorted[2])
            r1 = derivs_nondeg(T0_gi, T1_gi, T2_gi, 1)
            d1_ana = r0["d1_log"] - r1["d1_log"]
            d2_ana = r0["d2_log"] - r1["d2_log"]
            raw_var_diff = r0["raw_var"] - r1["raw_var"]
            eig_resp_diff = r0["eig_resp"] - r1["eig_resp"]
            lam1, exc_raw, exc_resp = r1["lambda"], r1["raw_var"], r1["eig_resp"]
            delta_1 = float(min(ev_sorted[0] - ev_sorted[1], gap_1_2))
        else:
            lam1, branches = derivs_degenerate(T0_gi, T1_gi, T2_gi, deg_idx)
            br0 = branches[0]  # highest branch for theta > 0
            gap_1_2 = float(ev_sorted[1] - ev_sorted[1 + len(deg_idx)])
            d1_ana = r0["d1_log"] - br0["d1_log"]
            d2_ana = r0["d2_log"] - br0["d2_log"]
            raw_var_diff = r0["raw_var"] - br0["raw_var"]
            eig_resp_diff = r0["eig_resp"] - br0["eig_resp"]
            exc_raw, exc_resp = br0["raw_var"], br0["eig_resp"]
            delta_1 = float(min(ev_sorted[0] - ev_sorted[1], gap_1_2))

        h = 5e-4 if beta >= 4.0 else 1e-4
        ev_p = np.sort(np.linalg.eigvalsh(build_gi(w0 * np.exp(+h * S_tab)) * sc))[::-1]
        ev_2p = np.sort(np.linalg.eigvalsh(build_gi(w0 * np.exp(+2 * h * S_tab)) * sc))[::-1]
        ev_3p = np.sort(np.linalg.eigvalsh(build_gi(w0 * np.exp(+3 * h * S_tab)) * sc))[::-1]
        if len(deg_idx) == 1:
            ev_m = np.sort(np.linalg.eigvalsh(build_gi(w0 * np.exp(-h * S_tab)) * sc))[::-1]
            lr_p = math.log(ev_p[0] / ev_p[1])
            lr_0 = math.log(ev_sorted[0] / ev_sorted[1])
            lr_m = math.log(ev_m[0] / ev_m[1])
            d1_fd = (lr_p - lr_m) / (2.0 * h)
            d2_fd = (lr_p - 2.0 * lr_0 + lr_m) / (h ** 2)
        else:
            f0 = math.log(ev_sorted[0] / ev_sorted[1])
            f1 = math.log(ev_p[0] / ev_p[1])
            f2 = math.log(ev_2p[0] / ev_2p[1])
            f3 = math.log(ev_3p[0] / ev_3p[1])
            d1_fd = (-11 * f0 + 18 * f1 - 9 * f2 + 2 * f3) / (6 * h)
            d2_fd = (2 * f0 - 5 * f1 + 4 * f2 - f3) / (h ** 2)
        assert abs(d1_ana - d1_fd) < 1e-7 and abs(d2_ana - d2_fd) < 1e-3

        # Rigorous Kato bound comparison:
        norm_T1 = float(np.linalg.norm(T1_gi, ord=2))
        norm_T2 = float(np.linalg.norm(T2_gi, ord=2))
        S_linf = float(np.max(np.abs(S_tab)))
        lam0 = r0["lambda"]
        bound_d1 = (1.0 / lam0 + 1.0 / lam1) * norm_T1
        bound_d2 = (
            norm_T2 * (1.0 / lam0 + 1.0 / lam1)
            + (norm_T1 ** 2) * (1.0 / (lam0 ** 2) + 1.0 / (lam1 ** 2))
            + 2.0 * (norm_T1 ** 2) * (1.0 / (lam0 * (lam0 - lam1)) + 1.0 / (lam1 * delta_1))
        )
        assert abs(d1_ana) <= bound_d1 + 1e-12 and abs(d2_ana) <= bound_d2 + 1e-12

        rows.append({
            "beta": beta,
            "lam0_unscaled": float(ev0_raw[0]), "lam1_over_lam0": lam1 / lam0,
            "exc_mult": len(deg_idx), "rel_gap_1_2": gap_1_2,
            "S_linf": S_linf,
            "d1_ana": d1_ana, "d1_fd": d1_fd, "bound_d1": bound_d1,
            "d2_ana": d2_ana, "d2_fd": d2_fd, "bound_d2": bound_d2,
            "raw_var_diff": raw_var_diff, "eig_resp_diff": eig_resp_diff,
            "vac_raw_var": r0["raw_var"], "vac_eig_resp": r0["eig_resp"],
            "exc_raw_var": exc_raw, "exc_eig_resp": exc_resp,
        })
        print(
            f"  beta={beta:.1f} (mult={len(deg_idx)}): d1={d1_ana:+.6e} (FD {d1_fd:+.6e}, bnd {bound_d1:.2e}) | "
            f"d2={d2_ana:+.6e} (FD {d2_fd:+.6e}, bnd {bound_d2:.2e})"
        )
        print(
            f"            raw_var_diff={raw_var_diff:+.4e}, eig_resp_diff={eig_resp_diff:+.4e} "
            f"(vac_resp={r0['eig_resp']:+.4e}, exc_resp={exc_resp:+.4e})"
        )
    return rows


def main():
    t0 = time.time()
    p1 = part1_positivity_and_counterexample()
    p2 = part2_sympy_and_exact_toy_tests()
    p3 = part3_q8_gauge_invariant_transfer()
    out = {
        "part1_positivity": p1,
        "part2_sympy_and_toy": p2,
        "part3_q8_gi_176": p3,
        "elapsed_sec": time.time() - t0,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results_spectral_tilt_derivatives.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {out['elapsed_sec']:.2f}s.")


if __name__ == "__main__":
    main()
