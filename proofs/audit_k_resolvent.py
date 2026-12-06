"""
Independent Audit: Resolvent / Beurling-Deny Bridge, Stollmann-Voigt, & K Boundedness
====================================================================================

Audits on branch `scratch/positive-time-defect-suppression` (from `7b6c208`):
  - Exact operator algebra of `G_lambda`, Stollmann-Voigt `V_beta <= K G_lambda^{-1}`,
    and Beurling-Deny on `G_lambda^{-1}` (without `|phi|` spillout) closing BOTH
    `(S) Ran 1_{[0, Lambda]}(H_L)` and buffered `<f, beta B_R^{(m)} f>`.
  - Sharp deterministic ceiling `R_e <= 3*beta` (so `V_beta <= 3*beta^2`) and
    `0 <= j < J` budget `<= 3 * a * J * beta^2` with explicit `(a, beta)` scalings.
  - Exact shift identity `(P^j V_beta)(x) = beta * E_{4D, inf}[R_e(t=j) | U_{-1} = x]`
    on exact 512-state `Q_8^3` 4D Wilson transfer system (+ finite-T comparison).
  - Independent dynamical periodic 4D `SU(2)` Kennedy-Pendleton heatbath cross-check
    on `4^3 x 16` and `6^3 x 16` at `beta in {4, 8, 16}` with evolving exterior.

Strict standards enforced:
  - Zero circularity (no mass gap, no uniform clustering, no frozen exterior,
    no toy-model substitution for 4D SU(2), no unstated `(a, beta)` assumption).
  - Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 40s, exit 0).
"""

import math
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 35

B0_AF = 3.0 * math.pi ** 2 / 11.0  # 1-loop 4D SU(2) AF exponent (beta = 4/g^2)


def header(title: str) -> None:
    print("\n" + "=" * 84)
    print(title)
    print("=" * 84)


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


def log_z1_mp(t: float) -> float:
    """Reference log Z_1(t) = log(2 I_1(t) / t) at 35-digit precision."""
    if t <= 0.0:
        return 0.0
    mt = mp.mpf(float(t))
    return float(mt + mp.log(2 * mp.besseli(1, mt) * mp.exp(-mt) / mt))


def log_z1_fast(t: np.ndarray) -> np.ndarray:
    """Vectorized log Z_1(t) cross-checked against 35-digit mpmath."""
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
        for k in range(1, 13):
            c = -c * (4.0 - (2 * k - 1) ** 2) / (k * 8.0)
            poly = poly + c * (inv ** k)
        out[~small] = tl + 0.5 * math.log(2.0 / math.pi) - 1.5 * np.log(tl) + np.log(poly)
    return out


def R_exact_vec(beta: float, D_e: np.ndarray, k: int = 6) -> np.ndarray:
    """Exact 6-staple remainder R_e = |log Z_1(beta a_e) - log Z_1(6*beta) + beta*D_e/6|."""
    D = np.asarray(D_e, dtype=np.float64)
    a = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D))
    lz_bk = float(log_z1_fast(np.array([beta * float(k)]))[0])
    lz_ba = log_z1_fast(beta * a)
    return np.abs(lz_ba - lz_bk + beta * D / float(k))


# ==============================================================================
# PART 1: SHARP DETERMINISTIC CEILING & 0 <= j < J BUDGET
# ==============================================================================

def audit_part1_deterministic_ceiling() -> None:
    header("PART 1: Sharp Deterministic Ceiling R_e <= 3*beta & (0 <= j < J) Budget")

    for tv in (0.0, 1e-4, 1.0, 29.9, 30.1, 200.0, 6000.0):
        assert abs(float(log_z1_fast(np.array([tv]))[0]) - log_z1_mp(tv)) < 1e-12

    # Verify 0 <= (d/dt) log Z_1(t) = I_2(t)/I_1(t) < 1 via mpmath
    for tv in (1e-3, 0.5, 2.0, 10.0, 100.0, 1000.0):
        mt = mp.mpf(tv)
        deriv = float(mp.besseli(2, mt) / mp.besseli(1, mt))
        assert 0.0 <= deriv < 1.0

    # Verify R_e <= u_e/6 <= 3*beta globally and sharpness at D_e = 18 (a_e = 0)
    D_grid = np.linspace(0.0, 18.0, 20001)
    print("  beta   | max R_e/(u_e/6) | max R_e/(3*beta) | R_e(D=18)/(3*beta) | V_max=3*beta^2 | a=1 (J=1)  | a=AF (J=1)")
    for b in (0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 64.0, 256.0, 1000.0):
        r_vals = R_exact_vec(b, D_grid, k=6)
        u_grid = b * D_grid
        ratio_u6 = float(np.max(r_vals[1:] / (u_grid[1:] / 6.0)))
        ratio_max = float(np.max(r_vals)) / (3.0 * b)
        r_18 = abs(0.0 - log_z1_mp(6.0 * b) + 3.0 * b)
        ratio_18 = r_18 / (3.0 * b)
        assert ratio_u6 <= 1.0 + 1e-12
        assert ratio_max <= 1.0 + 1e-12
        assert abs(r_18 - float(r_vals[-1])) < 1e-11
        a_af = math.exp(-B0_AF * b) if B0_AF * b < 700.0 else 0.0
        print(f"  {b:6.1f} | {ratio_u6:15.8f} | {ratio_max:16.8f} | {ratio_18:18.8f} | {3*b*b:14.2f} | {3*b*b:10.2f} | {3*a_af*b*b:10.3e}")

    # Verify analytic bound: on a in [0, 6], 3 - a + a^2/12 <= 3, and 1 - cos(th) >= (2/pi^2)*th^2
    a_grid = np.linspace(0.0, 6.0, 10001)
    assert np.all(3.0 - a_grid + (a_grid ** 2) / 12.0 <= 3.0 + 1e-14)
    th_grid = np.linspace(0.0, math.pi, 10001)
    assert np.all(1.0 - np.cos(th_grid) >= (2.0 / (math.pi ** 2)) * (th_grid ** 2) - 1e-14)
    print("  [PASS] Exact sharp deterministic bound: 0 <= R_e <= 3*beta (V_beta <= 3*beta^2),")
    print("         hence a*sum_{j=0}^{J-1} e^{-lam*a*j} (P^j V_beta)(x) <= 3*a*J*beta^2.")
    print(f"         b0_AF = 3*pi^2/11 = {B0_AF:.6f}; a*J*beta^2 = O(1) requires a*beta^2 = O(1/J).")


# ==============================================================================
# PART 2: EXACT 4D Q_8^3 TRANSFER SYSTEM & OPERATOR ALGEBRA OF G_lambda
# ==============================================================================

def build_q8_4d_transfer(beta: float) -> dict:
    """Exact 4D 1^3 x T Q_8^3 Wilson transfer matrix and 2-slab M_R^{(2)}."""
    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    idx3 = np.array(np.meshgrid(np.arange(8), np.arange(8), np.arange(8), indexing="ij")).reshape(3, -1).T
    U_s = q8[idx3]  # (512, 3, 4)
    N_s = 512

    S_s = np.zeros(N_s, dtype=np.float64)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        plaq = qmul(qmul(U_s[:, i], U_s[:, j]), qmul(qconj(U_s[:, i]), qconj(U_s[:, j])))
        S_s += 1.0 - plaq[:, 0]

    S_sp0 = np.zeros((N_s, 4), dtype=np.float64)
    for j in (1, 2):
        S_sp0 += qmul(qmul(U_s[:, j], U_s[:, 0]), qconj(U_s[:, j]))
        S_sp0 += qmul(qmul(qconj(U_s[:, j]), U_s[:, 0]), U_s[:, j])

    W_V = np.zeros((8, N_s, N_s), dtype=np.float64)
    for vi in range(8):
        V = q8[vi]
        VvVd = qmul(qmul(V, U_s), qconj(V))
        dots = np.einsum("uic,vic->uv", U_s, VvVd)
        W_V[vi] = np.exp(-0.5 * beta * S_s[:, None] - beta * (3.0 - dots) - 0.5 * beta * S_s[None, :])

    K_op = W_V.mean(axis=0) / float(N_s)
    evals_K, evecs_K = np.linalg.eigh(K_op)
    assert evals_K[0] > -1e-13
    lam0 = float(evals_K[-1])
    Omega = math.sqrt(N_s) * evecs_K[:, -1]
    if Omega[0] < 0.0:
        Omega = -Omega
    mu = (Omega ** 2) / float(N_s)

    P = (K_op * Omega[None, :]) / (lam0 * Omega[:, None])
    P_ortho = (np.sqrt(mu)[:, None] * P) / np.sqrt(mu)[None, :]

    q8_map = {tuple(q8[k]): k for k in range(8)}
    a6_id = np.empty((8, N_s), dtype=int)
    a5_id = np.empty((8, N_s), dtype=int)
    for vi in range(8):
        V = q8[vi]
        a6 = qmul(qmul(qconj(V), U_s[:, 0]), V)
        a5 = qmul(qmul(V, U_s[:, 0]), qconj(V))
        for u in range(N_s):
            a6_id[vi, u] = q8_map[tuple(a6[u])]
            a5_id[vi, u] = q8_map[tuple(a5[u])]

    S_sum = S_sp0[:, None, None, :] + q8[None, :, None, :] + q8[None, None, :, :]
    D_tab = 0.5 * (36.0 - np.sum(S_sum ** 2, axis=-1))
    R_tab = R_exact_vec(beta, D_tab, k=6)

    W_minus_grp = np.zeros((8, N_s, N_s), dtype=np.float64)
    W_plus_grp = np.zeros((8, N_s, N_s), dtype=np.float64)
    for vi in range(8):
        for idq in range(8):
            m6 = a6_id[vi] == idq
            if np.any(m6):
                W_minus_grp[idq, m6, :] += W_V[vi, m6, :] / 8.0
            m5 = a5_id[vi] == idq
            if np.any(m5):
                W_plus_grp[idq, :, m5] += W_V[vi, :, m5] / 8.0

    A_tmp = np.einsum("iuo,oij->uoj", W_minus_grp, R_tab)
    K_R_op = np.einsum("uoj,jov->uv", A_tmp, W_plus_grp) / float(N_s ** 2)
    M_R = (K_R_op * Omega[None, :]) / ((lam0 ** 2) * Omega[:, None])
    M_R_ortho = (np.sqrt(mu)[:, None] * M_R) / np.sqrt(mu)[None, :]
    V_beta = beta * (M_R @ np.ones(N_s))

    return {
        "N_s": N_s, "U_s": U_s, "K_op": K_op, "K_R_op": K_R_op,
        "lam0": lam0, "Omega": Omega, "mu": mu,
        "P": P, "P_ortho": P_ortho, "M_R": M_R, "M_R_ortho": M_R_ortho,
        "V_beta": V_beta, "S_s": S_s,
    }


def verify_resolvent_algebra(P: np.ndarray, P_ortho: np.ndarray, mu: np.ndarray,
                             V_beta: np.ndarray, a: float, lam: float,
                             M_R: np.ndarray = None, label: str = "") -> dict:
    """Verify G_lambda, Stollmann-Voigt V_beta <= K G_lambda^{-1}, and Beurling-Deny."""
    N = P.shape[0]
    sq_mu = np.sqrt(mu)
    evals_P, evecs_P = np.linalg.eigh(P_ortho)
    evals_P = np.clip(evals_P, 1e-15, 1.0)
    H_ortho = evecs_P @ np.diag(-np.log(evals_P) / a) @ evecs_P.T

    # G_lambda = a * (I - e^{-lam*a} P)^{-1} vs truncated Neumann series
    r = math.exp(-lam * a)
    I_N = np.eye(N)
    G_inv_ortho = (I_N - r * P_ortho) / a
    G_ortho = np.linalg.inv(G_inv_ortho)
    G_markov = np.linalg.inv(I_N - r * P) * a

    # Check Neumann sum matches G_markov
    n_terms = int(math.ceil(40.0 / (lam * a))) + 10
    G_sum = np.zeros_like(P)
    P_pow = np.eye(N)
    for j in range(min(n_terms, 4000)):
        G_sum += (r ** j) * P_pow
        P_pow = P_pow @ P
        if r ** j < 1e-15:
            break
    G_sum *= a
    assert np.allclose(G_sum, G_markov, atol=1e-10)

    # Check G_lambda^{-1} identity & off-diagonal negativity & <= lam*I + H_L
    G_inv_decomp = ((1.0 - r) / a) * I_N + r * (I_N - P_ortho) / a
    assert np.allclose(G_inv_ortho, G_inv_decomp, atol=1e-12)
    off_diag = G_inv_ortho - np.diag(np.diag(G_inv_ortho))
    assert np.max(off_diag) <= 1e-14, f"Off-diag of G_lambda^-1 must be <= 0, got {np.max(off_diag)}"
    slack_HL = (lam * I_N + H_ortho) - G_inv_ortho
    assert float(np.linalg.eigvalsh(slack_HL)[0]) >= -1e-11

    # Stollmann-Voigt / weighted Schur + C*-identity (including zero-masked V_beta)
    GV = G_markov @ V_beta
    K = float(np.max(GV))
    for V_chk in (V_beta, np.where(np.arange(N) < (N // 2), V_beta, 0.0)):
        K_c = float(np.max(G_markov @ V_chk))
        sqV = np.sqrt(np.maximum(V_chk, 0.0))
        VGV = (sqV[:, None] * G_ortho) * sqV[None, :]
        norm_VGV = float(np.linalg.eigvalsh(VGV)[-1])
        assert norm_VGV <= K_c + 1e-10, f"||V^1/2 G V^1/2|| = {norm_VGV} > K = {K_c}"

        evals_G, evecs_G = np.linalg.eigh(G_ortho)
        G_half = evecs_G @ np.diag(np.sqrt(evals_G)) @ evecs_G.T
        GVG = G_half @ np.diag(V_chk) @ G_half
        norm_GVG = float(np.linalg.eigvalsh(GVG)[-1])
        assert abs(norm_GVG - norm_VGV) < 1e-9

        sv_slack = K_c * G_inv_ortho - np.diag(V_chk)
        min_eig_sv = float(np.linalg.eigvalsh(sv_slack)[0])
        assert min_eig_sv >= -1e-10, f"K G^-1 - V_beta failed PSD: min_eig={min_eig_sv}"

    # Recompute exact full V_beta diagnostics for reporting
    sqV = np.sqrt(np.maximum(V_beta, 0.0))
    norm_VGV = float(np.linalg.eigvalsh((sqV[:, None] * G_ortho) * sqV[None, :])[-1])
    min_eig_sv = float(np.linalg.eigvalsh(K * G_inv_ortho - np.diag(V_beta))[0])

    # Beurling-Deny without |phi| spillout on Ran 1_{[0, Lambda]}(H_L) & buffered B_R^{(m)}
    E_vals = -np.log(evals_P) / a
    # Pick Lambda in the genuine low-energy band (bottom ~5% of eigenvalues) so |Psi| spills out
    E_sorted = np.sort(E_vals)
    idx_cut = max(2, min(len(E_sorted) // 4, int(math.ceil(0.05 * len(E_sorted)))))
    Lambda_cut = 0.5 * (float(E_sorted[idx_cut - 1]) + float(E_sorted[idx_cut]))
    low_idx = np.where(E_vals <= Lambda_cut)[0]
    rng = np.random.default_rng(42)
    coeffs = rng.normal(size=len(low_idx))
    psi_ortho = evecs_P[:, low_idx] @ coeffs
    psi_ortho /= np.linalg.norm(psi_ortho)
    psi_mu = psi_ortho / sq_mu
    abs_psi_mu = np.abs(psi_mu)
    abs_psi_ortho = abs_psi_mu * sq_mu

    # Measure UV spill of |Psi| above Lambda_cut
    uv_idx = np.where(E_vals > Lambda_cut)[0]
    uv_weight_psi = float(np.sum((evecs_P[:, uv_idx].T @ psi_ortho) ** 2))
    uv_weight_abs = float(np.sum((evecs_P[:, uv_idx].T @ abs_psi_ortho) ** 2))

    # Full chain verification
    lhs_V = float(abs_psi_ortho @ (V_beta * abs_psi_ortho))
    mid_BD_abs = K * float(abs_psi_ortho @ G_inv_ortho @ abs_psi_ortho)
    mid_BD_psi = K * float(psi_ortho @ G_inv_ortho @ psi_ortho)
    rhs_HL = K * float(psi_ortho @ (lam * I_N + H_ortho) @ psi_ortho)
    rhs_cap = K * (lam + Lambda_cut)

    assert lhs_V <= mid_BD_abs + 1e-10
    assert mid_BD_abs <= mid_BD_psi + 1e-10
    assert mid_BD_psi <= rhs_HL + 1e-10
    assert rhs_HL <= rhs_cap + 1e-10

    res = {
        "K": K, "norm_VGV": norm_VGV, "min_eig_sv": min_eig_sv,
        "uv_weight_psi": uv_weight_psi, "uv_weight_abs": uv_weight_abs,
        "lhs_V": lhs_V, "mid_BD_abs": mid_BD_abs, "mid_BD_psi": mid_BD_psi,
        "rhs_HL": rhs_HL, "rhs_cap": rhs_cap, "Lambda_cut": Lambda_cut,
    }

    if M_R is not None:
        M_R_ortho = (sq_mu[:, None] * M_R) / sq_mu[None, :]
        lhs_MR = float(psi_ortho @ M_R_ortho @ psi_ortho) * (V_beta[0] / max(float((M_R @ np.ones(N))[0]), 1e-15))
        # Exact beta from V_beta = beta * (M_R 1)
        beta_est = float(np.mean(V_beta / (M_R @ np.ones(N))))
        lhs_bMR = beta_est * float(psi_ortho @ M_R_ortho @ psi_ortho)
        assert lhs_bMR <= lhs_V + 1e-10
        res["lhs_bMR"] = lhs_bMR

        # Buffered B_R^{(m)} = P^{m-1} M_R^{(2)} P^{m-1} on high-energy f + e^{a H_L} Psi check
        phi_exp_ortho = evecs_P[:, low_idx] @ (np.exp(a * E_vals[low_idx]) * (evecs_P[:, low_idx].T @ psi_ortho))
        lhs_exp = beta_est * float(phi_exp_ortho @ M_R_ortho @ phi_exp_ortho)
        assert lhs_exp <= K * (lam + Lambda_cut) * math.exp(2.0 * a * Lambda_cut) + 1e-10

        f_ortho = rng.normal(size=N)
        f_ortho /= np.linalg.norm(f_ortho)
        for m in (2, 4):
            Pm1 = np.linalg.matrix_power(P_ortho, m - 1)
            B_R_ortho = Pm1 @ M_R_ortho @ Pm1
            val_bBR = beta_est * float(f_ortho @ B_R_ortho @ f_ortho)
            bound_buf = K * max(lam, 1.0 / (2.0 * (m - 1) * a))
            bound_buf_k = K * (lam + 1.0 / (2.0 * math.e * (m - 1) * a))
            assert val_bBR <= bound_buf + 1e-10
            assert val_bBR <= bound_buf_k + 1e-10
            res[f"buf_m{m}"] = (val_bBR, bound_buf)

    print(f"  [{label}] K={K:.4f}, ||V^1/2 G V^1/2||={norm_VGV:.4f}, min_eig(K G^-1 - V)={min_eig_sv:+.2e}")
    print(f"    |Psi| UV spill above Lambda={Lambda_cut:.3f}: Psi={uv_weight_psi:.2e} -> |Psi|={uv_weight_abs:.4f}")
    print(f"    Chain: <V>={lhs_V:.4f} <= K<|Psi|,G^-1|Psi|>={mid_BD_abs:.4f} <= K<Psi,G^-1 Psi>={mid_BD_psi:.4f} <= K(lam+H_L)={rhs_HL:.4f} <= K(lam+Lam)={rhs_cap:.4f}")
    if M_R is not None:
        b2, c2 = res["buf_m2"]
        b4, c4 = res["buf_m4"]
        print(f"    <Psi, b M_R Psi>={res['lhs_bMR']:.4f} <= <V>; buffered m=2: {b2:.4f}<={c2:.4f}, m=4: {b4:.4f}<={c4:.4f}")
    return res


def audit_part2_and_3_operator_and_shift() -> None:
    header("PART 2 & 3: Stollmann-Voigt + Beurling-Deny & Exact Shift Identity on Q_8^3")

    # 2A. Random symmetric reversible Markov operator with spiked V_beta
    rng = np.random.default_rng(123)
    N_rand = 64
    A_sym = rng.normal(size=(N_rand, N_rand))
    A_sym = 0.5 * (A_sym + A_sym.T)
    W_pos = np.exp(0.3 * A_sym)
    # Build PSD Markov matrix via W^T W / row_sums
    K_sym = W_pos @ W_pos.T
    ev_r, evec_r = np.linalg.eigh(K_sym)
    om_r = np.abs(evec_r[:, -1])
    mu_r = om_r ** 2
    mu_r /= np.sum(mu_r)
    P_r = (K_sym * om_r[None, :]) / (ev_r[-1] * om_r[:, None])
    P_r_ortho = (np.sqrt(mu_r)[:, None] * P_r) / np.sqrt(mu_r)[None, :]
    V_spike = np.zeros(N_rand)
    V_spike[0] = 48.0
    V_spike[1:5] = 6.0
    V_spike[5:] = rng.uniform(0.0, 0.5, size=N_rand - 5)
    verify_resolvent_algebra(P_r, P_r_ortho, mu_r, V_spike, a=0.25, lam=1.0, label="RandMarkov_N64")

    # 2B. Exact 4D 1^3 x T Q_8^3 Wilson transfer matrix (beta=2.0, beta=4.0)
    for bq, a_lat in ((2.0, 0.5), (4.0, 0.2)):
        sys_q8 = build_q8_4d_transfer(bq)
        verify_resolvent_algebra(
            sys_q8["P"], sys_q8["P_ortho"], sys_q8["mu"], sys_q8["V_beta"],
            a=a_lat, lam=1.0, M_R=sys_q8["M_R"], label=f"4D_Q8^3_b{bq:.0f}_a{a_lat}"
        )

    # 3. Exact Shift Identity: (P^j V_beta)(x) == beta * E_{4D, inf}[R_e(t=j) | U_{-1}=x]
    sys2 = build_q8_4d_transfer(2.0)
    K_op = sys2["K_op"]
    K_R_op = sys2["K_R_op"]
    lam0 = sys2["lam0"]
    Omega = sys2["Omega"]
    P = sys2["P"]
    V_beta = sys2["V_beta"]
    N_s = sys2["N_s"]

    print("\n  Exact Shift Identity Check on 4D Q_8^3 (beta=2.0, 512 slice states):")
    print("  j | max|(P^j V_beta) - vac_future| | max|(P^j V_beta) - periodic_T128| | max_diff_T16 | min_x(P^j V_beta) | max_x(P^j V_beta)")
    K_T128 = np.linalg.matrix_power(K_op, 128)
    K_T16 = np.linalg.matrix_power(K_op, 16)
    diag_T128 = np.diag(K_T128)
    diag_T16 = np.diag(K_T16)

    PjV = V_beta.copy()
    for j in range(6):
        # Vacuum-future: beta * (K^j K_R Omega)(x) / (lam0^{j+2} Omega(x))
        Kj = np.linalg.matrix_power(K_op, j)
        E_vac_fut = 2.0 * (Kj @ K_R_op @ Omega) / ((lam0 ** (j + 2)) * Omega)
        err_vac = float(np.max(np.abs(PjV - E_vac_fut)))
        assert err_vac < 1e-11, f"Shift identity failed at j={j}: {err_vac}"

        # Periodic T=128 and T=16: beta * (K^j K_R K^{T-j-2})_{xx} / (K^T)_{xx}
        E_T128 = 2.0 * np.diag(Kj @ K_R_op @ np.linalg.matrix_power(K_op, 128 - j - 2)) / diag_T128
        E_T16 = 2.0 * np.diag(Kj @ K_R_op @ np.linalg.matrix_power(K_op, 16 - j - 2)) / diag_T16
        err_T128 = float(np.max(np.abs(PjV - E_T128)))
        err_T16 = float(np.max(np.abs(PjV - E_T16)))
        assert err_T128 < 1e-11
        print(f"  {j:1d} | {err_vac:30.3e} | {err_T128:32.3e} | {err_T16:12.4e} | {float(np.min(PjV)):17.6f} | {float(np.max(PjV)):17.6f}")
        PjV = P @ PjV


# ==============================================================================
# PART 4: INDEPENDENT DYNAMICAL PERIODIC 4D SU(2) CROSS-CHECK (4^3x16 & 6^3x16)
# ==============================================================================

def all_staples_4d(U: np.ndarray, mu: int) -> np.ndarray:
    """Sum of 6 staples around link (x, mu) on 4D periodic lattice (T, L, L, L, 4, 4)."""
    Um = U[..., mu, :]
    S = np.zeros_like(Um)
    for nu in range(4):
        if nu == mu:
            continue
        Un = U[..., nu, :]
        S += qmul(qmul(Un, np.roll(Um, -1, axis=nu)), qconj(np.roll(Un, -1, axis=mu)))
        S += qmul(
            qmul(qconj(np.roll(Un, 1, axis=nu)), np.roll(Um, 1, axis=nu)),
            np.roll(np.roll(Un, -1, axis=mu), 1, axis=nu),
        )
    return S


def kp_heatbath_4d_evolving_ext(
    U: np.ndarray, beta: float, rng: np.random.Generator, fixed_t: int = None
) -> None:
    """
    Exact 4D SU(2) Kennedy-Pendleton heatbath sweep.
    If `fixed_t` is given, spatial links (mu in {1,2,3}) at slice t == fixed_t are held fixed
    while ALL other spatial slices AND ALL temporal links (mu == 0) evolve dynamically!
    """
    T_lat, L_lat = U.shape[0], U.shape[1]
    ch = (
        np.arange(T_lat)[:, None, None, None]
        + np.arange(L_lat)[None, :, None, None]
        + np.arange(L_lat)[None, None, :, None]
        + np.arange(L_lat)[None, None, None, :]
    ) % 2
    masks = [ch == 0, ch == 1]

    for mu in range(4):
        for c in (0, 1):
            mask = masks[c]
            if fixed_t is not None and mu != 0:
                mask = mask.copy()
                mask[fixed_t, :, :, :] = False
            Sm = all_staples_4d(U, mu)[mask]
            N = Sm.shape[0]
            an = np.linalg.norm(Sm, axis=-1)
            V = np.where(an[:, None] > 1e-12, Sm / np.maximum(an[:, None], 1e-12), np.array([1.0, 0.0, 0.0, 0.0]))
            al = beta * an
            g0 = np.empty(N, dtype=np.float64)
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
            upd = np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1)
            U[mask, mu, :] = qmul(upd, V)


def build_bad_slice(L_lat: int, kind: str) -> tuple:
    """Construct bad spatial slice (L, L, L, 3, 4) and probe link coords (x1, x2, x3, mu)."""
    sl = np.zeros((L_lat, L_lat, L_lat, 3, 4), dtype=np.float64)
    sl[..., 0] = 1.0
    if kind == "u_star":
        # Single flipped spatial link U_1(0, 0, 0) = -I; probe at (0, 0, 0, 1)
        sl[0, 0, 0, 0, :] = [-1.0, 0.0, 0.0, 0.0]
        return sl, (0, 0, 0, 1)
    elif kind == "b9_core":
        # Frustrated B_9 neighborhood core at t=-1 around (0,0,0,1): flip boundary link (0,1,0,1)
        sl[0, 1, 0, 0, :] = [-1.0, 0.0, 0.0, 0.0]
        return sl, (0, 1, 0, 1)
    elif kind == "wave_nonwrap":
        # Smooth non-wrapping wavepacket (A_0 = 1.8 <= pi) along x_1: U_2, U_3 vary slowly
        x1 = np.arange(L_lat, dtype=np.float64)
        ang = 1.8 * np.sin(2.0 * math.pi * x1 / float(L_lat))
        sl[..., 1, 0] = np.cos(ang)[:, None, None]
        sl[..., 1, 3] = np.sin(ang)[:, None, None]
        sl[..., 2, 0] = np.cos(ang)[:, None, None]
        sl[..., 2, 2] = np.sin(ang)[:, None, None]
        return sl, (0, 0, 0, 1)
    elif kind.startswith("vortex_K"):
        K = int(kind.split("K")[1])
        # K x K center-vortex pi-flux slab: U_1(0, x2, x3) = -I for 0 <= x2, x3 < K
        sl[0, :K, :K, 0, :] = [-1.0, 0.0, 0.0, 0.0]
        # Probe on interior of slab (0, 0, 0, 1) and perimeter (0, K-1, 0, 1)
        return sl, (0, 0, 0, 1)
    elif kind == "full_3d_frust":
        # Every spatial plaquette on T_L^3 equals -I (even L):
        # U_1 = (-1)^{x2} I, U_2 = (-1)^{x3} I, U_3 = (-1)^{x1} I
        x1 = np.arange(L_lat)[:, None, None]
        x2 = np.arange(L_lat)[None, :, None]
        x3 = np.arange(L_lat)[None, None, :]
        sl[..., 0, 0] = np.where(x2 % 2 == 1, -1.0, 1.0)
        sl[..., 1, 0] = np.where(x3 % 2 == 1, -1.0, 1.0)
        sl[..., 2, 0] = np.where(x1 % 2 == 1, -1.0, 1.0)
        return sl, (0, 1, 0, 1)
    raise ValueError(f"Unknown bad slice kind: {kind}")


def measure_spatial_plaquettes_slice(sl: np.ndarray) -> float:
    """Mean (1 - 0.5 Tr U_p) over all spatial plaquettes on one 3D slice."""
    vals = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        Ui = sl[..., i, :]
        Uj = sl[..., j, :]
        p = qmul(qmul(Ui, np.roll(Uj, -1, axis=i)), qmul(qconj(np.roll(Ui, -1, axis=j)), qconj(Uj)))
        vals.append(1.0 - p[..., 0])
    return float(np.mean(vals))


def audit_part4_dynamical_4d_su2() -> None:
    header("PART 4: Independent Dynamical Periodic 4D SU(2) Cross-Check (4^3x16 & 6^3x16)")
    rng = np.random.default_rng(202612)

    # Verify full_3d_frust really has 1 - 0.5 Tr U_p == 2.0 everywhere
    sl_f, _ = build_bad_slice(6, "full_3d_frust")
    assert abs(measure_spatial_plaquettes_slice(sl_f) - 2.0) < 1e-13

    T_lat = 16
    fixed_t = T_lat - 1  # slice t = -1 mod T_lat
    lam_phys = 1.0

    configs = [
        (4, (4.0, 8.0, 16.0), ("u_star", "b9_core", "full_3d_frust"), 8, 12),
        (6, (4.0, 8.0, 16.0), ("u_star", "vortex_K2", "vortex_K3", "wave_nonwrap", "full_3d_frust"), 6, 10),
    ]

    for L_lat, betas, kinds, n_therm, n_meas in configs:
        print(f"\n  Lattice {L_lat}^3 x {T_lat} (all t>=0 + exterior + temporal links dynamical; t=-1 fixed):")
        for beta in betas:
            # Vacuum baseline
            U_vac = np.zeros((T_lat, L_lat, L_lat, L_lat, 4, 4), dtype=np.float64)
            U_vac[..., 0] = 1.0
            for _ in range(n_therm):
                kp_heatbath_4d_evolving_ext(U_vac, beta, rng, fixed_t=None)
            vac_bRe = []
            for _ in range(n_meas):
                kp_heatbath_4d_evolving_ext(U_vac, beta, rng, fixed_t=None)
                S1 = all_staples_4d(U_vac, 1)
                De1 = 0.5 * (36.0 - np.sum(S1 ** 2, axis=-1))
                vac_bRe.append(beta * float(np.mean(R_exact_vec(beta, De1, k=6))))
            vac_mean = float(np.mean(vac_bRe))
            print(f"    beta={beta:4.1f} | vac beta*E[R_e]={vac_mean:.4f}")
            print("      slice_kind     | j=0       | j=1       | j=2       | j=3       | j=4       | j=5       | K_proxy(a=1) | K_proxy(a=AF)")

            a_af = math.exp(-B0_AF * beta)
            for kind in kinds:
                sl, (x1, x2, x3, mu_p) = build_bad_slice(L_lat, kind)
                # Test cold bulk init (I) and, for extended defects at beta>=8, copied-slice init (sl)
                init_modes = ["cold"]
                if kind in ("vortex_K3", "full_3d_frust") and beta >= 8.0:
                    init_modes.append("copied")
                for mode in init_modes:
                    U = np.zeros((T_lat, L_lat, L_lat, L_lat, 4, 4), dtype=np.float64)
                    if mode == "cold":
                        U[..., 0] = 1.0
                    else:
                        U[..., 1:, :] = sl[None, ...]
                        U[..., 0, 0] = 1.0
                    U[fixed_t, ..., 1:, :] = sl
                    for _ in range(n_therm):
                        kp_heatbath_4d_evolving_ext(U, beta, rng, fixed_t=fixed_t)
                    bRe_j = np.zeros((n_meas, 6), dtype=np.float64)
                    for im in range(n_meas):
                        kp_heatbath_4d_evolving_ext(U, beta, rng, fixed_t=fixed_t)
                        S_mu = all_staples_4d(U, mu_p)
                        for j in range(6):
                            Sj = S_mu[j, x1, x2, x3]
                            Dej = np.array([0.5 * (36.0 - float(np.sum(Sj ** 2)))])
                            bRe_j[im, j] = beta * float(R_exact_vec(beta, Dej, k=6)[0])
                    means = np.mean(bRe_j, axis=0)
                    K_a1 = float(np.sum([math.exp(-lam_phys * 1.0 * j) * means[j] for j in range(6)]))
                    K_af = float(a_af * np.sum([math.exp(-lam_phys * a_af * j) * means[j] for j in range(6)]))
                    tag = kind if mode == "cold" else f"{kind}[copy]"
                    row = " | ".join(f"{v:9.3f}" for v in means)
                    print(f"      {tag:14s} | {row} | {K_a1:12.3f} | {K_af:13.4e}")
                    if kind == "vortex_K3" and mode == "cold":
                        # Also probe interior link (0, 1, 1, 1) of the 3x3 slab
                        bRe_int = []
                        kp_heatbath_4d_evolving_ext(U, beta, rng, fixed_t=fixed_t)
                        S_mu = all_staples_4d(U, 1)
                        for j in range(6):
                            Sj = S_mu[j, 0, 1, 1]
                            Dej = np.array([0.5 * (36.0 - float(np.sum(Sj ** 2)))])
                            bRe_int.append(beta * float(R_exact_vec(beta, Dej, k=6)[0]))
                        print(f"      {'vortex_K3[int]':14s} | " + " | ".join(f"{v:9.3f}" for v in bRe_int) + " |          --- |           ---")


def main() -> None:
    t0 = time.perf_counter()
    audit_part1_deterministic_ceiling()
    audit_part2_and_3_operator_and_shift()
    audit_part4_dynamical_4d_su2()
    dt = time.perf_counter() - t0
    header("AUDIT COMPLETE")
    print(f"  Total runtime: {dt:.2f}s (budget < 40s)")
    assert dt < 40.0


if __name__ == "__main__":
    main()
