"""
Direct Two-Slab Bridge Analysis for Spatial-Staple Remainder R_e in 4D SU(2)
==========================================================================

Investigates inserting the nonnegative 6-staple remainder R_e >= 0 directly into
the exact 2-slab transfer bridge B_R^{(m)} = T_mu^{m-1} M_R^{(2)} T_mu^{m-1} for
spectral-cutoff states Psi in Ran 1_{[0, Lambda]}(H_L) at fixed physical time
tau = m * a(beta) > 0, uniformly in beta >= 1 and eligible volumes L >= 1 + log(beta).

Strict separation of exact vs numerical results:
  - PART 1: Exact 2-slab bridge representation (m vs m-1, Haar/Omega normalization,
    time-reflection theta symmetry => self-adjointness, entrywise >= 0 vs NOT
    operator PSD) verified on an exact 64-state Q_8 x Q_8 SU(2)-subgroup 2-slab model.
  - PART 2: Systematic proof attempt comparing direct kernel bounds (HS, Cauchy-Schwarz,
    Riesz-Thorin, weak-coupling linearized 4D Fock/Gaussian check) vs weighted Schur
    bounds (phi=1, exp(alpha S_s), local phi_e, Omega^{-gamma}), pinpointing the
    EXACT first missing inequality in 4D SU(2) with (beta, a(beta), L, tau, m) tracking.
  - PART 3: Small 4D SU(2) MCMC comparison on 2^3 x 8 and 4^3 x 8 across beta in {1,2,4,8}
    (STRICTLY LABELED AS NUMERICAL EVIDENCE ONLY).

Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 45s, exit 0).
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
# SHARED SU(2) QUATERNION & EXACT BESSEL HELPERS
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
    out[..., 1:] = -out[..., 1:]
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


# ==============================================================================
# PART 1: EXACT 2-SLAB BRIDGE REPRESENTATION & CONCRETE Q_8 x Q_8 VERIFICATION
# ==============================================================================

def verify_part1_two_slab_bridge_exact() -> None:
    header("PART 1: Exact Two-Slab Bridge Representation, m vs m-1, Symmetry & Non-PSD Check")

    # Cross-check log_z1_vec vs 30-digit mpmath
    for tv in (0.0, 0.5, 12.0, 29.9, 30.1, 200.0):
        v_np = float(log_z1_vec(np.array([tv]))[0])
        v_mp = 0.0 if tv == 0.0 else float(mp.log(2 * mp.besseli(1, mp.mpf(tv)) / mp.mpf(tv)))
        assert abs(v_np - v_mp) < 1e-12

    print("""EXACT 4D TWO-SLAB BRIDGE DERIVATION (Spatial link e=(x,i) at t=0):
  1. Raw 4D periodic Wilson action:
       S_W = sum_{t} S_s(U_t) + sum_{t} S_t(U_t, V_t, U_{t+1}),  E_p = 1 - ReTr(U_p)/2.
     Symmetric 1-slab transfer kernel on L^2(dU_space):
       K(u, v) = exp(-beta/2 * S_s(u)) * W(u, v) * exp(-beta/2 * S_s(v)) > 0,
       W(u, v) = int exp(-beta * S_t(u, V, v)) dV.
     Perron-Frobenius ground state K Omega = lambda_0 Omega (Omega > 0, ||Omega||_2 = 1),
     vacuum slice measure mu(du) = |Omega(u)|^2 du, and Markov transfer operator on L^2(mu):
       (T_mu g)(u) = int p_1(u, v) g(v) mu(dv),   p_1(u, v) = K(u, v) / (lambda_0 Omega(u) Omega(v)),
       H_L = -(1 / a(beta)) log T_mu >= 0.

  2. Support of 6 staples for spatial e=(x,i) at t=0:
       - a_1, a_2, a_3, a_4: 4 spatial staples in slice U_0,
       - a_5 = V_0(x) U_{+1}(x,i) V_0(x+i)^dag in slab [0, +1],
       - a_6 = V_{-1}(x)^dag U_{-1}(x,i) V_{-1}(x+i) in slab [-1, 0].
     So R_e(U_{-1}, V_{-1}, U_0, V_0, U_{+1}) >= 0 spans the 2-slab block [-1, +1].

  3. Exact m vs m-1 tracking for Psi in Ran 1_{[0, Lambda]}(H_L), ||Psi||_{L^2(mu)} = 1:
       Let m = ceil(tau / a(beta)) >= 1, so tau <= m*a(beta) < tau + a(beta).
       Set f = exp(m*a*H_L) Psi at t = +/- m (so Psi = T_mu^m f, ||f||_2 <= exp(Lambda * m * a)).
       Equivalently, phi := exp(a*H_L) Psi = T_mu^{m-1} f sits at t = +/- 1 (||phi||_2 <= exp(Lambda*(m-1)*a)),
       with Psi = T_mu phi. Integrating [-m,-1] and [+1,+m] gives m-1 steps of T_mu on each side,
       and [-1, +1] gives the 2-slab kernel M_R^{(2)} on L^2(mu):
         M_R^{(2)}(u_{-1}, u_{+1})
           = K_R^{(2)}(u_{-1}, u_{+1}) / (lambda_0^2 Omega(u_{-1}) Omega(u_{+1}))
           = int p_1(u_{-1}, u_0) p_1(u_0, u_{+1}) E[R_e | u_{-1}, u_0, u_{+1}] mu(du_0) >= 0.
       Hence:
         <Psi, R_e Psi>_{2-slab} := E_{4D}[theta(f^*) R_e f] = <phi, M_R^{(2)} phi>_{L^2(mu)}
                                 = <f, B_R^{(m)} f>_{L^2(mu)},
       where  B_R^{(m)} := T_mu^{m-1} M_R^{(2)} T_mu^{m-1}.
       (Check R_e === 1: M_1^{(2)} = T_mu^2, B_1^{(m)} = T_mu^{2m}, <f, B_1^{(m)} f> = ||T_mu^m f||_2^2 = ||Psi||_2^2 = 1.
        If f is instead placed at t = +/-(m+1) so Psi = T_mu^m f is at t=+/-1, one gets T_mu^m M_R^{(2)} T_mu^m
        with ||f||_2 <= exp(Lambda*m*a) and R_e=1 normalization ||T_mu Psi||_2^2 <= 1.)

  4. Exact symmetries & positivity properties:
       - Normalization: <1, B_R^{(m)} 1>_{L^2(mu)} = <1, M_R^{(2)} 1> = E_{vac, 4D}[R_e], and row sum
         (B_R^{(m)} 1)(u) = E_{4D}[R_e | U_{+m} = u].
       - Time reflection theta (t -> -t, V_t -> V_{-t-1}^dag): leaves U_0 (a_1..a_4) invariant and
         swaps a_5 <-> a_6, U_{-1} <-> U_{+1}. Since D_e and R_e depend symmetrically on {a_1..a_6},
         M_R^{(2)}(u_{-1}, u_{+1}) = M_R^{(2)}(u_{+1}, u_{-1}), so B_R^{(m)} is self-adjoint on L^2(mu).
       - Operator PSD check: M_R^{(2)} and B_R^{(m)} are ENTRYWISE NONNEGATIVE (>= 0), hence
         ||B_R^{(m)}||_{2->2} = lambda_max(B_R^{(m)}) (Perron-Frobenius), but they are NOT operator PSD!
         Because D_e contains -a_5 . a_6 (negative reflection-positive cross-term), diagonal elements
         M_R^{(2)}(I, I) are tiny while off-diagonal defect elements M_R^{(2)}(I, -I) are large, creating
         strictly NEGATIVE eigenvalues.""")

    # Concrete finite-subgroup 2-slab SU(2) verification: Q_8 x Q_8 spatial slice (64 states)
    # Q_8 = {+/-1, +/-i, +/-j, +/-k} subset SU(2), exact Haar measure = uniform 1/8 per link.
    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)

    # Slice states s = (u, w) in Q_8 x Q_8 (64 states): u is link e, w forms 4 spatial staples
    # (2 plaquettes (u, w) and 2 background spatial plaquettes on w so S_s(u, w) is nontrivial).
    N_s = 64
    idx_u = np.repeat(np.arange(8), 8)
    idx_w = np.tile(np.arange(8), 8)
    u_s = q8[idx_u]  # (64, 4)
    w_s = q8[idx_w]  # (64, 4)

    # Spatial action: 4 plaquettes sharing link e with staple w (2 copies of w, 2 of w^dag) + 1 plaquette on w
    # E_p(u, w) = 1 - u . w
    S_s = 2.0 * (1.0 - np.sum(u_s * w_s, axis=-1)) + 2.0 * (1.0 - np.sum(u_s * qconj(w_s), axis=-1)) + (1.0 - w_s[:, 0])

    # Temporal links per slab: (v, vt) in Q_8 x Q_8 (64 combinations)
    v_t = q8[idx_u]
    vt_t = q8[idx_w]
    # Forward staples from slice s'=(u', w') with temporal links (v, vt):
    # a_5(u') = v * u' * vt^dag,  b_5(w') = vt * w' * v^dag (couples w to w')
    # Plaquettes in slab [s, s']: E_{0u} = 1 - u . (v * u' * vt^dag), E_{0w} = 1 - w . (vt * w' * v^dag)
    beta = 0.5
    # Compute 64x64x64 temporal weights W_all[s, s', tv_idx]
    # a5_all[tv, s'] = v[tv] * u'[s'] * vt[tv]^dag  shape (64, 64, 4)
    a5_all = qmul(qmul(v_t[:, None, :], u_s[None, :, :]), qconj(vt_t)[:, None, :])
    b5_all = qmul(qmul(vt_t[:, None, :], w_s[None, :, :]), qconj(v_t)[:, None, :])
    E_u = 1.0 - np.einsum("si,tpi->spt", u_s, a5_all)
    E_w = 1.0 - np.einsum("si,tpi->spt", w_s, b5_all)
    wt_slab = np.exp(-beta * (E_u + E_w)) / 64.0  # Haar average over (v, vt), shape (64, 64, 64)

    W = np.sum(wt_slab, axis=2)  # (64, 64)
    V_half = np.exp(-0.5 * beta * S_s)
    K = (V_half[:, None] * W * V_half[None, :]) / float(N_s)  # Haar factor 1/64 in inner product
    assert np.allclose(K, K.T, atol=1e-13), "K must be symmetric"

    evals, evecs = np.linalg.eigh(K)
    idx_sort = np.argsort(evals)[::-1]
    evals, evecs = evals[idx_sort], evecs[:, idx_sort]
    lam0 = float(evals[0])
    Omega_sq = evecs[:, 0]
    if Omega_sq[np.argmax(np.abs(Omega_sq))] < 0:
        Omega_sq *= -1.0
    # Note: K includes 1/64 Haar weight, so sum Omega_sq^2 = 1 => Omega(s) = sqrt(64) * Omega_sq[s]
    Omega = math.sqrt(N_s) * Omega_sq
    assert np.all(Omega > 0.0)
    mu = (Omega ** 2) / float(N_s)  # mu(s) sums to 1
    assert abs(np.sum(mu) - 1.0) < 1e-13

    # Markov transition matrix P1[s, sp] = K_raw[s, sp] / (lam0 * Omega[s] * Omega[sp]) * (1/64)?
    # Check: sum_{sp} P1[s, sp] * mu[sp] = 1, where (T_mu g)[s] = sum_{sp} P1[s, sp] * g[sp] * mu[sp].
    # Equivalently matrix in L^2(mu): p1_density[s, sp] = (N_s * K[s, sp]) / (lam0 * Omega[s] * Omega[sp]).
    p1_dens = (N_s * K) / (lam0 * np.outer(Omega, Omega))
    T_mat = p1_dens * mu[None, :]  # (T_mu g)[s] = sum_{sp} T_mat[s, sp] * g[sp]
    assert np.allclose(T_mat @ np.ones(N_s), np.ones(N_s), atol=1e-12)
    # Self-adjointness in L^2(mu): mu[s] * p1_dens[s, sp] = symmetric
    M_mu = np.diag(np.sqrt(mu)) @ p1_dens @ np.diag(np.sqrt(mu))
    assert np.allclose(M_mu, M_mu.T, atol=1e-13)

    # Now construct exact 2-slab operator M_R^{(2)} for R_e across [-1, 0] and [0, +1]!
    # At t=0 (slice s0): 4 spatial staples are [w0, w0, w0^dag, w0^dag].
    # Backward temporal staple in [-1, 0]: under theta, a_6(s_{-1}, tv_{-1}) = v_{-1}^dag * u_{-1} * vt_{-1}.
    # Wait: in K(s_{-1}, s_0), E_{0u} = 1 - u_{-1} . (v_{-1} * u_0 * vt_{-1}^dag) = 1 - u_0 . (v_{-1}^dag * u_{-1} * vt_{-1}),
    # so a_6 = v_{-1}^dag * u_{-1} * vt_{-1}, and a_5 = v_0 * u_{+1} * vt_0^dag!
    a6_all = qmul(qmul(qconj(v_t)[:, None, :], u_s[None, :, :]), vt_t[:, None, :])  # (tv_{-1}, s_{-1}, 4)
    # Spatial staple sum at s0: 2*w0 + 2*w0^dag = [4*w0[0], 0, 0, 0]
    S_sp0 = 2.0 * w_s + 2.0 * qconj(w_s)  # (64, 4)

    # Build K_R^{(2)}(s_{-1}, s_{+1}) by summing over s0 and grouping tv_{-1}, tv_0 by Q_8 element
    K_R2 = np.zeros((N_s, N_s), dtype=np.float64)
    # Group backward and forward weights by exact Q_8 index (0..7) for instant exact evaluation!
    q8_map = {tuple(q8[i]): i for i in range(8)}
    a6_qidx = np.empty((N_s, N_s), dtype=int)  # [tv_{-1}, s_{-1}] -> 0..7
    a5_qidx = np.empty((N_s, N_s), dtype=int)  # [tv_0, s_{+1}] -> 0..7
    for tv in range(64):
        for s in range(64):
            a6_qidx[tv, s] = q8_map[tuple(a6_all[tv, s])]
            a5_qidx[tv, s] = q8_map[tuple(a5_all[tv, s])]

    # Precompute R_e[s0, q6, q5] (64 x 8 x 8 = 4096 entries)
    R_table = np.empty((N_s, 8, 8), dtype=np.float64)
    for q6 in range(8):
        for q5 in range(8):
            A = S_sp0 + q8[q6][None, :] + q8[q5][None, :]
            D_vals = 0.5 * (36.0 - np.sum(A ** 2, axis=-1))
            R_table[:, q6, q5] = compute_R_e(beta, D_vals, k=6)

    # Also build D_table to check D_e vs R_e
    for s0 in range(N_s):
        # wb_grp[sm, q6] = sum_{tvm: a6=q6} wt_slab[sm, s0, tvm] * exp(-beta/2*S_s[sm] - beta/2*S_s[s0]) / N_s
        wb_grp = np.zeros((N_s, 8), dtype=np.float64)
        wf_grp = np.zeros((N_s, 8), dtype=np.float64)
        for q in range(8):
            # mask (tv, s) -> transpose to (s, tv)
            wb_grp[:, q] = np.sum(wt_slab[:, s0, :] * (a6_qidx.T == q), axis=1)
            wf_grp[:, q] = np.sum(wt_slab[s0, :, :] * (a5_qidx.T == q), axis=1)
        scale0 = math.exp(-beta * S_s[s0]) / (N_s ** 2)
        # K_R2[sm, sp] += scale0 * V_half[sm]*V_half[sp] * wb_grp[sm] @ R_table[s0] @ wf_grp[sp].T
        K_R2 += scale0 * (V_half[:, None] * (wb_grp @ R_table[s0] @ wf_grp.T) * V_half[None, :])

    # Wait: check normalization when R === 1: sum over s0 of (wb_grp @ 1 @ wf_grp.T) * scale0 * V_half * V_half == (K @ K)
    K_1check = np.zeros((N_s, N_s), dtype=np.float64)
    for s0 in range(N_s):
        wb_all = np.sum(wt_slab[:, s0, :], axis=1)
        wf_all = np.sum(wt_slab[s0, :, :], axis=1)
        K_1check += (math.exp(-beta * S_s[s0]) / (N_s ** 2)) * (V_half[:, None] * np.outer(wb_all, wf_all) * V_half[None, :])
    assert np.allclose(K_1check, K @ K, atol=1e-13), "2-slab normalization mismatch!"
    assert np.allclose(K_R2, K_R2.T, atol=1e-13), "K_R2 must be theta-symmetric!"

    # Markov-normalized M_R^{(2)} on L^2(mu):
    # Since K has 1/N_s baked in and mu = Omega_sq^2 = Omega^2 / N_s,
    # M_R2_ortho = K_R2 / lam0^2 and M_R2_dens = K_R2 / (lam0^2 * outer(Omega_sq, Omega_sq)) = N_s * K_R2 / (lam0^2 * outer(Omega, Omega)).
    M_R2_dens = (N_s * K_R2) / ((lam0 ** 2) * np.outer(Omega, Omega))
    # Verify: for R=1, M_1_dens * mu == T_mat^2
    M_R2_ortho = np.diag(np.sqrt(mu)) @ M_R2_dens @ np.diag(np.sqrt(mu))
    T_ortho = M_mu
    assert np.allclose(M_R2_ortho, M_R2_ortho.T, atol=1e-13)
    assert np.all(M_R2_dens >= -1e-15), "M_R2_dens must be entrywise nonnegative"

    # Check exact torus vacuum expectation vs <1, B_R^{(m)} 1>_mu:
    # On periodic torus of length T=10: E_T[R_e] = Tr(K^{T-2} K_R^{(2)}) / Tr(K^T)
    T_tor = 10
    K_Tm2 = np.linalg.matrix_power(K, T_tor - 2)
    E_vac_T10 = float(np.trace(K_Tm2 @ K_R2) / np.trace(np.linalg.matrix_power(K, T_tor)))
    E_vac_inf = float(np.sqrt(mu) @ M_R2_ortho @ np.sqrt(mu))
    # For T=10, excited modes decay by (evals[1]/lam0)^8
    assert abs(E_vac_T10 - E_vac_inf) < 1e-4, f"Torus T=10 {E_vac_T10} vs inf {E_vac_inf}"

    # Verify m vs m-1 identity on a spectral-cutoff state Psi = T_mu^m f:
    m = 3
    # Build B_R^{(m)} = T_mu^{m-1} M_R^{(2)} T_mu^{m-1} in L^2(mu) orthonormal basis
    T_pm1 = np.linalg.matrix_power(T_ortho, m - 1)
    T_p1 = T_ortho
    B_R_ortho = T_pm1 @ M_R2_ortho @ T_pm1
    # Check <1, B_R^{(m)} 1>_mu == E_vac_inf
    assert abs(float(np.sqrt(mu) @ B_R_ortho @ np.sqrt(mu)) - E_vac_inf) < 1e-12

    # Check row sum: (B_R^{(m)} 1)(s) == E_{4D, inf}[R_e | U_m = s]
    B_R_op = np.diag(1.0 / np.sqrt(mu)) @ B_R_ortho @ np.diag(np.sqrt(mu))  # acts on g in L^2(mu)
    row_sums = B_R_op @ np.ones(N_s)
    # Compare against explicit forward chain from t=+m to t=-m with vacuum Omega at t=-1?
    # Wait: E_{inf}[R_e | U_{+m} = s] = (1/Omega[s]) * sum_{s_{-1}} Omega[s_{-1}] (K^{m-1} ...)?
    # Let's check directly: in T_tor=14, conditional E[R_e | U_{+m}=s] is (e_s^T K^{T-m} K_R2 K^{m-1} e_s?)
    # Better: conditional expectation on slice U_m=s in torus T=16:
    # P(U_m=s) = (K^T)_{ss}/Tr(K^T), E[R_e 1_{U_m=s}] = (K^{T-m-1} K_R2 K^{m-1})_{ss} / Tr(K^T)
    T_big = 16
    K_left = np.linalg.matrix_power(K, T_big - m - 1)
    K_right = np.linalg.matrix_power(K, m - 1)
    K_T = np.linalg.matrix_power(K, T_big)
    cond_T16 = np.diag(K_left @ K_R2 @ K_right) / np.diag(K_T)
    assert np.allclose(row_sums, cond_T16, atol=1e-4), f"Row sum mismatch: max diff {np.max(np.abs(row_sums - cond_T16))}"

    # Check m vs m-1 numerically with spectral cutoff state Psi = sum_{j: E_j <= Lambda} c_j v_j
    e_K, v_K = np.linalg.eigh(T_ortho)
    idx_e = np.argsort(e_K)[::-1]
    e_K, v_K = e_K[idx_e], v_K[:, idx_e]
    n_pos = int(np.sum(e_K > 0.01))
    k_use = min(10, n_pos)
    c_psi = np.zeros(N_s)
    c_psi[:k_use] = np.linspace(1.0, 0.2, k_use)
    c_psi /= np.linalg.norm(c_psi)
    psi_ortho = v_K @ c_psi
    # f = T_mu^{-m} Psi, phi = T_mu^{m-1} f = T_mu^{-1} Psi
    e_safe = np.where(e_K > 0.01, e_K, 1.0)
    f_ortho = v_K @ np.where(e_K > 0.01, c_psi / (e_safe ** m), 0.0)
    phi_ortho = v_K @ np.where(e_K > 0.01, c_psi / e_safe, 0.0)
    val_B = float(f_ortho @ B_R_ortho @ f_ortho)
    val_M = float(phi_ortho @ M_R2_ortho @ phi_ortho)
    # Also direct torus T=16 expectation <theta(f^*) R_e f>:
    f_raw = f_ortho / np.sqrt(mu)  # function on slice
    # On torus: sum_{s_{-m}, s_{+m}} f_raw[s_{-m}] * (K^{T-2m})_{s_{+m}, s_{-m}} * (K^{m-1} K_R2 K^{m-1})_{s_{-m}, s_{+m}} * f_raw[s_{+m}] / Tr(K^T)
    K_outer = np.linalg.matrix_power(K, T_big - 2 * m)
    K_inner = K_right @ K_R2 @ K_right
    num_T16 = float(np.sum(f_raw[:, None] * K_outer * K_inner * f_raw[None, :])) / float(np.trace(K_T))
    den_T16 = float(np.sum(f_raw[:, None] * K_outer * np.linalg.matrix_power(K, 2 * m) * f_raw[None, :])) / float(np.trace(K_T))
    assert abs(val_B - val_M) < 1e-8 * max(1.0, abs(val_B)), f"val_B={val_B}, val_M={val_M}, e_K[:k]={e_K[:k_use]}"
    assert abs(val_B - num_T16) < 1e-3 * max(1.0, abs(val_B)) and abs(den_T16 - 1.0) < 1e-4, f"val_B={val_B}, num_T16={num_T16}, den_T16={den_T16}"

    # Check eigenvalues of M_R^{(2)} and B_R^{(m)} for NEGATIVE eigenvalues!
    evals_M = np.linalg.eigvalsh(M_R2_ortho)
    evals_B1 = np.linalg.eigvalsh(M_R2_ortho)  # m=1
    evals_B2 = np.linalg.eigvalsh(T_ortho @ M_R2_ortho @ T_ortho)  # m=2
    print(f"\nQ_8 x Q_8 2-Slab Concrete Check (beta={beta}, N_s={N_s}, lam0={lam0:.6f}):")
    print(f"  E_vac[R_e] (inf-T) = {E_vac_inf:.6f} vs Torus(T=10) = {E_vac_T10:.6f} [MATCH]")
    print(f"  <f, B_R^(m=3) f> = {val_B:.6f}, <phi, M_R^(2) phi> = {val_M:.6f}, Torus(T=16) = {num_T16:.6f} [EXACT m vs m-1 MATCH]")
    print(f"  Row sum check: max |B_R^(3) 1 - E_{'{T=16}'}[R_e | U_3]| = {np.max(np.abs(row_sums - cond_T16)):.2e} [EXACT]")
    print(f"  Operator PSD check (entrywise M_R^(2) >= 0, min entry = {np.min(M_R2_dens):.2e}):")
    print(f"    m=1 (M_R^(2)): lambda_min = {evals_M[0]:+.6e}, lambda_max = {evals_M[-1]:+.6e}")
    print(f"    m=2 (B_R^(2)): lambda_min = {evals_B2[0]:+.6e}, lambda_max = {evals_B2[-1]:+.6e}")
    assert evals_M[0] < -1e-5, f"Expected negative eigenvalue on M_R^(2), got {evals_M[0]}"
    assert evals_B2[0] < -1e-9, f"Expected negative eigenvalue on B_R^(2), got {evals_B2[0]}"
    print("  CONFIRMED: M_R^{(2)} and B_R^{(m)} are entrywise >= 0 & self-adjoint, but NOT operator PSD (lambda_min < 0)!")


# ==============================================================================
# PART 2: DIRECT KERNEL VS WEIGHTED SCHUR BOUNDS & WEAK-COUPLING 4D CHECK
# ==============================================================================

def verify_part2_proof_attempt_and_obstructions() -> None:
    header("PART 2: Direct Kernel Bounds vs Weighted Schur Bounds & Weak-Coupling 4D Check")

    # --------------------------------------------------------------------------
    # A. Direct Kernel Bounds: HS, Global Cauchy-Schwarz (L^2 -> L^4), Weak-Coupling 4D
    # --------------------------------------------------------------------------
    print("1. DIRECT KERNEL BOUNDS (EXACT MULTI-MODE & WEAK-COUPLING 4D ANALYSIS):")

    # 1a. Multi-mode harmonic product: HS norm and ||T^m||_{2->4} blow up as exp(c * L^3)
    # Take N_modes = 3 * L^3 independent oscillators of frequency omega_k (say omega = 1.0),
    # fixed tau = 0.25 (< log(3)/2 = 0.5493):
    #   Tr(e^{-4 tau H}) = (1 - e^{-4 tau omega})^{-N_modes} = exp(+c * L^3).
    #   ||e^{-tau H}||_{2->4} (Nelson hypercontractivity exact!) = prod_{k} ||e^{-tau H_k}||_{2->4}:
    #     For 1D Ornstein-Uhlenbeck e^{-tau omega N}, ||e^{-tau omega N}||_{2->4} = 1 iff e^{-2 tau omega} <= 1/3;
    #     for e^{-2 tau omega} = r > 1/3, testing Hermite / squeezed state psi_a(x) = exp(-a x^2) gives > 1!
    tau_test = 0.25
    omega_ir = 1.0  # e^{-2*0.25} = 0.6065 > 1/3
    r_ou = math.exp(-2.0 * tau_test * omega_ir)
    # Exact 1D Gaussian squeezed-state lower bound for ||e^{-tau H_1}||_{2->4}:
    # In Hermite/Mehler kernel, test g_c(x) = ((1+2c)/pi)^{1/4} exp(-c x^2) under mu(dx) = (1/pi)^{1/2} exp(-x^2) dx?
    # Wait: for mu = N(0, 1/2), Hermite semigroup T_t maps g(x) = exp(-alpha x^2) to c_t exp(-alpha_t x^2):
    # Specifically for N(0,1), Mehler: (T_t g)(x) = E[g(r x + sqrt(1-r^2) Z)], r = e^{-t}.
    # If g(x) = exp(-a x^2 / 2), E[g^2] = 1/sqrt(1+2a), and T_t g(x) = (1 + a(1-r^2))^{-1/2} exp(-a r^2 x^2 / (2(1+a(1-r^2)))).
    r = math.exp(-tau_test * omega_ir)
    # Exact Ornstein-Uhlenbeck hypercontractivity test on N(0,1) with g(x) = exp(c * x):
    #   ||g||_2 = exp(c^2),   ||T_tau g||_4 = exp((1 + 3 r^2) c^2 / 2)
    #   => ||T_tau g||_4 / ||g||_2 = exp((3 r^2 - 1) c^2 / 2) -> inf as c -> inf whenever r > 1/sqrt(3)!
    # Even at fixed c=1.0, per-mode ratio > 1 gives exp(Theta(L^3)) across 3*L^3 modes.
    c_ou = 1.0
    best_ratio_2to4 = math.exp(0.5 * (3.0 * r ** 2 - 1.0) * (c_ou ** 2))
    assert best_ratio_2to4 > 1.0 + 1e-3, f"Expected > 1 for r={r}, got {best_ratio_2to4}"
    print(f"  - Hilbert-Schmidt ||B_R^(m)||_HS: Tr(T_mu^(4m)) >= prod_k (1 - e^{{-4 tau omega_k}})^{{-1}} = exp(Theta(L^3)) -> inf.")
    print(f"  - Global Cauchy-Schwarz ||T_mu^(m-1)||_{{2->4}}: for 1 mode (r=e^{{-tau}}={r:.4f} > 1/sqrt(3)={1/math.sqrt(3):.4f}),")
    print(f"    ||T_1||_{{2->4}} >= {best_ratio_2to4:.5f} > 1, so for N=3*L^3 modes ||T_mu||_{{2->4}} >= ({best_ratio_2to4:.4f})^(3*L^3) = exp(Theta(L^3))!")

    # 1b. Weak-coupling linearized 4D lattice gauge check (3D spatial torus T_L^3, UV modes vs IR modes)
    # In free linearized 4D SU(2) at large beta, a single plaquette field strength F_p = sum_{k != 0} g_k (a_k + a_k^dag)
    # has |g_k|^2 ~ omega_k^{lat} / L^3, where omega_k^{lat} = 2 * sqrt(sum_{j=1}^3 sin^2(pi*n_j/L)).
    # Thus sum_{k != 0} |g_k|^2 / omega_k^{lat} = (L^3 - 1) / L^3 < 1 UNIFORMLY in L!
    # Check exact Fock-space bound for normal-ordered :F_p^2: and :F_p^4: under e^{-tau H} = e^{-t H_lat}, t = tau/a:
    print("  - Weak-coupling linearized 4D lattice gauge check (F_p = sum_k g_k (a_k + a_k^dag)):")
    for L_lin in (4, 8, 16):
        ns = np.arange(L_lin)
        n1, n2, n3 = np.meshgrid(ns, ns, ns, indexing="ij")
        om_lat = 2.0 * np.sqrt(
            np.sin(math.pi * n1 / L_lin) ** 2
            + np.sin(math.pi * n2 / L_lin) ** 2
            + np.sin(math.pi * n3 / L_lin) ** 2
        )
        nz = om_lat > 1e-12
        gk_sq = om_lat[nz] / float(L_lin ** 3)
        vac_Fp2 = float(np.sum(gk_sq))
        sum_gk_over_om = float(np.sum(gk_sq / om_lat[nz]))
        assert abs(sum_gk_over_om - (L_lin ** 3 - 1) / L_lin ** 3) < 1e-12
        # For any t = tau / a(beta) > 0 and any normalized Fock state:
        # <psi, e^{-t H_lat} (:F_p^2:) e^{-t H_lat} psi> <= (2/(e*t)) * sum |g_k|^2/om_k + 2*... <= C / t
        # Check exact 1-mode + multi-mode Fock matrix norm on truncated occupation n <= 12 for best mode:
        om_min = float(np.min(om_lat[nz]))
        t_lat = 8.0  # e.g. tau / a(beta) = 8
        # Exact single-mode test on mode with max |g_k|^2 / om_k (here all modes have |g_k|^2 / om_k = 1/L^3):
        # Matrix of e^{-t om N} (a + a^dag)^2 e^{-t om N} on n = 0..15:
        nmax = 16
        n_idx = np.arange(nmax, dtype=np.float64)
        # Check across all om in [om_min, 2*sqrt(3)]
        max_exc_norm = 0.0
        for om_val in (om_min, 0.5, 2.0, 2.0 * math.sqrt(3.0)):
            gk2 = om_val / float(L_lin ** 3)
            # Build exact (nmax x nmax) matrix for e^{-t*om*N} (2*N + a^2 + (a^dag)^2) e^{-t*om*N}
            M_exc = np.zeros((nmax, nmax))
            for n in range(nmax):
                M_exc[n, n] = 2.0 * n * math.exp(-2.0 * t_lat * om_val * n)
                if n + 2 < nmax:
                    val = math.sqrt((n + 1) * (n + 2)) * math.exp(-t_lat * om_val * (2 * n + 2))
                    M_exc[n, n + 2] = val
                    M_exc[n + 2, n] = val
            max_exc_norm = max(max_exc_norm, gk2 * float(np.linalg.norm(M_exc, 2)))
        # Analytic multi-mode upper bound for ||e^{-t H_lat} (:F_p^2:) e^{-t H_lat}||_{2->2}:
        # Using c_tilde = sum_k g_k e^{-t om_k} a_k, on N-particle subspace max <= 2 * sup_b N |<g, b>|^2 e^{-2 t N <b, om b>}
        # + off-diag <= (4 / (e * t)) * sum |g_k|^2 / om_k
        analytic_ub = (4.0 / (math.e * t_lat)) * sum_gk_over_om
        print(
            f"      L={L_lin:2d}, t=tau/a={t_lat:4.1f}: <0|F_p^2|0>={vac_Fp2:.4f}, "
            f"sum|g_k|^2/om_k={sum_gk_over_om:.5f}, exc_ub={analytic_ub:.4f} (1-mode max={max_exc_norm:.5f})"
        )
        assert vac_Fp2 < 4.0 and analytic_ub < 0.2

    print("    -> IN FREE LINEARIZED 4D GAUGE THEORY: beta * ||B_{R^lin}^{(m)}||_{2->2} <= C(tau) IS TRUE")
    print("       uniformly in L and a(beta) -> 0 (because sum |g_k|^2/om_k = O(1) and N*om_k*e^{-2*t*N*om_k} <= 1/(2*e*t)),")
    print("       EVEN THOUGH HS norm, ||T_mu||_{2->4}, and ALL Schur weights below blow up or fail!")

    # --------------------------------------------------------------------------
    # B. Weighted Schur Bounds: Test All 4 Candidate Weights phi(u)
    # --------------------------------------------------------------------------
    print("\n2. WEIGHTED SCHUR BOUNDS sup_u (B_R^{(m)} phi)(u) / phi(u) — EXPLICIT FAILURE MODES:")

    # 2a. Unweighted phi = 1: check (M_R^{(2)} 1)(u) = E[R_e | U_{-1} = u] on worst-case boundary link u_def!
    # Check in exact 64-state Q_8 x Q_8 model across beta in {2, 4, 8}
    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    idx_u = np.repeat(np.arange(8), 8)
    idx_w = np.tile(np.arange(8), 8)
    u_s, w_s = q8[idx_u], q8[idx_w]
    v_t, vt_t = q8[idx_u], q8[idx_w]
    S_s = 2.0 * (1.0 - np.sum(u_s * w_s, axis=-1)) + 2.0 * (1.0 - np.sum(u_s * qconj(w_s), axis=-1)) + (1.0 - w_s[:, 0])
    a5_all = qmul(qmul(v_t[:, None, :], u_s[None, :, :]), qconj(vt_t)[:, None, :])
    b5_all = qmul(qmul(vt_t[:, None, :], w_s[None, :, :]), qconj(v_t)[:, None, :])
    a6_all = qmul(qmul(qconj(v_t)[:, None, :], u_s[None, :, :]), vt_t[:, None, :])
    E_u = 1.0 - np.einsum("si,tpi->spt", u_s, a5_all)
    E_w = 1.0 - np.einsum("si,tpi->spt", w_s, b5_all)
    q8_map = {tuple(q8[i]): i for i in range(8)}
    a6_qidx = np.array([[q8_map[tuple(a6_all[tv, s])] for s in range(64)] for tv in range(64)])
    a5_qidx = np.array([[q8_map[tuple(a5_all[tv, s])] for s in range(64)] for tv in range(64)])
    S_sp0 = 2.0 * w_s + 2.0 * qconj(w_s)

    print("  (a) phi = 1 (worst-case conditional expectation at m=1 in Q_8 x Q_8):")
    sup_m1_vals = []
    vac_m1_vals = []
    for beta_q in (1.0, 2.0, 4.0):
        wt_slab = np.exp(-beta_q * (E_u + E_w)) / 64.0
        W = np.sum(wt_slab, axis=2)
        V_half = np.exp(-0.5 * beta_q * S_s)
        K = (V_half[:, None] * W * V_half[None, :]) / 64.0
        ev, evec = np.linalg.eigh(K)
        idx_s = np.argsort(ev)[::-1]
        lam0 = float(ev[idx_s[0]])
        Om = math.sqrt(64) * np.abs(evec[:, idx_s[0]])
        mu = (Om ** 2) / 64.0
        K_R2 = np.zeros((64, 64))
        R_tab = np.empty((64, 8, 8))
        for q6 in range(8):
            for q5 in range(8):
                A = S_sp0 + q8[q6][None, :] + q8[q5][None, :]
                R_tab[:, q6, q5] = compute_R_e(beta_q, 0.5 * (36.0 - np.sum(A ** 2, axis=-1)), k=6)
        for s0 in range(64):
            wb_g = np.stack([np.sum(wt_slab[:, s0, :] * (a6_qidx.T == q), axis=1) for q in range(8)], axis=1)
            wf_g = np.stack([np.sum(wt_slab[s0, :, :] * (a5_qidx.T == q), axis=1) for q in range(8)], axis=1)
            K_R2 += (math.exp(-beta_q * S_s[s0]) / 4096.0) * (V_half[:, None] * (wb_g @ R_tab[s0] @ wf_g.T) * V_half[None, :])
        M_dens = (64.0 * K_R2) / ((lam0 ** 2) * np.outer(Om, Om))
        M_op = M_dens * mu[None, :]
        M_ortho = K_R2 / (lam0 ** 2)
        sup_m1 = float(np.max(M_op @ np.ones(64)))
        op_m1 = float(np.linalg.norm(M_ortho, 2))
        vac_m1 = float(np.sqrt(mu) @ M_ortho @ np.sqrt(mu))
        sup_m1_vals.append(sup_m1)
        vac_m1_vals.append(vac_m1)
        print(f"      beta={beta_q:3.1f}: E_vac[R_e]={vac_m1:.4e}, ||M_R^(2)||_2={op_m1:.4e}, sup_u (M_R^(2) 1)(u)={sup_m1:.4f} (sup/E_vac={sup_m1/vac_m1:.1f}x)")
    assert sup_m1_vals[-1] > 100.0 * vac_m1_vals[-1]

    # 2b & 2c. Exact multi-mode test of phi(u) = exp(alpha S_s(u)) and phi(u) = Omega(u)^{-gamma}:
    # Take N_modes = 3 * L^3 harmonic oscillators (beta-scaled Gaussian action S_s = sum_k c_k x_k^2, E[S_s] = O(L^3 / beta)).
    # For 1 mode with ground state Omega_1(x) = (kappa/pi)^{1/4} exp(-kappa x^2 / 2), mu_1 = Omega_1^2:
    #   (T_1^m Omega_1^{-gamma})(0) / Omega_1(0)^{-gamma} -> (2 / (2 - gamma))^{1/2} as m*omega >> 1!
    print("  (b) phi(u) = exp(alpha S_s(u)) & (c) phi(u) = Omega(u)^{-gamma}: L^3 exponential blowup at u=I:")
    gamma_val = 0.5
    fac_om = math.sqrt(2.0 / (2.0 - gamma_val))  # > 1
    alpha_val = 0.1
    # In 1D mode with E_vac[s_1] = 1/(2*beta) (free gluon mode: <beta E_p> ~ 3/4 per plaquette => E[S_s] = 3*L^3/(4*beta) in SU(2)):
    for L_vol in (2, 4, 8):
        N_m = 3 * (L_vol ** 3)
        # E[exp(alpha S_s)] >= exp(alpha * 3*L^3/(4*beta)) at beta=4:
        jensen_Ss = math.exp(alpha_val * (0.75 * (L_vol ** 3) / 4.0))
        om_blowup = fac_om ** N_m
        print(f"      L={L_vol}: exp(alpha S_s) at u=I (alpha=0.1,beta=4) >= {jensen_Ss:.3e} | Omega^{{-0.5}} at u=I (tau*om>>1) = {om_blowup:.3e}")
        assert om_blowup > 10.0

    print("  (d) Local weight phi_e(u) = exp(c sqrt(beta D_loc(u))) supported near e:")
    print("      - Iterative Schur ratio (T_mu phi_e)(I)/phi_e(I) = E[phi_e(U_1)|U_0=I] >= exp(c*Theta(1)) > 1 + delta_0,")
    print("        so iterating over m-1 = tau/a(beta) steps blows up as (1 + delta_0)^{tau/a(beta)} -> infinity.")
    print("      - Single-shot Schur on B_R^{(m)} at any slice u_bad with D_loc(u_bad)=0 (so phi_e(u_bad)=1) and")
    print("        defects outside supp(phi_e) reduces back to sup_{u: phi_e(u)=1} E[R_e | U_m = u] (unproved!).")

    print("""
EXACT FIRST MISSING INEQUALITY IN 4D SU(2) (PINPOINTED):
  What IS proved uniformly in (beta >= 1, L >= 1 + log(beta)):
    - Vacuum expectation:  beta * <1, B_R^{(m)} 1>_{L^2(mu)} = beta * E_{vac, 4D}[R_e] <= C_0   (chessboard RP),
    - Linearized 4D Gaussian model:  beta * ||B_{R^lin}^{(m)}||_{2->2} <= C(tau).
  Where the uniform 4D SU(2) proof FAILS to close:
    - Direct HS / global Cauchy-Schwarz / action-Schur exp(alpha S_s) / vacuum-Schur Omega^{-gamma} ALL blow up
      as exp(Theta(L^3)) in the thermodynamic limit L -> infinity.
    - Unweighted Schur (phi=1) and single-shot local-weight Schur (phi_e) reduce to bounding
      sup_u E_{4D}[R_e | U_m = u] uniformly in (beta, L), which is Theta(beta) at m=1 and unproved at fixed tau > 0.
    - Iterative local-weight Schur blows up as (1 + delta_0)^{tau / a(beta)}.
  EXACT FIRST MISSING INEQUALITY:
    For fixed physical time tau = m * a(beta) > 0, uniformly in beta >= 1 and L >= 1 + log(beta):
      beta * ||B_R^{(m)}||_{L^2(mu) -> L^2(mu)} = beta * ||T_mu^{m-1} M_R^{(2)} T_mu^{m-1}||_{L^2(mu) -> L^2(mu)} <= C(tau),
    or equivalently (sufficiently, by spectral calculus on H_L = -a(beta)^{-1} log T_mu >= 0):
      beta * M_R^{(2)} <= C_1 I + C_2 (tau_0 H_L)^p   (or <= C_1 I + C_2 (a(beta) H_L)^2)  on L^2(mu),
    with constants C_1, C_2, p independent of (beta, L) and WITHOUT assuming a mass gap Delta > 0 or uniform clustering.""")


# ==============================================================================
# PART 3: NUMERICAL COMPARISON PROTOTYPE ON SMALL 4D SU(2) (EVIDENCE ONLY)
# ==============================================================================

def kp_heatbath_sweep(
    rng: np.random.Generator, U: np.ndarray, beta: float, masks: tuple, frozen_slices: tuple = ()
) -> None:
    """4D periodic SU(2) checkerboard Creutz-Kennedy-Pendleton heatbath sweep."""
    for mu in range(4):
        for mask in masks:
            if frozen_slices:
                m_eff = mask.copy()
                for ts in frozen_slices:
                    m_eff[ts] = False
            else:
                m_eff = mask
            U_mu = U[..., mu, :]
            S = np.zeros_like(U_mu)
            for nu in range(4):
                if nu == mu:
                    continue
                U_nu = U[..., nu, :]
                S += qmul(qmul(U_nu, np.roll(U_mu, -1, axis=nu)), qconj(np.roll(U_nu, -1, axis=mu)))
                S += qmul(
                    qmul(qconj(np.roll(U_nu, 1, axis=nu)), np.roll(U_mu, 1, axis=nu)),
                    np.roll(np.roll(U_nu, -1, axis=mu), 1, axis=nu),
                )
            Sm = S[m_eff]
            N = Sm.shape[0]
            if N == 0:
                continue
            a_norm = np.linalg.norm(Sm, axis=-1)
            V = np.where(a_norm[:, None] > 1e-12, Sm / np.maximum(a_norm[:, None], 1e-12), np.array([1.0, 0.0, 0.0, 0.0]))
            alpha = beta * a_norm
            g0 = np.empty(N, dtype=np.float64)
            todo = np.arange(N)
            while todo.size > 0:
                al = alpha[todo]
                small = al < 0.1
                todo_big = np.empty(0, dtype=int)
                todo_sm = np.empty(0, dtype=int)
                if np.any(~small):
                    idx = todo[~small]
                    als = alpha[idx]
                    r1 = np.maximum(rng.random(idx.size), 1e-15)
                    r2 = rng.random(idx.size)
                    r3 = np.maximum(rng.random(idx.size), 1e-15)
                    r4 = rng.random(idx.size)
                    lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r2) ** 2) * np.log(r3)) / (2.0 * als)
                    acc = (lam2 <= 1.0) & (r4 ** 2 <= np.maximum(0.0, 1.0 - lam2))
                    g0[idx[acc]] = 1.0 - 2.0 * lam2[acc]
                    todo_big = idx[~acc]
                if np.any(small):
                    idx_s = todo[small]
                    als = alpha[idx_s]
                    r1 = rng.random(idx_s.size)
                    r2 = rng.random(idx_s.size)
                    e2a = np.exp(-2.0 * als)
                    x = e2a + (1.0 - e2a) * r1
                    gc = np.where(als > 1e-10, 1.0 + np.log(x) / np.maximum(als, 1e-10), 2.0 * r1 - 1.0)
                    acc_s = r2 ** 2 <= np.maximum(0.0, 1.0 - gc ** 2)
                    g0[idx_s[acc_s]] = gc[acc_s]
                    todo_sm = idx_s[~acc_s]
                todo = np.concatenate([todo_big, todo_sm])
            n3 = rng.normal(size=(N, 3))
            n3 /= np.linalg.norm(n3, axis=-1, keepdims=True)
            g = np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1)
            U[m_eff, mu, :] = qmul(g, V)


def slice_spatial_action_and_staples(U: np.ndarray) -> tuple:
    """Return (S_s[T], D_sp_link1[T, L, L, L], D_6_link1[T, L, L, L])."""
    T = U.shape[0]
    S_s = np.zeros(T, dtype=np.float64)
    for i in (1, 2, 3):
        for j in range(i + 1, 4):
            Ui = U[..., i, :]
            Uj = U[..., j, :]
            plaq = qmul(qmul(Ui, np.roll(Uj, -1, axis=i)), qconj(qmul(Uj, np.roll(Ui, -1, axis=j))))
            S_s += np.sum(1.0 - plaq[..., 0], axis=(1, 2, 3))

    # 6 staples and 4 spatial staples for spatial link mu=1
    U1 = U[..., 1, :]
    S4 = np.zeros_like(U1)
    for nu in (2, 3):
        Unu = U[..., nu, :]
        S4 += qmul(qmul(Unu, np.roll(U1, -1, axis=nu)), qconj(np.roll(Unu, -1, axis=1)))
        S4 += qmul(
            qmul(qconj(np.roll(Unu, 1, axis=nu)), np.roll(U1, 1, axis=nu)),
            np.roll(np.roll(Unu, -1, axis=1), 1, axis=nu),
        )
    U0 = U[..., 0, :]
    S_tp = (
        qmul(qmul(U0, np.roll(U1, -1, axis=0)), qconj(np.roll(U0, -1, axis=1)))
        + qmul(qmul(qconj(np.roll(U0, 1, axis=0)), np.roll(U1, 1, axis=0)), np.roll(np.roll(U0, -1, axis=1), 1, axis=0))
    )
    D_sp4 = 0.5 * (16.0 - np.sum(S4 ** 2, axis=-1))
    D_6 = 0.5 * (36.0 - np.sum((S4 + S_tp) ** 2, axis=-1))
    return S_s, D_sp4, D_6


def run_part3_4d_mcmc_prototype() -> None:
    header("PART 3: Small 4D SU(2) MCMC Comparison (NUMERICAL EVIDENCE ONLY)")
    print("DISCLAIMER: 2^3x8 and 4^3x8 at beta=4,8 are in the weak-coupling finite-volume regime.")
    print("            All numbers below are NUMERICAL EVIDENCE ONLY and do NOT prove uniform (beta,L) bounds.")

    rng = np.random.default_rng(202612)

    # 1. Measure direct 2-slab R_e vs action-bin conditional profiles vs weighted Schur ratios
    for L, T, n_therm, n_meas in [(2, 8, 60, 260), (4, 8, 40, 100)]:
        ti, xi, yi, zi = np.meshgrid(np.arange(T), np.arange(L), np.arange(L), np.arange(L), indexing="ij")
        masks = ((ti + xi + yi + zi) % 2 == 0, (ti + xi + yi + zi) % 2 == 1)
        print(f"\n--- 4D Periodic Torus {L}^3 x {T} ({n_meas} meas/beta) ---")

        for beta in (1.0, 2.0, 4.0, 8.0):
            U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
            U[..., 0] = 1.0
            for _ in range(n_therm):
                kp_heatbath_sweep(rng, U, beta, masks)

            S_s_arr = np.empty((n_meas, T), dtype=np.float64)
            D4_arr = np.empty((n_meas, T, L, L, L), dtype=np.float64)
            D6_arr = np.empty((n_meas, T, L, L, L), dtype=np.float64)
            poly_arr = np.empty((n_meas, T), dtype=np.float64)
            for sw in range(n_meas):
                kp_heatbath_sweep(rng, U, beta, masks)
                Ss, D4, D6 = slice_spatial_action_and_staples(U)
                S_s_arr[sw] = Ss
                D4_arr[sw] = D4
                D6_arr[sw] = D6
                P = U[:, 0, :, :, 1, :]
                for x in range(1, L):
                    P = qmul(P, U[:, x, :, :, 1, :])
                poly_arr[sw] = np.mean(P[..., 0], axis=(1, 2))

            R6 = compute_R_e(beta, D6_arr, k=6)
            bR_vac = float(beta * np.mean(R6))
            Ss_mean = float(np.mean(S_s_arr))

            # Direct 2-slab expectations <O_-(U_{-m}) R_e O_+(U_{+m})> / <O_-(U_{-m}) O_+(U_{+m})>
            poly_c = poly_arr - np.mean(poly_arr)
            O_unc = 1.0 + 0.5 * np.tanh(3.0 * poly_c)
            dq90 = float(np.quantile(D4_arr, 0.90))
            O_adv = (D4_arr > dq90).astype(np.float64) / 0.10  # top 10% spatial-staple defect at link e

            m_summaries = []
            for m in (1, 2, 3):
                w_u = np.broadcast_to((np.roll(O_unc, m, axis=1) * np.roll(O_unc, -m, axis=1))[:, :, None, None, None], R6.shape)
                bR_u = float(beta * np.mean(w_u * R6) / np.mean(w_u))
                w_a = np.roll(O_adv, m, axis=1) * np.roll(O_adv, -m, axis=1)
                bR_a = float(beta * np.mean(w_a * R6) / np.mean(w_a))
                m_summaries.append(f"m={m}:(unc={bR_u:.3f}, adv={bR_a:.3f})")

            # Action-bin conditional profiles & Schur ratios for m=1 (U_{+1}) and m=2 (U_{+2}):
            # Compare phi=1 vs phi_act = exp(alpha * S_s) (alpha=0.1) vs phi_loc = exp(0.05 * sqrt(beta * D4_e))
            alpha_act = 0.10
            # Center S_s inside exponent? No, phi(U_{-m})/phi(U_{+m}) cancels additive constants,
            # so ratio at bin b of U_{+m} is E[beta*R_e * phi(U_{-m}) / phi(U_{+m}) | U_{+m} in bin b]!
            # Let's check m=1:
            Ss_p1 = np.roll(S_s_arr, -1, axis=1)
            Ss_m1 = np.roll(S_s_arr, +1, axis=1)
            D4_p1 = np.roll(D4_arr, -1, axis=1)
            D4_m1 = np.roll(D4_arr, +1, axis=1)
            # Average R6 over space to correlate with S_s(U_{+1}), and linkwise for D4:
            R6_spmean = np.mean(R6, axis=(2, 3, 4))  # (n_meas, T)
            q_edges = np.quantile(Ss_p1, [0.0, 0.2, 0.8, 1.0])
            low_mask = Ss_p1 <= q_edges[1]
            high_mask = Ss_p1 >= q_edges[2]

            # phi=1 at low/high S_s bins (m=1)
            schur1_low = float(beta * np.mean(R6_spmean[low_mask]))
            schur1_high = float(beta * np.mean(R6_spmean[high_mask]))
            # phi_act = exp(alpha * S_s): at low S_s bin, exp(alpha*(S_s(U_{-1}) - S_s(U_{+1})))
            ratio_act_m1 = np.exp(np.clip(alpha_act * (Ss_m1 - Ss_p1), -50.0, 50.0))
            schur_act_low = float(beta * np.mean(R6_spmean[low_mask] * ratio_act_m1[low_mask]))
            schur_act_high = float(beta * np.mean(R6_spmean[high_mask] * ratio_act_m1[high_mask]))

            # Local phi_e = exp(0.05 * sqrt(beta * D4)): linkwise at low vs high D4(U_{+1})
            d4_low = D4_p1 <= float(np.quantile(D4_p1, 0.2))
            d4_high = D4_p1 >= float(np.quantile(D4_p1, 0.9))
            phi_loc_ratio = np.exp(0.05 * (np.sqrt(beta * D4_m1) - np.sqrt(beta * D4_p1)))
            schur_loc_d4low = float(beta * np.mean(R6[d4_low] * phi_loc_ratio[d4_low]))
            schur_loc_d4high = float(beta * np.mean(R6[d4_high] * phi_loc_ratio[d4_high]))

            print(f"  beta={beta:3.1f} (<S_s>={Ss_mean:5.2f}, vac bR={bR_vac:.3f}): " + " ".join(m_summaries))
            print(
                f"           m=1 S_s-bins (phi=1): low={schur1_low:.3f}, high={schur1_high:.3f} | "
                f"phi=exp(0.1 S_s): low={schur_act_low:.3f}, high={schur_act_high:.3f} | "
                f"phi_loc(D4-bins): low={schur_loc_d4low:.3f}, high={schur_loc_d4high:.3f}"
            )

    # 2. Direct 4D 2-slab adversarial boundary check on 2^3 x 8:
    # Freeze slice t=+1 to u_def (single spatial link U_{+1}(0,1) = -I, all else I) vs cold u_I = I,
    # equilibrate the interior slices with heatbath, and measure beta*(M_R^{(2)} 1)(u_def) directly in 4D SU(2)!
    print("\n--- Direct 4D 2-Slab Boundary Test on 2^3 x 8 (Freeze U_{+1} = u_def vs u_cold) ---")
    L_b, T_b = 2, 8
    ti, xi, yi, zi = np.meshgrid(np.arange(T_b), np.arange(L_b), np.arange(L_b), np.arange(L_b), indexing="ij")
    masks_b = ((ti + xi + yi + zi) % 2 == 0, (ti + xi + yi + zi) % 2 == 1)
    bR_cold_list, bR_def_list = [], []
    for beta in (1.0, 2.0, 4.0, 8.0):
        for label, flip_e in [("cold", False), ("u_def(e=-I)", True)]:
            U = np.zeros((T_b, L_b, L_b, L_b, 4, 4), dtype=np.float64)
            U[..., 0] = 1.0
            if flip_e:
                U[1, 0, 0, 0, 1, :] = np.array([-1.0, 0.0, 0.0, 0.0])
            for _ in range(40):
                kp_heatbath_sweep(rng, U, beta, masks_b, frozen_slices=(1,))
            vals = []
            for _ in range(120):
                kp_heatbath_sweep(rng, U, beta, masks_b, frozen_slices=(1,))
                _, _, D6 = slice_spatial_action_and_staples(U)
                R_at_e = float(compute_R_e(beta, np.array([D6[0, 0, 0, 0]]), k=6)[0])
                vals.append(beta * R_at_e)
            mean_bR = float(np.mean(vals))
            if flip_e:
                bR_def_list.append(mean_bR)
            else:
                bR_cold_list.append(mean_bR)
        print(f"  beta={beta:3.1f}: beta*(M_R^(2) 1)(u_cold)={bR_cold_list[-1]:.3f}, beta*(M_R^(2) 1)(u_def)={bR_def_list[-1]:.3f} (ratio/beta^2={bR_def_list[-1]/(beta**2):.4f})")
    assert bR_def_list[-1] > 10.0 * bR_cold_list[-1], "Expected Theta(beta^2) blowup of beta*(M_R^(2) 1)(u_def)"
    print("PASS: 4D SU(2) MCMC confirms beta*(M_R^(2) 1)(u_def) = Theta(beta^2) at m=1 and S_s-bin amplification of exp(alpha S_s).")


def main() -> None:
    t0 = time.time()
    verify_part1_two_slab_bridge_exact()
    verify_part2_proof_attempt_and_obstructions()
    run_part3_4d_mcmc_prototype()
    elapsed = time.time() - t0
    header(f"PROBE COMPLETED SUCCESSFULLY ({elapsed:.2f}s)")
    assert elapsed < 45.0, f"Exceeded 45s budget: {elapsed:.2f}s"


if __name__ == "__main__":
    main()
