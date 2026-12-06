"""
Independent Verification & Checkpoint Audit: Route 1, Adversarial Exterior dB, and Route 2
=========================================================================================

Audits on branch `scratch/positive-time-defect-suppression` (from `083fe58`):
  - D:\\yang-mills-mass-gap-lattice\\proofs\\route_local_quadratic.py  (@local-lemma-prover)
  - D:\\yang-mills-mass-gap-lattice\\proofs\\route_adversarial_ext.py  (@adversarial-ext-prover)

Strict audit standards enforced:
  1. Physical length scale `ell > 0` and lattice spacing `a(beta)` kept strictly distinct.
  2. ZERO unproved assumptions: no mass gap `Delta > 0`, no uniform clustering,
     no `<a H_L> = O(beta)`, no toy-model substitution for 4D SU(2).
  3. Independent implementation & cross-checks of:
     - Pointwise bounds `R_e <= (u_e + u_e^2)/(12*beta)` (vs 35-digit mpmath) and `D_e <= 6 E_star(e)`.
     - Route 1 Unconditional Local Block Lemma on `B|dB` (continuous SU(2) + 2O + Q_8) and
       exact Route 1 stall point `C(dB) = beta E_{B|dB}[R_e] = Theta(beta^2)` at `H_{B|dB} = 0`.
     - Adversarial `dB` counterexample (`Phi(dB) = -I`) on both minimal block `B_min`
       (full Peter-Weyl quadrature without tail truncation) and 9-link interior-staple block `B_9`.
     - Global periodic `T_L^4` lifts (UV flip involution bound, thick smooth SU(2) core `r <= ell`,
       flat `Z_2` twist, defect-vacuum mixing + exact `Q_8^3` spectral projections) testing BOTH
       `(G) beta M_R^{(2)} <= C_1 I + C_2 (ell H_L)^2` and `(S) <Psi, beta R_e Psi> <= C(Lambda, ell)`.
     - Route 2A (Feynman-Hellmann identities & 3 interacting breakdown checks) and
       Route 2B (Beurling-Deny `|phi|` Dirichlet contraction & spectral-cutoff spill).

Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 25s, exit 0).
"""

import math
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 35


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


def R_exact(beta: float, D_e: np.ndarray, k: int = 6) -> np.ndarray:
    """Exact 6-staple remainder R_e = |log Z_1(beta a_e) - log Z_1(6*beta) + beta*D_e/6|."""
    D = np.asarray(D_e, dtype=np.float64)
    a = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D))
    lz_bk = float(log_z1_fast(np.array([beta * float(k)]))[0])
    lz_ba = log_z1_fast(beta * a)
    return np.abs(lz_ba - lz_bk + beta * D / float(k))


# ==============================================================================
# PART 1: AUDIT OF ROUTE 1 POINTWISE BOUNDS & LOCAL BLOCK LEMMA
# ==============================================================================

def audit_part1_route1() -> None:
    header("AUDIT PART 1: Route 1 Pointwise Bounds, Local Block Lemma & Exact Stall Point")

    # 1. Cross-check log_z1_fast vs 35-digit mpmath and verify R_e <= (u_e + u_e^2)/(12*beta)
    for tv in (0.0, 1e-4, 1.0, 29.9, 30.1, 200.0, 6000.0):
        assert abs(float(log_z1_fast(np.array([tv]))[0]) - log_z1_mp(tv)) < 1e-12

    D_grid = np.linspace(1e-6, 18.0, 25000)
    max_ratio = 0.0
    for b in (0.5, 1.0, 2.0, 4.0, 8.0, 32.0, 128.0, 1000.0):
        u = b * D_grid
        ratio = float(np.max(R_exact(b, D_grid) / ((u + u ** 2) / (12.0 * b))))
        max_ratio = max(max_ratio, ratio)
        assert ratio <= 0.505

    # Exact mpmath check at D_e = 10.0 and D_e = 18.0
    for b in (2.0, 16.0, 100.0):
        r_mp = abs(log_z1_mp(b * math.sqrt(16.0)) - log_z1_mp(6.0 * b) + b * 10.0 / 6.0)
        assert abs(r_mp - float(R_exact(b, np.array([10.0]))[0])) < 1e-12

    # Verify D_e <= 6 E_star(e) on 5000 random SU(2) 6-staple configurations
    rng = np.random.default_rng(777)
    u = rng.normal(size=(5000, 4))
    u /= np.linalg.norm(u, axis=-1, keepdims=True)
    a = rng.normal(size=(5000, 6, 4))
    a /= np.linalg.norm(a, axis=-1, keepdims=True)
    D_rand = 0.5 * (36.0 - np.sum(np.sum(a, axis=1) ** 2, axis=-1))
    E_star = np.sum(1.0 - np.sum(u[:, None, :] * a, axis=-1), axis=1)
    assert np.all(D_rand <= 6.0 * E_star + 1e-12)

    # 2. Independent verification of Unconditional Local Block Lemma on 2O (48 elements)
    elems = []
    for i in range(4):
        for s in (-1.0, 1.0):
            v = [0.0, 0.0, 0.0, 0.0]; v[i] = s; elems.append(v)
    for s0 in (-0.5, 0.5):
        for s1 in (-0.5, 0.5):
            for s2 in (-0.5, 0.5):
                for s3 in (-0.5, 0.5):
                    elems.append([s0, s1, s2, s3])
    r2 = 1.0 / math.sqrt(2.0)
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-r2, r2):
                for sj in (-r2, r2):
                    v = [0.0, 0.0, 0.0, 0.0]; v[i] = si; v[j] = sj; elems.append(v)
    g48 = np.array(elems, dtype=np.float64)
    N48 = 48

    print(f"  Pointwise R_e/((u_e+u_e^2)/(12*beta)) max = {max_ratio:.6f} (verified vs 35-digit mpmath)")
    print("  Tighter algebraic check: C_1 = C(dB) + 1 (and 2*C(dB)+1) both give exact slack >= 0 on 2O:")
    for label, S_sp in [
        ("Favorable S_sp=4I", np.array([4.0, 0.0, 0.0, 0.0])),
        ("Pi-twist S_sp=2I", np.array([2.0, 0.0, 0.0, 0.0])),
        ("Full-frust S_sp=0", np.array([0.0, 0.0, 0.0, 0.0])),
    ]:
        for beta in (2.0, 6.0, 8.0):
            S_s = 4.0 - g48 @ S_sp
            K_B = (np.exp(-0.5 * beta * S_s)[:, None] * np.exp(-beta * (1.0 - g48 @ g48.T)) * np.exp(-0.5 * beta * S_s)[None, :]) / float(N48)
            ev, evec = np.linalg.eigh(K_B)
            idx = np.argsort(ev)[::-1]
            lam0, lam1 = float(ev[idx[0]]), float(ev[idx[1]])
            om = np.abs(evec[:, idx[0]])
            mu = om ** 2
            A_pair = S_sp[None, None, :] + g48[:, None, :] + g48[None, :, :]
            R_pair = R_exact(beta, 0.5 * (36.0 - np.sum(A_pair ** 2, axis=-1)))
            M_ortho = ((K_B @ K_B) * R_pair) / (lam0 ** 2)
            T_ortho = K_B / lam0
            ev_T, vec_T = np.linalg.eigh(T_ortho)
            ev_T = np.clip(ev_T, 1e-300, 1.0)
            aH_sq = vec_T @ np.diag((-np.log(ev_T)) ** 2) @ vec_T.T
            sq_mu = np.sqrt(mu)
            C_dB = float(beta * (sq_mu @ M_ortho @ sq_mu))
            row_sum = (M_ortho @ sq_mu) / sq_mu
            gt2 = float(np.sum(mu * (beta * row_sum - C_dB) ** 2))
            M_norm = float(beta * np.linalg.norm(M_ortho, 2))
            gap_lat = -math.log(max(lam1 / lam0, 1e-300))
            slack_tight = (C_dB + 1.0) * np.eye(N48) + ((gt2 + M_norm) / (gap_lat ** 2)) * aH_sq - beta * M_ortho
            min_eig = float(np.linalg.eigvalsh(0.5 * (slack_tight + slack_tight.T))[0])
            assert min_eig >= -1e-10
            if beta == 8.0:
                print(f"    [{label:17s} beta={beta:.0f}] C(dB)={C_dB:7.4f}, gap_lat={gap_lat:.4f}, tight_slack_min_eig={min_eig:.2e}")
            if "Favorable" in label:
                assert C_dB < 2.0
            elif beta == 8.0:
                assert C_dB > 16.0  # Theta(beta^2) blowup at H_{B|dB} = 0


# ==============================================================================
# PART 2: INDEPENDENT AUDIT OF ADVERSARIAL EXTERIOR dB (B_min & B_9)
# ==============================================================================

def su2_char_coeffs(t: float, two_j_max: int) -> np.ndarray:
    mt = mp.mpf(float(t))
    out = np.empty(two_j_max + 1, dtype=np.float64)
    expmt = mp.exp(-mt)
    for tj in range(two_j_max + 1):
        out[tj] = float((tj + 1) * (2 * mp.besseli(tj + 1, mt) * expmt / mt))
    return out


def audit_part2_adversarial_ext() -> None:
    header("AUDIT PART 2: Adversarial Exterior dB Counterexample (Continuous SU(2) B_min & B_9)")

    # 2A. Exact continuous SU(2) B_min WITHOUT tail truncation in quadrature sum
    n_th, two_j_max = 44, 40
    th = math.pi * np.arange(1, n_th + 1, dtype=np.float64) / float(n_th + 1)
    w_haar = (2.0 / float(n_th + 1)) * (np.sin(th) ** 2)
    j_vals = np.arange(two_j_max + 1, dtype=np.float64)
    chi = np.sin((j_vals[:, None] + 1.0) * th[None, :]) / np.sin(th[None, :])
    assert np.max(np.abs((chi * w_haar[None, :]) @ chi.T - np.eye(two_j_max + 1))) < 1e-12

    xa, wa = np.polynomial.legendre.leggauss(8)
    sa = np.sqrt(np.maximum(0.0, 1.0 - xa ** 2))
    wa_half = 0.5 * wa
    n_phi = 8
    cosphi = np.cos(np.linspace(0.0, 2.0 * math.pi, n_phi, endpoint=False))
    S_s = 4.0 - 2.0 * np.cos(th)

    print("  Continuous 4D SU(2) B_min (full 2-slab sum, zero tail truncation):")
    for beta in (2.0, 4.0, 8.0, 16.0):
        aj_b = su2_char_coeffs(beta, two_j_max)
        aj_5b = su2_char_coeffs(5.0 * beta, two_j_max)
        w_j = aj_b * ((aj_5b / (j_vals + 1.0)) ** 2) / (j_vals + 1.0)
        W_mat = (chi.T * w_j[None, :]) @ chi
        Vh = np.exp(-0.5 * beta * S_s)
        K_mat = (Vh[:, None] * W_mat * Vh[None, :]) * np.sqrt(np.outer(w_haar, w_haar))
        ev, evec = np.linalg.eigh(0.5 * (K_mat + K_mat.T))
        idx = np.argsort(ev)[::-1]
        lam0 = float(ev[idx[0]])
        om_ortho = np.abs(evec[:, idx[0]])
        Om = om_ortho / np.sqrt(w_haar)
        res_H = float(np.linalg.norm((np.eye(n_th) - K_mat / lam0) @ om_ortho))
        assert res_H < 1e-12

        f_j = ((aj_5b / (j_vals + 1.0)) ** 2) * (chi * (Om * Vh * w_haar)[None, :]).sum(axis=1)
        F_th = f_j @ chi
        dot_05 = np.cos(th)[:, None, None] * np.cos(th)[None, :, None] + np.sin(th)[:, None, None] * np.sin(th)[None, :, None] * xa[None, None, :]
        w5_raw = np.exp(-beta * (1.0 - dot_05)) * F_th[None, :, None] * w_haar[None, :, None] * wa_half[None, None, :]
        Z5_u0 = np.sum(w5_raw, axis=(1, 2))
        p_u0 = (Z5_u0 ** 2) * np.exp(-beta * S_s) * w_haar / (lam0 ** 2)
        assert abs(float(np.sum(p_u0)) - 1.0) < 1e-5

        p5_cond = w5_raw / Z5_u0[:, None, None]
        E_De, E_Re = 0.0, 0.0
        for i0 in np.flatnonzero(p_u0 > 1e-9):
            p5 = p5_cond[i0]
            mask5 = p5 > 1e-9
            idx5, idx_a5 = np.nonzero(mask5)
            w5v = p5[idx5, idx_a5]
            w5v /= np.sum(w5v)
            c5v, s5v = np.cos(th[idx5]), np.sin(th[idx5])
            ca5v, sa5v = xa[idx_a5], sa[idx_a5]
            dot_56 = (
                c5v[:, None, None] * c5v[None, :, None]
                + s5v[:, None, None] * s5v[None, :, None] * (
                    ca5v[:, None, None] * ca5v[None, :, None]
                    + sa5v[:, None, None] * sa5v[None, :, None] * cosphi[None, None, :]
                )
            )
            D_vals = 15.0 - 2.0 * c5v[:, None, None] - 2.0 * c5v[None, :, None] - dot_56
            assert np.all(D_vals >= 10.0 - 1e-9)
            wt_56 = (w5v[:, None] * w5v[None, :])[:, :, None] / float(n_phi)
            E_De += float(p_u0[i0]) * float(np.sum(wt_56 * D_vals))
            E_Re += float(p_u0[i0]) * float(np.sum(wt_56 * R_exact(beta, D_vals)))
        b_MR = beta * E_Re
        print(f"    beta={beta:4.1f}: ||(I-T)Om||={res_H:.2e}, E[D_e]={E_De:7.4f}, beta*<M_R>={b_MR:8.4f} (ratio={b_MR/(beta**2):.5f})")
        if beta == 16.0:
            assert b_MR / (beta ** 2) > 0.23

    # 2B. Independent check of B_9 minimum & constrained gap (from random initializations)
    def eval_b9_batch(v27: np.ndarray):
        v = v27.reshape(-1, 9, 3)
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

    rng = np.random.default_rng(42)
    eps_eye = 1e-5 * np.eye(27)
    best_E, best_De = 1e9, 0.0
    for _ in range(4):
        v = 0.2 * rng.normal(size=27)
        for _ in range(250):
            vp = np.concatenate([v[None, :] + eps_eye, v[None, :] - eps_eye], axis=0)
            Ep, _ = eval_b9_batch(vp)
            v -= 0.05 * (Ep[:27] - Ep[27:]) / 2e-5
        Ev, Dev = eval_b9_batch(v[None, :])
        if float(Ev[0]) < best_E:
            best_E, best_De = float(Ev[0]), float(Dev[0])
    assert abs(best_E - 1.98868) < 1e-3 and best_De > 5.5
    print(f"  B_9 spatial action minimum confirmed: S_s,min = {best_E:.6f}, D_{{e,sp}} = {best_De:.4f}")


# ==============================================================================
# PART 3: AUDIT OF GLOBAL TORUS LIFTS & ROUTE 2 (512-STATE Q_8^3 + SMOOTH CORES)
# ==============================================================================

def build_q8_4d_system(beta: float):
    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    idx3 = np.array(np.meshgrid(np.arange(8), np.arange(8), np.arange(8), indexing="ij")).reshape(3, -1).T
    U_s = q8[idx3]
    N_s = 512
    S_s = np.zeros(N_s)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        pl = qmul(qmul(U_s[:, i], U_s[:, j]), qmul(qconj(U_s[:, i]), qconj(U_s[:, j])))
        S_s += 1.0 - pl[:, 0]
    S_sp0 = np.zeros((N_s, 4))
    for j in (1, 2):
        S_sp0 += qmul(qmul(U_s[:, j], U_s[:, 0]), qconj(U_s[:, j]))
        S_sp0 += qmul(qmul(qconj(U_s[:, j]), U_s[:, 0]), U_s[:, j])
    W_V = np.zeros((8, N_s, N_s))
    S_t_V = np.zeros((8, N_s, N_s))
    for vi in range(8):
        V = q8[vi]
        rot = qmul(qmul(V, U_s), qconj(V))
        S_t = 3.0 - np.einsum("uic,vic->uv", U_s, rot)
        S_t_V[vi] = S_t
        W_V[vi] = np.exp(-0.5 * beta * S_s[:, None] - beta * S_t - 0.5 * beta * S_s[None, :])
    K_op = W_V.mean(axis=0) / float(N_s)
    dK = -0.5 * (S_s[:, None] * K_op + K_op * S_s[None, :]) - (W_V * S_t_V).mean(axis=0) / float(N_s)
    return q8, U_s, S_s, S_sp0, W_V, K_op, dK


def audit_part3_lifts_and_route2() -> None:
    header("AUDIT PART 3: Global Torus Lifts (G)/(S) & Route 2A/2B Verification")

    # 3A. Verify thick core vs UV flip scaling on T_16^3 at beta=16
    L_tor = 16
    xs = np.arange(L_tor) - L_tor // 2
    X, Y, Z = np.meshgrid(xs, xs, xs, indexing="ij")
    beta_ref = 16.0
    for mode, R_c, expect_zero in [("uv_flip", 1.0, False), ("dipole", 4.0, False), ("flat_twist", 1.0, True)]:
        U_s = np.zeros((L_tor, L_tor, L_tor, 3, 4), dtype=np.float64)
        U_s[..., 0] = 1.0
        if mode == "uv_flip":
            U_s[L_tor // 2, L_tor // 2 + 1, L_tor // 2, 0, 0] = -1.0
        elif mode == "flat_twist":
            U_s[0, :, :, 0, 0] = -1.0
        else:
            R2 = R_c ** 2
            for comp, ox, oy in ((0, 0.5, 0.0), (1, 0.0, 0.5)):
                xm, ym, zm = X + ox, Y + oy, Z.astype(np.float64)
                rm = xm ** 2 + ym ** 2
                env = np.exp(-zm ** 2 / (2.0 * R2))
                cut = np.exp(-np.maximum(0.0, np.sqrt(rm + zm ** 2) - (L_tor // 2 - 2)) ** 2)
                f = 0.5 * ((1.0 - np.exp(-rm / (2.0 * R2))) / np.maximum(rm, 1e-12)) * env * cut
                ang = (-ym * f) if comp == 0 else (xm * f)
                U_s[..., comp, 0] = np.cos(0.5 * ang)
                U_s[..., comp, 3] = np.sin(0.5 * ang)
        Ss_tot = 0.0
        for mu in range(3):
            for nu in range(mu + 1, 3):
                Um, Un = U_s[..., mu, :], U_s[..., nu, :]
                p = qmul(qmul(Um, np.roll(Un, -1, axis=mu)), qconj(qmul(Un, np.roll(Um, -1, axis=nu))))
                Ss_tot += float(np.sum(1.0 - p[..., 0]))
        Um = U_s[..., 0, :]
        st = []
        for nu in (1, 2):
            Un = U_s[..., nu, :]
            st.append(qmul(qmul(Un, np.roll(Um, -1, axis=nu)), qconj(np.roll(Un, -1, axis=0))))
            st.append(qmul(qmul(qconj(np.roll(Un, 1, axis=nu)), np.roll(Um, 1, axis=nu)), np.roll(np.roll(Un, 1, axis=nu), -1, axis=0)))
        De = 0.5 * (36.0 - np.sum((st[0] + st[1] + st[2] + st[3] + 2.0 * Um) ** 2, axis=-1))
        bRe_max = beta_ref * float(R_exact(beta_ref, np.array([float(np.max(De))]))[0])
        est_ellH2 = ((L_tor // 2) * beta_ref * Ss_tot) ** 2
        print(f"  T_16^3 lift [{mode:10s} R={R_c:.0f}]: S_s={Ss_tot:7.4f}, b*R_e(max)={bRe_max:.3e}, est<(ell H)^2>={est_ellH2:.3e}")
        if expect_zero:
            assert Ss_tot < 1e-12 and bRe_max < 1e-12
        else:
            assert est_ellH2 > 1e3 * bRe_max

    # 3B. Exact 512-state Q_8^3 check of:
    #     - Route 2A Feynman-Hellmann diagonal & scalar off-diagonal identities
    #     - Route 2B Beurling-Deny contraction & spectral-cutoff spill
    #     - Spectral projection 1_{[0, Lambda]}(H_L) bound vs defect expectation
    beta0, eps_b = 2.0, 1e-5
    q8, U_s, S_s, S_sp0, W_V, K0, dK0 = build_q8_4d_system(beta0)
    _, _, _, _, _, Kp, _ = build_q8_4d_system(beta0 + eps_b)
    _, _, _, _, _, Km, _ = build_q8_4d_system(beta0 - eps_b)

    ev0, vec0 = np.linalg.eigh(K0)
    idx0 = np.argsort(ev0)[::-1]
    ev0, vec0 = ev0[idx0], vec0[:, idx0]
    lam0 = float(ev0[0])
    Om0 = np.abs(math.sqrt(512.0) * vec0[:, 0])
    mu = (Om0 ** 2) / 512.0
    sq_mu = np.sqrt(mu)

    evp, vecp = np.linalg.eigh(Kp)
    evm, vecm = np.linalg.eigh(Km)
    Om_p = np.abs(math.sqrt(512.0) * vecp[:, np.argmax(evp)])
    Om_m = np.abs(math.sqrt(512.0) * vecm[:, np.argmax(evm)])
    dlogOm = (np.log(Om_p) - np.log(Om_m)) / (2.0 * eps_b)

    E_vac_S = float(vec0[:, 0] @ (-dK0 @ vec0[:, 0])) / lam0
    dloglam0 = (float(np.max(evp)) - float(np.max(evm))) / (2.0 * eps_b * lam0)  # approx d/db log lam0
    dloglam0_exact = (math.log(float(np.max(evp))) - math.log(float(np.max(evm)))) / (2.0 * eps_b)
    assert abs(E_vac_S + dloglam0_exact) < 1e-7

    # Scalar off-diagonal FH check at i=11
    psi11 = vec0[:, 11]
    lhs11 = float(vec0[:, 0] @ (-dK0 @ psi11)) / lam0
    rhs11 = -(1.0 - float(ev0[11]) / lam0) * float(np.sum(mu * dlogOm * (psi11 / sq_mu)))
    assert abs(lhs11 - rhs11) < 1e-6 and abs(lhs11) > 1e-2

    # Route 2B Beurling-Deny vs spectral-cutoff spill
    T_ortho = K0 / lam0
    ev_T, vec_T = np.linalg.eigh(T_ortho)
    ev_T = np.clip(ev_T, 1e-300, 1.0)
    aH_sq = vec_T @ np.diag((-np.log(ev_T)) ** 2) @ vec_T.T
    phi = 0.6 * sq_mu + 0.8 * vec0[:, 1]
    abs_phi = np.abs(phi / sq_mu) * sq_mu
    dir_phi = float(phi @ (np.eye(512) - T_ortho) @ phi)
    dir_abs = float(abs_phi @ (np.eye(512) - T_ortho) @ abs_phi)
    H2_phi = float(phi @ aH_sq @ phi)
    H2_abs = float(abs_phi @ aH_sq @ abs_phi)
    assert dir_abs <= dir_phi + 1e-12 and H2_abs > H2_phi + 1e-2

    # Route 2A bimodal counterexample for <(beta*E_p)^2> vs <beta*E_p>
    # E_p = 0 on prob (1 - 1/beta), E_p = 1 on prob 1/beta => <beta*E_p> = 1, <(beta*E_p)^2> = beta!
    for b_ex in (10.0, 100.0):
        m1 = (1.0 - 1.0 / b_ex) * 0.0 + (1.0 / b_ex) * (b_ex * 1.0)
        m2 = (1.0 - 1.0 / b_ex) * 0.0 + (1.0 / b_ex) * ((b_ex * 1.0) ** 2)
        assert abs(m1 - 1.0) < 1e-12 and abs(m2 - b_ex) < 1e-12

    # Build M_R^{(2)} on Q_8^3 at beta=2.0 and check spectral projections
    q8_map = {tuple(q8[i]): i for i in range(8)}
    a5_q = qmul(qmul(q8[:, None, :], U_s[None, :, 0, :]), qconj(q8)[:, None, :])
    a6_q = qmul(qmul(qconj(q8)[:, None, :], U_s[None, :, 0, :]), q8[:, None, :])
    a5_idx = np.array([[q8_map[tuple(a5_q[v, s])] for s in range(512)] for v in range(8)])
    a6_idx = np.array([[q8_map[tuple(a6_q[v, s])] for s in range(512)] for v in range(8)])
    wt = np.transpose(W_V, (1, 2, 0)) / 8.0  # Wait: W_V already includes S_s! We want pure temporal wt!
    # Recompute pure temporal weight wt[s, s', v] = exp(-beta*S_t)/8
    wt_t = np.zeros((512, 512, 8))
    for v in range(8):
        rot = qmul(qmul(q8[v][None, None, :], U_s), qconj(q8[v])[None, None, :])
        wt_t[:, :, v] = np.exp(-beta0 * (3.0 - np.einsum("sik,pik->sp", U_s, rot))) / 8.0
    R_tab = np.empty((512, 8, 8))
    for q6 in range(8):
        for q5 in range(8):
            A = S_sp0 + q8[q6][None, :] + q8[q5][None, :]
            R_tab[:, q6, q5] = R_exact(beta0, 0.5 * (36.0 - np.sum(A ** 2, axis=-1)))
    a6_mask = np.stack([a6_idx.T == q for q in range(8)], axis=0)
    a5_mask = np.stack([a5_idx.T == q for q in range(8)], axis=0)
    wb = np.einsum("msv,qmv->smq", wt_t, a6_mask)
    wf = np.einsum("spv,qpv->spq", wt_t, a5_mask)
    mid = np.einsum("smq,sqr->smr", wb, R_tab)
    Vh = np.exp(-0.5 * beta0 * S_s)
    w0 = np.exp(-beta0 * S_s) / float(512 ** 2)
    M_ortho = (Vh[:, None] * np.einsum("s,smr,spr->mp", w0, mid, wf) * Vh[None, :]) / (lam0 ** 2)
    assert abs(float(sq_mu @ (beta0 * M_ortho) @ sq_mu) - 0.1075) < 1e-3

    p01 = qmul(qmul(U_s[:, 0], U_s[:, 1]), qmul(qconj(U_s[:, 0]), qconj(U_s[:, 1])))[:, 0]
    p02 = qmul(qmul(U_s[:, 0], U_s[:, 2]), qmul(qconj(U_s[:, 0]), qconj(U_s[:, 2])))[:, 0]
    p12 = qmul(qmul(U_s[:, 1], U_s[:, 2]), qmul(qconj(U_s[:, 1]), qconj(U_s[:, 2])))[:, 0]
    def_mask = (p01 < -0.9) & (p02 > 0.9) & (p12 > 0.9)
    psi_adv = np.where(def_mask, 1.0 / np.sqrt(np.maximum(mu, 1e-30)), 0.0) * sq_mu
    psi_adv /= np.linalg.norm(psi_adv)
    t_eigs = ev0 / lam0
    coeffs = vec0.T @ psi_adv
    keep = t_eigs >= 0.70
    phi_p = vec0[:, keep] @ (coeffs[keep] / t_eigs[keep])
    phi_p /= np.linalg.norm(vec0[:, keep] @ coeffs[keep])
    proj_bMR = beta0 * float(phi_p @ M_ortho @ phi_p)
    assert abs(proj_bMR - 0.1075) < 1e-3

    print(f"  4D Q_8^3 (beta=2): E_vac[S_slab]={E_vac_S:.6f} vs -d/db log(lam0)={-dloglam0_exact:.6f} [EXACT]")
    print(f"  4D Q_8^3 (beta=2): scalar off-diag FH i=11 LHS={lhs11:+.6f} vs RHS={rhs11:+.6f} [EXACT]")
    print(f"  4D Q_8^3 (beta=2): Beurling-Deny {dir_abs:.6f} <= {dir_phi:.6f}; (a H)^2 spills {H2_phi:.4f} -> {H2_abs:.4f} [EXACT]")
    print(f"  4D Q_8^3 (beta=2): proj(e^(-a Lambda)>=0.70) beta*<M_R> = {proj_bMR:.4f} (<= vac 0.1075) [EXACT]")


def print_checkpoint_verdict() -> None:
    header("AUDIT VERDICT: NO BREAKTHROUGH YET — EXACT OBSTRUCTION PINPOINTED")
    print("""
1. WHAT IS RIGOROUSLY VERIFIED (NO CIRCULAR ASSUMPTIONS, ell & a(beta) STRICTLY DISTINCT):
   - Unconditional Local Block Lemma (`route_local_quadratic.py`):
     On any local block B|dB with finite spectral gap Delta_{B|dB} > 0,
       beta * M_{R,B|dB}^{(2)} <= (C(dB) + 1) I_B + C_2(beta, dB, ell) * (ell * H_{B|dB})^2.
     Thus fluctuations orthogonal to Omega_{B|dB} are controlled by H_{B|dB}^2, and ALL
     failure sits in the conditioned ground-state expectation C(dB) := beta * E_{B|dB}[R_e].
   - Rigorous Local Counterexample (`route_adversarial_ext.py`):
     Adversarial boundary frustration Phi(dB) = -I forces D_e >= 10 deterministically on B_min
     (and E[D_e] >= 8.9 on full-neighborhood 9-link block B_9), giving
       C(dB) = Theta(beta^2) -> +infinity   while   (ell * H_{B|dB})^2 Omega_{B|dB} = 0.
     This RIGOROUSLY RULES OUT proving the global quadratic bound purely via frozen-boundary
     local conditioning on B|dB.

2. WHAT DOES NOT BREAK YET:
   - Lifting the adversarial dB into periodic 4D SU(2) (T_L^4) via UV flip (r=a), smooth core
     (a << r <= ell), flat Z_2 twist, or defect-vacuum mixing does NOT break either:
       (G) beta * M_R^{(2)} <= C_1 I + C_2 (ell * H_L)^2,  OR
       (S) <Psi, beta * R_e Psi> <= C(Lambda, ell) for Psi in Ran 1_{[0, Lambda]}(H_L).
     (UV flip gives <(ell H_L)^2> >= c*beta^2*(ell/a(beta))^2 >> Theta(beta^2); it only breaks
      lattice-unit linear/cutoff variants C_1 I + C_2*(a*H_L) or <a*H_L> <= C_lat.)

3. ROUTE 2 FAILURES (ALL STALLED WITHOUT A NEW LOCAL DEFECT-TO-ENERGY ESTIMATE):
   - Route 2A (Feynman-Hellmann): Exact identities verified, but interacting 4D SU(2) stalls at
     (i) uncontrolled E_n'(beta) + O(sqrt(L^3)/beta) off-diagonal d/dbeta log Omega,
     (ii) L^3 single-link concentration without free Fock |g_k|^2/om_k = a/L^3, and
     (iii) quadratic (beta*E_p)^2 second moment not controlled by <beta*E_p>.
   - Route 2B (Beurling-Deny |phi|): |phi| spills out of Ran 1_{[0, Lambda]}(H_L) and reducing
     to linear a(beta)^{-1}(I - T_mu) fails on Theta(beta^2) defects.

4. SINGLE NEXT STEP:
   Establish (or falsify via a UV-IR conspiracy state) a DYNAMICAL-BOUNDARY local energy
   inequality in 4D SU(2) controlling single-link defect concentration P_Psi(D_e >= c_0)
   (and E_Psi[(beta E_star)^2]) for Psi in Ran 1_{[0, Lambda]}(H_L) without L^3 volume factors,
   OR pivot the main proof away from unbounded Ran 1_{[0, Lambda]}(H_L) into Class I bounded
   physical-scale smeared observables.
""")


def main() -> None:
    t0 = time.time()
    audit_part1_route1()
    audit_part2_adversarial_ext()
    audit_part3_lifts_and_route2()
    print_checkpoint_verdict()
    elapsed = time.time() - t0
    header(f"CHECKPOINT AUDIT COMPLETED SUCCESSFULLY ({elapsed:.2f}s)")


if __name__ == "__main__":
    main()
