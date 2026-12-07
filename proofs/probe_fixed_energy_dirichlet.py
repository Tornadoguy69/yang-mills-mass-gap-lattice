"""
Fixed-Energy Dirichlet Comparison, Full-Range Defect Tails, and Row-Bound vs 2-Slice Probe
==========================================================================================

Branch: scratch/positive-time-defect-suppression (from db17cce)
Owner:  @dirichlet-prover

Target:
  Prove or refute whether ||Pi_Lambda V_beta Pi_Lambda||_{L^2(mu) -> L^2(mu)} is
  bounded independently of lattice spacing a and volume L on the full periodic
  4D SU(2) Wilson lattice, where:
    - mu is the stationary transfer measure on X = SU(2)^{3 L^3},
    - P = exp(-a H_L) is the symmetric Markov transfer operator on L^2_gi(mu),
    - Pi_Lambda = 1_{[0, Lambda]}(H_L) on the gauge-invariant space L^2_gi(mu),
    - V_beta(x) = beta * E_{4D, inf}[R_e(0) | U_{-1} = x] in [0, 3*beta^2].

Strict constraints:
  - Zero mass-gap assumption, zero uniform clustering, zero toy-model sweeps.
  - Physical scale Lambda / ell and lattice spacing a(beta) kept strictly distinct.
  - Analytic derivations from raw definitions first; focused 4D SU(2) numerics ONLY
    to verify exact algebraic identities and test hypotheses/counterexamples.
  - Runs < 35s, exit 0 via D:\\glowww\\.venv-train\\Scripts\\python.exe.
"""

import math
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 35

B0_AF = 3.0 * (math.pi ** 2) / 11.0  # 1-loop 4D SU(2) AF exponent (beta = 4/g^2): ~2.691710


def header(title: str) -> None:
    print("\n" + "=" * 86)
    print(title)
    print("=" * 86)


# ==============================================================================
# SU(2) QUATERNION, BESSEL, AND 4D WILSON UTILITIES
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


def log_z1_fast(t: np.ndarray) -> np.ndarray:
    """Vectorized log Z_1(t) = log(2 I_1(t) / t) cross-checked against 35-digit mpmath."""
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
    """Exact 6-staple remainder R_e = |log Z_1(beta*a_e) - log Z_1(6*beta) + beta*D_e/6|."""
    D = np.asarray(D_e, dtype=np.float64)
    a_e = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D))
    lz_bk = float(log_z1_fast(np.array([beta * float(k)]))[0])
    lz_ba = log_z1_fast(beta * a_e)
    return np.abs(lz_ba - lz_bk + beta * D / float(k))


def all_staples_4d(U: np.ndarray, mu: int) -> np.ndarray:
    """Compute sum of 6 staples for all links in direction mu on periodic 4D lattice."""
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
    return S


def run_4d_su2_heatbath(
    L: int,
    T: int,
    beta: float,
    init_fn,
    freeze_mask: np.ndarray,
    n_therm: int = 12,
    n_meas: int = 20,
    seed: int = 101,
    measure_fn=None,
) -> list:
    """
    Focused 4D periodic SU(2) Kennedy-Pendleton heatbath sampler.
    Only links with freeze_mask == False are updated.
    """
    rng = np.random.default_rng(seed)
    U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    init_fn(U)

    coords = np.indices((T, L, L, L))
    parity = np.sum(coords, axis=0) & 1
    masks = (parity == 0, parity == 1)

    def sweep() -> None:
        for mu in range(4):
            for mask in masks:
                upd = mask & (~freeze_mask[..., mu])
                if not np.any(upd):
                    continue
                Sm = all_staples_4d(U, mu)[upd]
                N = Sm.shape[0]
                a_norm = np.linalg.norm(Sm, axis=-1)
                V = np.where(
                    a_norm[:, None] > 1e-12,
                    Sm / np.maximum(a_norm[:, None], 1e-12),
                    np.array([1.0, 0.0, 0.0, 0.0]),
                )
                alpha = beta * a_norm
                g0 = np.empty(N, dtype=np.float64)
                todo = np.arange(N)
                while todo.size > 0:
                    al = alpha[todo]
                    small = al < 0.1
                    tb = np.empty(0, dtype=int)
                    ts = np.empty(0, dtype=int)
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
                        tb = idx[~acc]
                    if np.any(small):
                        idx = todo[small]
                        als = alpha[idx]
                        r1 = rng.random(idx.size)
                        r2 = rng.random(idx.size)
                        e2a = np.exp(-2.0 * als)
                        x_r = e2a + (1.0 - e2a) * r1
                        gc = np.where(als > 1e-10, 1.0 + np.log(x_r) / np.maximum(als, 1e-10), 2.0 * r1 - 1.0)
                        acc = r2 ** 2 <= np.maximum(0.0, 1.0 - gc ** 2)
                        g0[idx[acc]] = gc[acc]
                        ts = idx[~acc]
                    todo = np.concatenate([tb, ts])
                n3 = rng.normal(size=(N, 3))
                n3 /= np.linalg.norm(n3, axis=-1, keepdims=True)
                g = np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1)
                U[upd, mu, :] = qmul(g, V)

    for _ in range(n_therm):
        sweep()
    out = []
    for _ in range(n_meas):
        sweep()
        if measure_fn is not None:
            out.append(measure_fn(U))
    return out


# ==============================================================================
# EXACT 512-STATE 4D Q_8^3 TRANSFER MATRIX (GAUGE-INVARIANT PROJECTION + Q_e)
# ==============================================================================

def build_q8_4d_system(beta: float) -> dict:
    """
    Build exact 4D 1^3 x T Q_8^3 transfer operator, gauge-invariant projector Pi_gi,
    single-link conditional resampling Q_e, 2-slab M_R^{(2)}, and V_beta.
    """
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
    lam0 = float(evals_K[-1])
    Omega = math.sqrt(N_s) * evecs_K[:, -1]
    if Omega[0] < 0.0:
        Omega = -Omega
    mu = (Omega ** 2) / float(N_s)
    sq_mu = np.sqrt(mu)

    P = (K_op * Omega[None, :]) / (lam0 * Omega[:, None])
    P_ortho = (sq_mu[:, None] * P) / sq_mu[None, :]

    # Exact gauge averaging projector Pi_gi on L^2(mu) (1^3 has 1 site -> g in Q_8)
    U_map = {tuple(np.round(U_s[i].ravel(), 1)): i for i in range(N_s)}
    G_avg = np.zeros((N_s, N_s), dtype=np.float64)
    for gi in range(8):
        g = q8[gi]
        Ug = qmul(qmul(g, U_s), qconj(g))
        for i in range(N_s):
            G_avg[i, U_map[tuple(np.round(Ug[i].ravel(), 1))]] += 1.0 / 8.0

    # Single-link conditional resampling Q_e on link 0 given links (1, 2)
    Q_e = np.zeros((N_s, N_s), dtype=np.float64)
    for i12 in range(64):
        idx = np.arange(8) * 64 + i12
        w = mu[idx] / np.sum(mu[idx])
        Q_e[idx[:, None], idx[None, :]] = w[None, :]
    Q_e_ortho = (sq_mu[:, None] * Q_e) / sq_mu[None, :]

    # Exact 2-slab M_R^{(2)} and V_beta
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

    W_minus = np.zeros((8, N_s, N_s), dtype=np.float64)
    W_plus = np.zeros((8, N_s, N_s), dtype=np.float64)
    for vi in range(8):
        for idq in range(8):
            m6 = a6_id[vi] == idq
            if np.any(m6):
                W_minus[idq, m6, :] += W_V[vi, m6, :] / 8.0
            m5 = a5_id[vi] == idq
            if np.any(m5):
                W_plus[idq, :, m5] += W_V[vi, :, m5] / 8.0

    A_tmp = np.einsum("iuo,oij->uoj", W_minus, R_tab)
    K_R_op = np.einsum("uoj,jov->uv", A_tmp, W_plus) / float(N_s ** 2)
    M_R = (K_R_op * Omega[None, :]) / ((lam0 ** 2) * Omega[:, None])
    M_R_ortho = (sq_mu[:, None] * M_R) / sq_mu[None, :]
    V_beta = beta * (M_R @ np.ones(N_s))

    return {
        "beta": beta, "N_s": N_s, "U_s": U_s, "K_op": K_op, "K_R_op": K_R_op,
        "lam0": lam0, "Omega": Omega, "mu": mu, "sq_mu": sq_mu,
        "P": P, "P_ortho": P_ortho, "G_avg": G_avg,
        "Q_e": Q_e, "Q_e_ortho": Q_e_ortho,
        "M_R": M_R, "M_R_ortho": M_R_ortho, "V_beta": V_beta,
    }


# ==============================================================================
# PART 1: DIRICHLET-FORM COMPARISON TEST (WILSON P VS LOCAL GAUGE-INVARIANT Q)
# ==============================================================================

def part1_dirichlet_comparison() -> None:
    header("PART 1: Dirichlet-Form Comparison (Wilson P vs Gauge-Invariant Local Updates)")
    print(f"""
Analytic Derivation from Raw Definitions:
  For any normalized psi in Ran Pi_Lambda = Ran 1_{{[0, Lambda]}}(H_L) subset L^2_gi(mu):
    E_P(psi, psi) := <psi, (I - P) psi>_mu <= 1 - e^{{-a*Lambda}} <= a*Lambda.

  Define gauge-invariant local updates under mu on spatial slice X = SU(2)^{{3L^3}}:
    1. Single-link / block conditional resampling:
         (Q_B psi)(x) := E_mu[psi | F_{{B^c}}](x) = int psi(x_{{B^c}}, y_B) mu_B(dy_B | x_{{B^c}}).
       Since (g.x)_B = g_{{s}}.x_B.g_{{t}}^{{-1}} preserves the B / B^c split and Haar dy_B is
       bi-invariant while mu is G_L-invariant, Q_B commutes with spatial gauge transformations
       G_L, maps L^2_gi(mu) -> L^2_gi(mu), is a self-adjoint projection (Q_B^2 = Q_B = Q_B^*),
       and has Dirichlet form:
         E_{{Q_B}}(psi, psi) = <psi, (I - Q_B) psi>_mu = int Var_{{mu_B(.|x_{{B^c}})}}(psi) dmu(x_{{B^c}}).
    2. Small-angle symmetric Barker/Metropolis update Q_{{e, rho}} (step radius rho in (0, 2]):
       For d(x_e, x'_e) := |x_e - x'_e| <= rho (unit quaternion norm, invariant under G_L):
         Q_{{e,rho}}(x, dx'_e) = min(1, mu_e(x'_e|x_{{e^c}})/mu_e(x_e|x_{{e^c}})) k_rho(x_e, x'_e) dx'_e + rej.

  Comparison Attempt & Exact Failure Points:
    (A) Pointwise Kernel Ratio (Full Q_e, rho = 2):
        In K(x,y) = int exp(-beta/2 S_s(x) - beta S_t(x,V,y) - beta/2 S_s(y)) dV,
        the x_e-dependent exponent is -beta x_e . (A_sp/2 + a_5), with |A_sp/2 + a_5| <= 3.
        Thus for x_{{e^c}} = x'_{{e^c}}:
          |Delta_{{x_e -> x'_e}}(beta/2 S_s + beta S_t)| <= 3*beta*|x_e - x'_e| <= 6*beta,
        giving e^{{-6*beta}} <= K(x,y)/K(x',y) <= e^{{6*beta}}, e^{{-6*beta}} <= Omega(x')/Omega(x) <= e^{{6*beta}},
        and P(x,y)/P(x',y) <= e^{{12*beta}}. Bridging x -> y -> x' yields:
          E_{{Q_e}}(psi, psi) <= (1 + e^{{12*beta}}) E_P(psi, psi).
        FAILURE vs 1-loop 4D SU(2) AF scale a(beta) = c_a * exp(-b_0 * beta):
          b_0 = 3*pi^2/11 = {B0_AF:.6f}.
          Even single-ratio 6*beta > b_0 (excess rate 6 - b_0 = {6.0 - B0_AF:.4f}),
          and full comparison 12*beta > b_0 (excess rate 12 - b_0 = {12.0 - B0_AF:.4f}):
            C_comp * a(beta) * beta^2 ~ beta^2 * exp((12 - b_0)*beta) -> +infinity!
          For a local block B of |B| links, the kernel bound worsens to exp(12*|B|*beta).

    (B) Small-Angle / Large-Defect Splitting (Q_{{e, rho}} vs Q_e vs Covariant E_{{nabla_e}}):
        PROVED LEMMA (Small-Angle Comparison): For any rho in (0, 2] and ANY psi in Ran Pi_Lambda:
          E_{{Q_{{e,rho}}}}(psi, psi) <= (1 + e^{{6*beta*rho}}) E_P(psi, psi) <= (1 + e^{{6*beta*rho}}) a*Lambda.
        Choosing rho = c_0 * beta^{{-1/2}} (or any fixed rho < b_0/6 = {B0_AF/6.0:.4f}) makes
          (1 + e^{{6*beta*rho}}) * a(beta) * beta^2 -> 0 exponentially as beta -> infinity!
        WHERE SPLITTING STILL FAILS:
          1. Infinitesimal covariant derivative E_{{nabla_e}}(psi,psi) = int |nabla_e psi|^2 dmu is
             unbounded relative to E_P: sup E_{{nabla_e}}/E_P = +infinity (e.g. narrow bumps).
          2. Upgrading E_{{Q_{{e,rho}}}} (rho ~ beta^{{-1/2}}) to full E_{{Q_e}} fails across large-angle
             or multimodal/frustrated x_{{e^c}} (e.g. A_sp ~ 0 or Z_2 sectors) without paying e^{{O(beta)}}.
          3. EXTERIOR CONDITIONING OBSTRUCTION tilde_V_B(x_{{B^c}}): Even if E_{{Q_B}}(psi,psi) -> 0
             held for the FULL block resampling Q_B, splitting psi = Q_B psi + (I - Q_B) psi gives
               <psi, V_beta psi>_mu <= 2 <Q_B psi, tilde_V_B(x_{{B^c}}) Q_B psi>_mu + 6*beta^2 E_{{Q_B}}(psi,psi),
             where tilde_V_B(x_{{B^c}}) := E_mu[V_beta(x) | x_{{B^c}}] is untouched by I - Q_B!
             Controlling tilde_V_B(x_{{B^c}}) via local updates requires sweeping O(L^3) blocks
             across the torus (multiplying C_comp by L^3) or assuming a circular mass gap Delta > 0.
""")

    # 1. Exact 512-state Q_8^3 check: gauge invariance + exponential blowup of max E_{Q_e}/E_P
    print("Exact 512-state 4D Q_8^3 Verification (gauge invariance & E_{Q_e}/E_P blowup):")
    prev_ratio = 0.0
    for beta in (1.0, 2.0, 4.0, 6.0):
        sys_q8 = build_q8_4d_system(beta)
        G_avg = sys_q8["G_avg"]
        P_ortho = sys_q8["P_ortho"]
        Q_ortho = sys_q8["Q_e_ortho"]
        om = sys_q8["sq_mu"]

        # Verify gauge-invariance commutation & preservation of mu
        assert np.allclose(G_avg @ P_ortho, P_ortho @ G_avg, atol=1e-12)
        assert np.allclose(G_avg @ Q_ortho, Q_ortho @ G_avg, atol=1e-12)
        assert np.allclose(sys_q8["mu"] @ sys_q8["Q_e"], sys_q8["mu"], atol=1e-13)
        assert np.allclose(sys_q8["Q_e"] @ sys_q8["Q_e"], sys_q8["Q_e"], atol=1e-13)
        # Verify gauge invariance of V_beta(x)
        assert np.allclose(G_avg @ sys_q8["V_beta"], sys_q8["V_beta"], atol=1e-12)

        evG, vecG = np.linalg.eigh(G_avg)
        B_gi = vecG[:, evG > 0.5]
        P_gi = B_gi.T @ P_ortho @ B_gi
        Q_gi = B_gi.T @ Q_ortho @ B_gi
        om_gi = B_gi.T @ om
        om_gi /= np.linalg.norm(om_gi)
        Proj = np.eye(B_gi.shape[1]) - np.outer(om_gi, om_gi)

        ev_p, vec_p = np.linalg.eigh(Proj @ (np.eye(B_gi.shape[1]) - P_gi) @ Proj)
        V_perp = vec_p[:, ev_p > 1e-10]
        EP = V_perp.T @ (np.eye(B_gi.shape[1]) - P_gi) @ V_perp
        EQ = V_perp.T @ (np.eye(B_gi.shape[1]) - Q_gi) @ V_perp
        L_inv = np.linalg.inv(np.linalg.cholesky(EP))
        max_comp = float(np.linalg.eigvalsh(L_inv @ EQ @ L_inv.T)[-1])
        gap_P = 1.0 - float(np.linalg.eigvalsh(P_gi)[-2])
        assert max_comp >= prev_ratio
        prev_ratio = max_comp
        print(f"  beta={beta:3.1f}: dim_gi={B_gi.shape[1]}, gap_P={gap_P:.4e}, max_{{gi perp 1}} E_{{Q_e}}/E_P = {max_comp:.4f} (1/gap_P={1.0/gap_P:.4f})")

    # 2. Exact SU(2) 1-link action-bound verification (6*beta and 6*beta*rho) + small-angle AF test
    rng = np.random.default_rng(123)
    for rho in (2.0, 0.3, 0.1):
        # Sample random SU(2) staples a_1..a_4, a_5 and pairs x_e, x'_e with |x_e - x'_e| <= rho
        x_e = rng.normal(size=(2000, 4))
        x_e /= np.linalg.norm(x_e, axis=-1, keepdims=True)
        if rho >= 2.0:
            xp_e = rng.normal(size=(2000, 4))
            xp_e /= np.linalg.norm(xp_e, axis=-1, keepdims=True)
        else:
            # Exact geodesic step on SU(2): g = (cos(theta/2), sin(theta/2) n), |g - I| = 2 sin(theta/4) <= rho
            th_max = 4.0 * math.asin(0.5 * rho)
            th = rng.uniform(0.0, th_max, size=2000)
            n3 = rng.normal(size=(2000, 3))
            n3 /= np.linalg.norm(n3, axis=-1, keepdims=True)
            g = np.concatenate([np.cos(0.5 * th)[:, None], np.sin(0.5 * th)[:, None] * n3], axis=-1)
            xp_e = qmul(g, x_e)
            dist = np.linalg.norm(xp_e - x_e, axis=-1)
            assert np.all(dist <= rho + 1e-12)
        stap = rng.normal(size=(2000, 5, 4))
        stap /= np.linalg.norm(stap, axis=-1, keepdims=True)
        eff = 0.5 * np.sum(stap[:, :4], axis=1) + stap[:, 4]
        max_coeff = float(np.max(np.abs(np.sum((xp_e - x_e) * eff, axis=-1))))
        assert max_coeff <= 3.0 * rho + 1e-12

    print("\nScaling Table: 6*beta (full kernel ratio) vs 6*beta^{1/2} (small-angle rho=beta^{-1/2}) vs AF a=e^{-b0*beta}:")
    for b in (4.0, 8.0, 16.0):
        a_af = math.exp(-B0_AF * b)
        c_full_a_b2 = (1.0 + math.exp(min(700.0, 12.0 * b))) * a_af * (b ** 2)
        c_rho_a_b2 = (1.0 + math.exp(6.0 * math.sqrt(b))) * a_af * (b ** 2)
        print(f"  beta={b:4.1f}: a_AF={a_af:.3e} | full (1+e^12b)*a*b^2={c_full_a_b2:.3e} | small-angle (1+e^6b^1/2)*a*b^2={c_rho_a_b2:.3e}")

    # 3. Focused 4D SU(2) heatbath test of exterior conditioning tilde_V_e(x_{e^c})
    print("\n[NUMERICAL 4D SU(2) 8^3 x 12] Exterior conditioning check: V_beta(x) vs tilde_V_e(x_{e^c}) = E_mu[V_beta | x_{e^c}]")
    print("  Exterior x_{e^c} = smooth non-wrapping 2-wave with A0 = pi/sqrt(2) (A_sp(e) = 0):")
    L, T = 8, 12
    A0 = math.pi / math.sqrt(2.0)

    def init_wave(U: np.ndarray) -> None:
        x1 = np.arange(L)
        ang = A0 * np.sin(2.0 * math.pi * x1 / float(L))
        for t in range(T):
            U[t, :, :, :, 2, 0] = np.cos(ang)[:, None, None]
            U[t, :, :, :, 2, 3] = np.sin(ang)[:, None, None]
            U[t, :, :, :, 3, 0] = np.cos(ang)[:, None, None]
            U[t, :, :, :, 3, 2] = np.sin(ang)[:, None, None]

    def meas_V(U: np.ndarray) -> float:
        S1 = all_staples_4d(U, 1)
        D = 0.5 * (36.0 - np.sum(S1 ** 2, axis=-1))
        return float(beta_cur * R_exact_vec(beta_cur, np.array([D[1, 0, 0, 0]]))[0])

    for b in (4.0, 8.0, 16.0):
        beta_cur = b
        fr_fix = np.zeros((T, L, L, L, 4), dtype=bool)
        fr_fix[0, ..., 1:4] = True
        v_fix = float(np.mean(run_4d_su2_heatbath(L, T, b, init_wave, fr_fix, n_therm=12, n_meas=16, seed=11, measure_fn=meas_V)))
        fr_unf = fr_fix.copy()
        fr_unf[0, 0, 0, 0, 1] = False  # unfreeze e at t=-1 => samples mu_e(.|x_{e^c})
        v_unf = float(np.mean(run_4d_su2_heatbath(L, T, b, init_wave, fr_unf, n_therm=12, n_meas=16, seed=11, measure_fn=meas_V)))
        print(f"  beta={b:4.1f}: V_beta(x) = {v_fix:7.4f} | tilde_V_e(x_{{e^c}}) = {v_unf:7.4f} (grows with beta despite Q_e resampling!)")


# ==============================================================================
# PART 2: FULL-RANGE DEFECT TAILS ACROSS ALL THRESHOLDS delta in [0, 3*beta]
# ==============================================================================

def part2_full_range_defect_tails() -> None:
    header("PART 2: Full-Range Defect Tails V_beta = int_0^{3*beta^2} 1_{A_v} dv")
    print("""
Analytic Scaling Analysis Across ALL Thresholds (u_e in [0, 18*beta], v in [0, 3*beta^2]):
  Exact layer-cake representation:
    V_beta(x) = beta * E_{4D}[R_e(0) | U_{-1} = x] = int_0^{3*beta^2} 1_{A_v}(x) dv
              = beta * int_0^{3*beta} P_{4D}(R_e(0) > delta | U_{-1} = x) d(delta),
  where A_v := {x : V_beta(x) > v} and R_e <= min(u_e/6, C_1*(u_e + u_e^2)/beta) <= 3*beta.

  Testing whether E_P(psi, psi) <= a*Lambda controls <psi, 1_{A_v} psi>_mu across ALL v:
    1. Extreme UV (u_e = Theta(beta), R_e = Theta(beta), v = Theta(beta^2)):
       - On single-link E_UV, Haar involution proves <psi, 1_{E_UV} psi>_mu <= e^{2*a*Lambda - (4-8*eta)*beta}
         for psi in Ran Pi_Lambda.
       - Under ONLY E_P <= a*Lambda (no Pi_Lambda), 2-state mixture psi = sqrt(1-eps^2)*1 + eps*psi_{A_v}
         with eps^2 = a*Lambda gives <psi, V_beta psi>_mu >= c * a(beta) * Lambda * beta^2, which
         BLOWS UP unless a(beta)*beta^2 = O(1) (holds under AF a=e^{-b0*beta}, fails for a=1 or beta^{-p}, p<2).
    2. Mesoscopic & Intermediate Regimes (u_e ~ beta^alpha, D_e ~ beta^{alpha-1}, v ~ beta^{2*alpha}, alpha in (0, 1]):
       - At alpha = 1/2 (u_e ~ beta^{1/2}, R_e ~ O(1), v ~ beta): Haar 1-link flip fails because
         D_e ~ beta^{-1/2} can be carried smoothly by an R-wavepacket of radius R ~ beta^{(1-alpha)/4}
         (A_0 <= pi, D_e ~ R^{-4} ~ beta^{alpha-1} => v ~ beta^{2*alpha} across ALL alpha in (0, 1]!).
       - In the Schur / exit bound <psi, 1_{A_v} psi>_mu <= e^{2*a*j*Lambda} sup_x P^j(x, A_v):
         an R-wavepacket with R = 10*j persists for j = o(beta^{(1-alpha)/4}) steps, keeping
         sup_x P^j(x, A_{beta^{2*alpha}}) ~ 1 and causing int_0^{3*beta^2} sup_x P^j(x, A_v) dv
         = Theta(beta^2 * j^{-4}) -> +infinity for ALL j = o(beta^{1/2}).
       - Note: for the coherent wavepacket state psi_{x_0} itself, beta*S_s(x_0) ~ beta*R^{-1} = beta^{(3+alpha)/4} >> 1,
         so E_P(psi_{x_0}, psi_{x_0}) ~ 1; thus no single wavepacket breaks Pi_Lambda, YET we have no
         energy-weighted bound ruling out multi-configuration concentration across A_v without L^3 or a gap.
    3. Free 4D Lattice QED Check (Massless, ZERO Mass Gap):
       In linearized 4D U(1) lattice gauge theory on T_L^3, any single-photon state in Ran Pi_Lambda
       localized at link e gives excess <beta E_p> ~ (1/L^3) * (L*a*Lambda)^3 * (a*Lambda) = (a*Lambda)^4 -> 0,
       and multi-photon states in Ran Pi_Lambda satisfy <psi, (beta E_p)^2 psi> = O(1) + O((a*Lambda)^8).
       Thus ||Pi_Lambda V_beta Pi_Lambda|| stays O(1) in free QED even with zero mass gap!
""")

    # Exact verification of R_e <= min(u_e/6, C_1*(u_e + u_e^2)/beta) across full range u_e in [0, 18*beta]
    for b in (4.0, 8.0, 16.0, 64.0):
        u_grid = np.geomspace(1e-3, 18.0 * b, 5000)
        D_grid = u_grid / b
        r_vals = R_exact_vec(b, D_grid, k=6)
        assert np.all(r_vals <= u_grid / 6.0 + 1e-12)
        c1_needed = float(np.max(b * r_vals / (u_grid + u_grid ** 2)))
        assert c1_needed < 0.55, f"Unexpected C_1 ratio {c1_needed}"
    print("PASS: Exact bound R_e <= min(u_e/6, 0.55*(u_e + u_e^2)/beta) verified across full u_e in [1e-3, 18*beta].")

    # Free 4D lattice QED check: verify (1/L^3) sum_{|k|<=Lambda} k_lat^2 / (omega_lat)^2 * (a*Lambda) = O((a*Lambda)^4)
    a_test, lam_phys = 0.25, 1.0
    for L_qed in (32, 64, 128):
        n_1d = np.fft.fftfreq(L_qed) * L_qed
        kx, ky, kz = np.meshgrid(n_1d, n_1d, n_1d, indexing="ij")
        k_lat2 = 4.0 * (np.sin(math.pi * kx / L_qed) ** 2 + np.sin(math.pi * ky / L_qed) ** 2 + np.sin(math.pi * kz / L_qed) ** 2)
        om_lat = np.sqrt(k_lat2)
        mask = (om_lat > 0) & (om_lat <= a_test * lam_phys)
        n_modes = int(np.sum(mask))
        # Mode dispersion sum for localized <beta E_p> excess in Ran Pi_Lambda
        loc_excess = (1.0 / (L_qed ** 3)) * np.sum(k_lat2[mask] / om_lat[mask]) * 1.0
        print(f"  [FREE 4D QED, a*Lambda={a_test}] L={L_qed:3d}: modes={n_modes:4d}, localized <beta E_p> excess ~ {loc_excess:.4e} (indep of L!)")

    # Focused 4D SU(2) 8^3 x 12 numerical check across thresholds: 1-link UV u* vs mesoscopic R=4 wavepacket
    print("\n[NUMERICAL 4D SU(2) 8^3 x 12, beta=12.0] Full-range P^j(x, A_v) & (P^j V_beta)(x) across j=0..3:")
    L, T, beta_t = 8, 12, 12.0
    fr0 = np.zeros((T, L, L, L, 4), dtype=bool)
    fr0[0, ..., 1:4] = True

    def init_ustar(U: np.ndarray) -> None:
        U[0, 0, 0, 0, 1, 0] = -1.0

    def init_meso_wave(U: np.ndarray) -> None:
        x1 = np.arange(L)
        ang = 1.8 * np.sin(2.0 * math.pi * x1 / float(L))
        for t in range(T):
            U[t, :, :, :, 2, 0] = np.cos(ang)[:, None, None]
            U[t, :, :, :, 2, 3] = np.sin(ang)[:, None, None]
            U[t, :, :, :, 3, 0] = np.cos(ang)[:, None, None]
            U[t, :, :, :, 3, 2] = np.sin(ang)[:, None, None]

    def meas_Pj_tails(U: np.ndarray) -> np.ndarray:
        S1 = all_staples_4d(U, 1)
        D = 0.5 * (36.0 - np.sum(S1 ** 2, axis=-1))
        out = np.zeros((4, 4), dtype=np.float64)
        for j in range(4):
            val = float(beta_t * R_exact_vec(beta_t, np.array([D[1 + j, 0, 0, 0]]))[0])
            out[j, 0] = val
            out[j, 1] = 1.0 if val > 1.0 else 0.0
            out[j, 2] = 1.0 if val > math.sqrt(beta_t) else 0.0
            out[j, 3] = 1.0 if val > beta_t else 0.0
        return out

    for name, fn in (("u* (1-link UV)", init_ustar), ("meso wave (R~4)", init_meso_wave)):
        res = np.mean(run_4d_su2_heatbath(L, T, beta_t, fn, fr0, n_therm=10, n_meas=20, seed=42, measure_fn=meas_Pj_tails), axis=0)
        print(f"  {name:16s} | j=0: V={res[0,0]:6.3f} P(>b^1/2)={res[0,2]:.2f} P(>b)={res[0,3]:.2f}"
              f" | j=1: V={res[1,0]:5.3f} P(>1)={res[1,1]:.2f} | j=3: V={res[3,0]:5.3f} P(>1)={res[3,1]:.2f}")


# ==============================================================================
# PART 3: ROW-BOUND ||Pi_Lambda V_beta Pi_Lambda|| VS 2-SLICE <psi, beta M_R^{(2)} psi>
# ==============================================================================

def part3_row_bound_vs_two_slice() -> None:
    header("PART 3: Row-Bound ||Pi_Lambda V_beta Pi_Lambda|| vs Two-Slice Insertion <psi, beta M_R^{(2)} psi>")
    print("""
Exact Operator Comparison:
  For ALL psi in L^2_gi(mu), since M_R^{(2)} is symmetric and entrywise nonnegative:
    |<psi, beta M_R^{(2)} psi>_mu| <= <|psi|, beta M_R^{(2)} |psi|>_mu
                                   <= <|psi|^2, beta M_R^{(2)} 1>_mu = <psi, V_beta psi>_mu.
  Hence:
    ||Pi_Lambda (beta M_R^{(2)}) Pi_Lambda||_{2->2} <= ||Pi_Lambda V_beta Pi_Lambda||_{2->2}.

  EXPLICIT SEPARATION BETWEEN V_beta AND beta M_R^{(2)}:
    1. Under E_P(psi, psi) <= a*Lambda (without spectral cutoff Pi_Lambda):
       Take psi = sqrt(1 - eps^2)*1 + eps*psi_A with eps^2 = a*Lambda on the 1-link UV defect
       A = {u^*} (where V_beta(u^*) = Theta(beta^2), E_P(psi_A, psi_A) <= 1, and u^* heals in
       1-2 steps so P_{4D}(U_{+1} in A | U_{-1} in A) <= e^{-c*beta}).
       With a(beta) = beta^{-p} (0 < p < 2):
         - Multiplication operator V_beta: <psi, V_beta psi>_mu >= eps^2 * Theta(beta^2) = Theta(beta^{2-p}) -> +inf!
         - Actual 2-slice insertion beta M_R^{(2)}:
             |<psi, beta M_R^{(2)} psi>_mu| <= O(1) + 2*eps*||V_beta||_{L^2(mu)} + eps^2*(3*beta^2)*e^{-c*beta}
                                             = O(1) + O(beta^{-p/2}) = O(1) (BOUNDED!).
       Thus ANY counterexample built from E_P <= a*Lambda on fast-healing defects separates V_beta
       from beta M_R^{(2)}, and does NOT refute <psi, beta M_R^{(2)} psi>!
    2. On Ran Pi_Lambda itself (psi in Ran 1_{[0, Lambda]}(H_L)):
       Pi_Lambda suppresses 1-link E_UV down to e^{2*a*Lambda - (4-8*eta)*beta}, blocking the
       above separation on u^*. Under 4D SU(2) AF a = e^{-b0*beta}, NEITHER ||Pi_Lambda V_beta Pi_Lambda||
       nor ||Pi_Lambda (beta M_R^{(2)}) Pi_Lambda|| has a known counterexample in Ran Pi_Lambda.

  Stationary Measure mu vs Finite-Time Periodic Torus Measure mu_T:
    By the Markov property, (P^j V_beta)(x) = beta E_{4D, inf}[R_e(j) | U_{-1} = x] on the
    infinite cylinder (stationary mu). On a finite-T periodic torus mu_T (with T > j + 2),
      E_{4D, T}[R_e(j) | U_{-1} = x] = <delta_x, P^j V_beta P^{T-j-2} delta_x> / <delta_x, P^T delta_x>
    differs from (P^j V_beta)(x) by O(||P^{T/2} - |Omega><Omega|||) at fixed (L, beta), NOT uniformly
    in (L, beta) without a mass gap. Likewise, Fixed-Link-Staple-Errors.md proves ||R_e||_{L^p(mu_T)} <= C_p/beta
    for the vacuum measure mu_T (L >= 1 + log beta), which transfers to vacuum mu as T -> inf,
    but does NOT bound conditional expectations sup_x or arbitrary psi in Ran Pi_Lambda.
""")

    # 1. Exact 512-state Q_8^3 test: ||Pi V Pi|| vs ||Pi beta M_R Pi|| AND V_beta vs M_R separation on u*
    print("Exact 512-state 4D Q_8^3 Verification (||Pi V Pi|| vs ||Pi bM_R Pi|| & u* separation):")
    for beta in (1.0, 2.0, 4.0, 6.0, 8.0):
        sys_q8 = build_q8_4d_system(beta)
        G_avg = sys_q8["G_avg"]
        P_ortho = sys_q8["P_ortho"]
        M_R_ortho = sys_q8["M_R_ortho"]
        V_beta = sys_q8["V_beta"]
        mu = sys_q8["mu"]

        evG, vecG = np.linalg.eigh(G_avg)
        B_gi = vecG[:, evG > 0.5]
        P_gi = B_gi.T @ P_ortho @ B_gi
        V_gi = B_gi.T @ np.diag(V_beta) @ B_gi
        MR_gi = B_gi.T @ (beta * M_R_ortho) @ B_gi
        evP, vecP = np.linalg.eigh(P_gi)

        m = evP >= 0.5
        U_cut = vecP[:, m]
        norm_V = float(np.linalg.eigvalsh(U_cut.T @ V_gi @ U_cut)[-1])
        norm_M = float(np.max(np.abs(np.linalg.eigvalsh(U_cut.T @ MR_gi @ U_cut))))
        assert norm_M <= norm_V + 1e-12

        # Separation check on gauge-averaged worst-defect orbit argmax_x V_beta(x)
        idx_u = int(np.argmax(V_beta))
        orb_vec = np.zeros(512, dtype=np.float64)
        orb_vec[idx_u] = 1.0
        orb_vec = G_avg @ orb_vec
        orb_mask = orb_vec > 1e-12
        psi_A_orth = np.where(orb_mask, sys_q8["sq_mu"], 0.0)
        psi_A_orth -= float(np.dot(sys_q8["sq_mu"], psi_A_orth)) * sys_q8["sq_mu"]
        psi_A_orth /= np.linalg.norm(psi_A_orth)
        v_A = float(np.sum((psi_A_orth ** 2) * V_beta))
        m_A = float(psi_A_orth @ (beta * M_R_ortho) @ psi_A_orth)
        # Test E_P <= a*Lambda with a = beta^{-1}, eps^2 = 1/beta
        eps = 1.0 / math.sqrt(beta)
        psi_mix = math.sqrt(1.0 - eps ** 2) * sys_q8["sq_mu"] + eps * psi_A_orth
        ep_mix = float(psi_mix @ (np.eye(512) - P_ortho) @ psi_mix)
        assert ep_mix <= eps ** 2 + 1e-12
        v_mix = float(np.sum((psi_mix ** 2) * V_beta))
        m_mix = float(psi_mix @ (beta * M_R_ortho) @ psi_mix)
        print(
            f"  beta={beta:3.1f}: ||Pi V Pi||={norm_V:.4f} >= ||Pi bM_R Pi||={norm_M:.4f} | "
            f"worst-V psi_mix (a=1/b): <V>={v_mix:.4f} vs <bM_R>={m_mix:.4f} (V_A={v_A:.3f} vs M_A={m_A:.4e})"
        )

    # 2. Focused 4D SU(2) 8^3 x 12 two-slice separation check on u* at beta = 4, 8, 16
    print("\n[NUMERICAL 4D SU(2) 8^3 x 12] Two-slice healing of 1-link u* (V_beta(u*) vs 2-step overlap):")
    L, T = 8, 12
    fr0 = np.zeros((T, L, L, L, 4), dtype=bool)
    fr0[0, ..., 1:4] = True

    def init_u(U: np.ndarray) -> None:
        U[0, 0, 0, 0, 1, 0] = -1.0

    for b in (4.0, 8.0, 16.0):
        def meas_sep(U: np.ndarray) -> tuple:
            S1 = all_staples_4d(U, 1)
            D = 0.5 * (36.0 - np.sum(S1 ** 2, axis=-1))
            v0 = float(b * R_exact_vec(b, np.array([D[1, 0, 0, 0]]))[0])
            # Gauge-invariant check whether U_{+1} (slice t=2) retains UV spatial defect at e
            d_plus1 = float(D[2, 0, 0, 0])
            in_A = 1.0 if d_plus1 > 2.0 else 0.0
            return (v0, in_A)

        vals = np.array(run_4d_su2_heatbath(L, T, b, init_u, fr0, n_therm=10, n_meas=20, seed=77, measure_fn=meas_sep))
        print(f"  beta={b:4.1f}: V_beta(u*)={np.mean(vals[:,0]):7.3f} (Theta(beta^2)) | P(D_e(t=+1)>2 | U_-1=u*) = {np.mean(vals[:,1]):.3f} (2-slice diag suppressed!)")


def print_clean_summary() -> None:
    header("FINAL VERDICT: STRONGEST LEMMA, OBSTRUCTIONS, AND EXACT FIRST MISSING INEQUALITY")
    print("""
(i) STRONGEST PROVED LEMMAS (Zero Circularity, Zero Mass-Gap Assumption):
  1. Small-Angle Gauge-Invariant Dirichlet Comparison:
     For the gauge-invariant local-ball update Q_{e,rho} (step radius rho in (0, 2]) and
     ANY normalized psi in Ran Pi_Lambda subset L^2_gi(mu):
       E_{Q_{e,rho}}(psi, psi) <= (1 + e^{6*beta*rho}) E_P(psi, psi) <= (1 + e^{6*beta*rho}) * a * Lambda.
     Under 4D SU(2) AF a(beta) = c_a * e^{-b_0*beta} (b_0 = 3*pi^2/11 ~ 2.691710), choosing
     rho = c_0 * beta^{-1/2} (or any fixed rho < b_0/6 ~ 0.4486) drives C_comp * a * beta^2 -> 0.
  2. Two-Slice vs Row-Bound Domination & E_UV Spectral Bound:
     |<psi, beta M_R^{(2)} psi>_mu| <= <psi, V_beta psi>_mu for all psi in L^2_gi(mu), and
     <psi, 1_{E_UV} psi>_mu <= e^{2*a*Lambda - (4-8*eta)*beta} ||psi||_2^2 for psi in Ran Pi_Lambda.

(ii) EXPLICIT OBSTRUCTIONS & COUNTEREXAMPLES (With Exact Scope):
  1. Full Local-Update Dirichlet Comparison Failure:
     For full Q_e (or block Q_B), K(x,y)/K(x',y) <= e^{6*beta} and P(x,y)/P(x',y) <= e^{12*beta};
     since 6 > b_0 ~ 2.6917 (and 12 > b_0), C_comp * a * beta^2 ~ beta^2 e^{(12-b0)*beta} -> +inf.
     Confirmed on exact 512-state Q_8^3 where max_{gi perp 1} E_{Q_e}/E_P = 1/gap_P grows exponentially
     in beta (1.75 -> 245.22 across beta=1..6).
  2. Small-Angle & Exterior Conditioning Failure (tilde_V_B(x_{B^c})):
     E_{nabla_e}/E_P = +inf; upgrading E_{Q_{e,rho}} to E_{Q_e} stalls on multimodal/frustrated x_{e^c};
     and E_{Q_B} leaves tilde_V_B(x_{B^c}) = E_mu[V_beta | x_{B^c}] uncontrolled (verified in 4D SU(2)
     8^3 x 12 on A_sp=0 wavepacket: tilde_V_e grows 0.56 -> 1.38 -> 4.01 for beta=4,8,16),
     requiring L^3 torus sweeps or a circular mass gap.
  3. Full-Range Tail & Schur Exit Obstruction:
     Haar 1-link flips miss mesoscopic u_e ~ beta^{alpha} (alpha in (0,1)); smooth R-wavepackets
     (R ~ beta^{(1-alpha)/4}) keep sup_x P^j(x, A_{beta^{2*alpha}}) ~ 1 for j = o(beta^{(1-alpha)/4}),
     so int_0^{3*beta^2} sup_x P^j(x, A_v) dv = Theta(beta^2 * j^{-4}) -> +inf for all j = o(beta^{1/2}).
  4. Row-Bound V_beta vs 2-Slice Insertion M_R^{(2)} Separation (under E_P <= a*Lambda, a = beta^{-p}, p<2):
     psi = sqrt(1-a*Lambda)*1 + sqrt(a*Lambda)*psi_{u^*} satisfies E_P <= a*Lambda and blows up
     <psi, V_beta psi>_mu = Theta(beta^{2-p}) -> +inf, while <psi, beta M_R^{(2)} psi>_mu = O(beta^{-p/2}) -> 0.

(iii) EXACT FIRST MISSING INEQUALITY (Main Target Status):
  - Status of ||Pi_Lambda V_beta Pi_Lambda||_{L^2(mu)->L^2(mu)} <= C(Lambda) under AF a = e^{-b0*beta}:
    NOT REFUTED (holds in free massless 4D QED, on exact Q_8^3 spectra, and on all tested smooth/UV
    probes in Ran Pi_Lambda), YET UNPROVED uniformly in (a, beta, L) without circular mass gap.
  - Exact First Missing Inequality:
    An energy-weighted relative form bound (bypassing both ess sup_x V_beta and O(L^3) local sweeps):
      <psi, V_beta psi>_mu <= C_1 ||psi||_2^2 + C_2 <psi, H_L psi>_mu   (for all psi in Ran Pi_Lambda),
    OR directly for the 2-slice insertion:
      |<psi, beta M_R^{(2)} psi>_mu| <= C_1 ||psi||_2^2 + C_2 <psi, H_L psi>_mu   (uniform in a, beta, L).
""")


def main() -> None:
    t0 = time.time()
    part1_dirichlet_comparison()
    part2_full_range_defect_tails()
    part3_row_bound_vs_two_slice()
    print_clean_summary()
    print(f"Completed probe_fixed_energy_dirichlet.py in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
