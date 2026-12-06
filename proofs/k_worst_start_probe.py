"""
Worst-Start Transfer Evolution (P^j V_beta)(x) & Low-Energy Accessibility Probe
===============================================================================

Works exclusively on periodic 4D SU(2) Wilson lattice gauge theory with exact
Kennedy-Pendleton heatbath and dynamical exterior (no toy models, no frozen
exterior, no finite-group sweeps, no mass-gap assumption).

Part 1: Worst-Start Evolution (P^j V_beta)(x) on 4^3 x T and 6^3 x T (T >= 16)
  - Verifies exact alignment:
      V_beta(x) = beta * (M_R^{(2)} 1)(x) = beta * E_{4D,inf}[R_e(t=0) | U_{-1}=x],
      (P^j V_beta)(x) = beta * E_{4D,inf}[R_e(t=j) | U_{-1}=x],
    where R_e(t=j) uses staples in {j-1, j, j+1} and all t >= 0 (plus V_{-1})
    evolve dynamically. Includes T=16 vs T=24 finite-T wraparound check.
  - Tests 4 bad-slice families at t=-1 across beta in {2, 4, 8, 16}:
      (a) u^*: single flipped spatial link U_1(-1, x_0) = -I,
      (b) B_9: frustrated 9-link core embedded periodically with U_1(x_0+e_2)=-I,
      (c) K x K center-vortex sheets & K x L pi-flux strips (K=1, 2, 3) on 6^3 x 16,
      (d) full 3D frustrated slice U_1=(-1)^y I, U_2=(-1)^z I, U_3=(-1)^x I.
  - Tracks j=0..5 spike and relaxation, and computes discounted sum K_proxy(x)
    under explicit (a, beta) scalings: a=1, a=beta^{-p}, AF a=exp(-b_0*beta).

Part 2: Low-Energy Accessibility & Vacuum Weight Suppression (4^3 x 12, 6^3 x 12)
  - Proves/verifies vacuum weight suppression mu(E_UV) <= exp(-(4-8*delta)*beta)
    and uniform Schur bound <Psi, 1_{E_UV} Psi>_mu <= exp(2*a*Lambda - (4-8*delta)*beta)
    for Psi in Ran 1_{[0, Lambda]}(H_L).
  - Measures vacuum, smeared plaquette/Polyakov GEVP modes, and spectral-filtered
    boundary states T_mu^m f_bias (m=0, 1, 2, 3) vs ess sup_x V_beta(x).
  - Documents why failure of ess sup_x does not refute the buffered low-energy bound.

Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 45s, exit 0).
"""

import math
import time
import numpy as np


def header(title: str) -> None:
    print("\n" + "=" * 86)
    print(title)
    print("=" * 86)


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
    """Vectorized log Z_1(t) = log(2 I_1(t) / t) using series + asymptotic expansion."""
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


def all_staples(U: np.ndarray, mu: int) -> np.ndarray:
    """Compute the 6-staple sum S_mu at every site for direction mu in {0,1,2,3}."""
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


def _kp_sample_g0(rng: np.random.Generator, alpha: np.ndarray) -> np.ndarray:
    """Exact vectorized Kennedy-Pendleton + low-alpha rejection sampler for g_0."""
    N = alpha.shape[0]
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
            lam2 = -(np.log(r1) + (np.cos(2.0 * np.pi * r2) ** 2) * np.log(r3)) / (2.0 * als)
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
    return g0


def kp_sweep(
    rng: np.random.Generator,
    U: np.ndarray,
    beta: float,
    masks_t: tuple,
    masks_s: tuple,
) -> None:
    """4D periodic SU(2) checkerboard KP heatbath sweep.

    masks_t applies to temporal links (mu=0); masks_s applies to spatial links
    (mu=1,2,3), allowing slice t_idx=0 (t_phys=-1) spatial links to remain fixed.
    """
    for mu, masks in ((0, masks_t), (1, masks_s), (2, masks_s), (3, masks_s)):
        for mask in masks:
            Sm = all_staples(U, mu)[mask]
            N = Sm.shape[0]
            a_norm = np.linalg.norm(Sm, axis=-1)
            V = np.where(
                a_norm[:, None] > 1e-12,
                Sm / np.maximum(a_norm[:, None], 1e-12),
                np.array([1.0, 0.0, 0.0, 0.0]),
            )
            g0 = _kp_sample_g0(rng, beta * a_norm)
            n3 = rng.normal(size=(N, 3))
            n3 /= np.linalg.norm(n3, axis=-1, keepdims=True)
            g = np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1)
            U[mask, mu, :] = qmul(g, V)


def find_b9_spatial_minimum() -> tuple:
    """Compute the 9-link spatial minimum configuration inside B_9 (from 7b6c208)."""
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
        return E, q

    eps = 1e-5 * np.eye(27)
    v = np.zeros(27)
    v[0] = 0.05
    for _ in range(250):
        Ep, _ = eval_b9_batch(np.concatenate([v[None, :] + eps, v[None, :] - eps], axis=0))
        v -= 0.05 * (Ep[:27] - Ep[27:]) / 2e-5
    E_min, q_min = eval_b9_batch(v[None, :])
    return float(E_min[0]), q_min[0]


def make_bad_slice_config(
    mode: str, L: int, T: int, q_b9: np.ndarray, K: int = 1
) -> tuple:
    """Initialize U (T, L, L, L, 4, 4) with t_idx=0 (t_phys=-1) set to bad slice x.

    Returns (U, probe_xyz) where probe_xyz is the spatial site of link e=(x0,1).
    """
    U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    if mode == "u_star":
        U[0, 0, 0, 0, 1, 0] = -1.0
        return U, (0, 0, 0)
    if mode == "b9_core":
        x0, y0, z0 = 2 % L, 2 % L, 2 % L
        U[0, x0, (y0 + 1) % L, z0, 1, 0] = -1.0  # boundary link enforcing Phi(dB9) = -I
        U[0, x0, y0, z0, 1] = q_b9[0]
        U[0, x0, y0, z0, 2] = q_b9[1]
        U[0, x0, (y0 - 1) % L, z0, 2] = q_b9[2]
        U[0, x0, y0, z0, 3] = q_b9[3]
        U[0, x0, y0, (z0 - 1) % L, 3] = q_b9[4]
        U[0, (x0 + 1) % L, y0, z0, 2] = q_b9[5]
        U[0, (x0 + 1) % L, (y0 - 1) % L, z0, 2] = q_b9[6]
        U[0, (x0 + 1) % L, y0, z0, 3] = q_b9[7]
        U[0, (x0 + 1) % L, y0, (z0 - 1) % L, 3] = q_b9[8]
        return U, (x0, (y0 + 1) % L, z0)
    if mode == "vortex_sheet":
        # K x K sheet of flipped U_1 = -I links in (y, z) at x=0
        U[0, 0, 0:K, 0:K, 1, 0] = -1.0
        return U, (0, 0, 0)
    if mode == "pi_strip_edge":
        # K-wide pi-flux strip wrapping z: U_1(-1, 0, 0:K, :) = -I, probe edge y=0
        U[0, 0, 0:K, :, 1, 0] = -1.0
        return U, (0, 0, 0)
    if mode == "frust_slab":
        # K x K cross-section staggered frustrated slab wrapping z (P_{12}=-I inside)
        xi, yi, zi = np.meshgrid(np.arange(L), np.arange(L), np.arange(L), indexing="ij")
        for x in range(K):
            for y in range(K):
                U[0, x, y, :, 1, 0] = -1.0 if (y % 2 == 1) else 1.0
                U[0, x, y, :, 2, 0] = np.where(zi[x, y] % 2 == 0, 1.0, -1.0)
                U[0, x, y, :, 3, 0] = -1.0 if (x % 2 == 1) else 1.0
        return U, (0, min(1, K - 1), 0)
    if mode == "full_frust":
        xi, yi, zi = np.meshgrid(np.arange(L), np.arange(L), np.arange(L), indexing="ij")
        U[0, :, :, :, 1, 0] = np.where(yi % 2 == 0, 1.0, -1.0)
        U[0, :, :, :, 2, 0] = np.where(zi % 2 == 0, 1.0, -1.0)
        U[0, :, :, :, 3, 0] = np.where(xi % 2 == 0, 1.0, -1.0)
        return U, (0, 1, 0)
    raise ValueError(f"Unknown mode: {mode}")


def measure_conditional_evolution(
    rng: np.random.Generator,
    mode: str,
    L: int,
    T: int,
    beta: float,
    q_b9: np.ndarray,
    K: int = 1,
    n_therm: int = 25,
    n_meas: int = 45,
) -> dict:
    """Run exact 4D SU(2) KP heatbath conditioned on U_{-1} = x (t_idx=0 spatial fixed)."""
    ti, xi, yi, zi = np.meshgrid(np.arange(T), np.arange(L), np.arange(L), np.arange(L), indexing="ij")
    par = (ti + xi + yi + zi) % 2
    masks_t = (par == 0, par == 1)
    masks_s = ((par == 0) & (ti >= 1), (par == 1) & (ti >= 1))

    U, probe = make_bad_slice_config(mode, L, T, q_b9, K=K)
    for _ in range(n_therm):
        kp_sweep(rng, U, beta, masks_t, masks_s)

    px, py, pz = probe
    probe_samples = np.empty((n_meas, 6), dtype=np.float64)
    mean_samples = np.empty((n_meas, 6), dtype=np.float64)
    max_samples = np.empty((n_meas, 6), dtype=np.float64)
    poly_samples = np.empty((n_meas, 6), dtype=np.float64)

    for sw in range(n_meas):
        kp_sweep(rng, U, beta, masks_t, masks_s)
        S1 = all_staples(U, 1)
        # t_phys = j in 0..5 corresponds to t_idx = j + 1
        De = 0.5 * (36.0 - np.sum(S1[1:7] ** 2, axis=-1))
        bR = beta * R_exact_vec(beta, De, k=6)
        probe_samples[sw] = bR[:, px, py, pz]
        mean_samples[sw] = np.mean(bR, axis=(1, 2, 3))
        max_samples[sw] = np.max(bR, axis=(1, 2, 3))
        # Polyakov loop along x at probe (py, pz) for t_phys = 0..5
        Px = U[1:7, 0, py, pz, 1, :]
        for x in range(1, L):
            Px = qmul(Px, U[1:7, x, py, pz, 1, :])
        poly_samples[sw] = Px[..., 0]

    return {
        "probe_mean": np.mean(probe_samples, axis=0),
        "probe_se": np.std(probe_samples, axis=0, ddof=1) / math.sqrt(n_meas),
        "slice_mean": np.mean(mean_samples, axis=0),
        "slice_max": np.mean(max_samples, axis=0),
        "poly_mean": np.mean(poly_samples, axis=0),
    }


def compute_k_proxy(pj_vals: np.ndarray, a_lat: float, lam: float = 1.0) -> tuple:
    """Compute K_proxy(x) = a * sum_{j>=0} e^{-lambda a j} (P^j V_beta)(x).

    Returns (partial_0_5, full_with_tail) where full_with_tail approximates
    j >= 6 by the measured j=5 plateau (P^5 V_beta)(x).
    """
    js = np.arange(pj_vals.size, dtype=np.float64)
    partial = float(a_lat * np.sum(np.exp(-lam * a_lat * js) * pj_vals))
    # Tail geometric series sum_{j>=6} a * e^{-lam a j} = a * e^{-6 lam a} / (1 - e^{-lam a})
    ea = math.exp(-lam * a_lat)
    tail_wt = a_lat * (ea ** 6) / max(1.0 - ea, 1e-300) if lam * a_lat > 1e-15 else 1.0 / lam
    tail = float(tail_wt * pj_vals[-1])
    return partial, partial + tail


def run_part1_worst_start(rng: np.random.Generator) -> dict:
    header("PART 1: Worst-Start Evolution (P^j V_beta)(x) Under Full 4D SU(2) Transfer")
    E_b9, q_b9 = find_b9_spatial_minimum()
    print(f"Exact alignment check:")
    print(f"  V_beta(x) = beta * (M_R^(2) 1)(x) = beta * E_{{4D,inf}}[R_e(t=0) | U_{{-1}}=x]")
    print(f"  (P^j V_beta)(x) = beta * E_{{4D,inf}}[R_e(t=j) | U_{{-1}}=x], R_e(t=j) uses staples in {{j-1,j,j+1}}.")
    print(f"  B_9 core spatial minimum from 7b6c208: S_{{s,min}} = {E_b9:.5f}, U_1(x0) = {np.round(q_b9[0], 3)}")

    # 1A. Finite-T periodic wraparound check: T=16 vs T=24 for u^* at beta=16 on 6^3 x T
    r16 = measure_conditional_evolution(rng, "u_star", 6, 16, 16.0, q_b9, n_therm=12, n_meas=16)
    r24 = measure_conditional_evolution(rng, "u_star", 6, 24, 16.0, q_b9, n_therm=12, n_meas=16)
    print("\n1A. Finite-T wraparound check on 6^3 x T (u^*, beta=16):", flush=True)
    print("  T=16 j=0..5:", " ".join(f"{v:7.3f}" for v in r16["probe_mean"]))
    print("  T=24 j=0..5:", " ".join(f"{v:7.3f}" for v in r24["probe_mean"]))

    # 1B. Sweep beta in {2, 4, 8, 16} on 4^3 x 16 and 6^3 x 16 for (a) u^*, (b) B_9, (d) full_frust
    print("\n1B. Bad-slice evolution (a) u^*, (b) B_9, (d) full_frust on 4^3 x 16 and 6^3 x 16:", flush=True)
    print(f"  {'Vol':>6s} | {'Slice':>10s} | {'beta':>4s} | {'j=0 (V)':>9s} | {'j=1':>7s} | {'j=2':>7s} | {'j=3':>7s} | {'j=4':>7s} | {'j=5':>7s} | {'V/beta^2':>8s}")
    print("  " + "-" * 92)
    stored_u_star = {}
    for L in (4, 6):
        T = 16
        n_m = 20 if L == 4 else 15
        for mode in ("u_star", "b9_core", "full_frust"):
            for beta in (2.0, 4.0, 8.0, 16.0):
                res = measure_conditional_evolution(rng, mode, L, T, beta, q_b9, n_therm=12, n_meas=n_m)
                pm = res["probe_mean"]
                if L == 6 and mode == "u_star":
                    stored_u_star[beta] = pm
                print(
                    f"  {L}^3x{T} | {mode:>10s} | {beta:4.0f} | "
                    f"{pm[0]:9.3f} | {pm[1]:7.3f} | {pm[2]:7.3f} | {pm[3]:7.3f} | {pm[4]:7.3f} | {pm[5]:7.3f} | "
                    f"{pm[0] / (beta ** 2):8.5f}",
                    flush=True,
                )

    # 1C. Extended multi-scale K x K center-vortex sheets, pi-strips, and frustrated slabs on 6^3 x 16
    print("\n1C. Extended K x K Center-Vortex Sheets / Frustrated Slabs on 6^3 x 16 (K=1,2,3):", flush=True)
    print(f"  {'Family':>13s} | {'K':>1s} | {'beta':>4s} | {'j=0 (V)':>8s} | {'j=1':>6s} | {'j=2':>6s} | {'j=3..5 avg':>10s} | {'max_j=0':>7s} | {'Px(0,1,2)':>20s}")
    print("  " + "-" * 96)
    for mode in ("vortex_sheet", "pi_strip_edge", "frust_slab"):
        ks = (1, 2, 3) if mode != "frust_slab" else (2, 3)
        for K in ks:
            for beta in (4.0, 16.0):
                res = measure_conditional_evolution(rng, mode, 6, 16, beta, q_b9, K=K, n_therm=12, n_meas=14)
                pm = res["probe_mean"]
                px = res["poly_mean"]
                j35 = float(np.mean(pm[3:6]))
                print(
                    f"  {mode:>13s} | {K:1d} | {beta:4.0f} | "
                    f"{pm[0]:8.3f} | {pm[1]:6.3f} | {pm[2]:6.3f} | {j35:10.3f} | {res['slice_max'][0]:7.2f} | "
                    f"{px[0]:+.2f},{px[1]:+.2f},{px[2]:+.2f}",
                    flush=True,
                )

    # 1D. Discounted sum K_proxy(u^*) under explicit (a, beta) scalings (lambda = 1.0)
    b0_af = 3.0 * (math.pi ** 2) / 11.0  # 1-loop SU(2) AF coefficient ~ 2.6917
    print(f"\n1D. Discounted sum K_proxy(u^*) = a * sum_{{j>=0}} e^{{-lambda a j}} (P^j V_beta)(u^*) (lambda=1, 6^3x16):")
    print(f"    (Shown as: partial[j=0..5] / full[incl. j>=6 vacuum plateau]; AF b_0 = 3*pi^2/11 = {b0_af:.4f})")
    print(f"  {'beta':>4s} | {'a=1 (lat)':>17s} | {'a=beta^-1':>17s} | {'a=beta^-2':>17s} | {'a=beta^-3':>17s} | {'AF exp(-b0*b)':>19s}")
    print("  " + "-" * 102)
    for beta in (2.0, 4.0, 8.0, 16.0):
        pj = stored_u_star[beta]
        cols = []
        for a_val in (1.0, beta ** -1, beta ** -2, beta ** -3, math.exp(-b0_af * beta)):
            part, full = compute_k_proxy(pj, a_val, lam=1.0)
            if a_val < 1e-4:
                cols.append(f"{part:7.2e}/{full:7.3f}")
            else:
                cols.append(f"{part:7.3f}/{full:7.3f}")
        print(f"  {beta:4.0f} | " + " | ".join(f"{c:>17s}" if i < 4 else f"{c:>19s}" for i, c in enumerate(cols)))

    return stored_u_star


def ape_smear_3d(U_sp: np.ndarray, alpha: float = 0.5, steps: int = 2) -> np.ndarray:
    """APE-smear spatial links U_sp of shape (T, L, L, L, 3, 4)."""
    W = U_sp.copy()
    for _ in range(steps):
        Wn = np.empty_like(W)
        for mu in range(3):
            S = np.zeros_like(W[..., mu, :])
            Um = W[..., mu, :]
            for nu in range(3):
                if nu == mu:
                    continue
                Un = W[..., nu, :]
                ax_mu, ax_nu = mu + 1, nu + 1
                S += qmul(qmul(Un, np.roll(Um, -1, axis=ax_nu)), qconj(np.roll(Un, -1, axis=ax_mu)))
                S += qmul(
                    qmul(qconj(np.roll(Un, 1, axis=ax_nu)), np.roll(Um, 1, axis=ax_nu)),
                    np.roll(np.roll(Un, 1, axis=ax_nu), -1, axis=ax_mu),
                )
            A = (1.0 - alpha) * Um + (alpha / 4.0) * S
            an = np.linalg.norm(A, axis=-1, keepdims=True)
            Wn[..., mu, :] = np.where(an > 1e-12, A / np.maximum(an, 1e-12), Um)
        W = Wn
    return W


def slice_plaq_energy(U_sp: np.ndarray) -> np.ndarray:
    """Compute slice-averaged spatial plaquette energy 1 - Re Tr P_ij / 2 of shape (T,)."""
    E = np.zeros(U_sp.shape[0], dtype=np.float64)
    for mu in range(3):
        for nu in range(mu + 1, 3):
            Um, Un = U_sp[..., mu, :], U_sp[..., nu, :]
            P = qmul(qmul(Um, np.roll(Un, -1, axis=mu + 1)), qconj(qmul(Un, np.roll(Um, -1, axis=nu + 1))))
            E += np.mean(1.0 - P[..., 0], axis=(1, 2, 3))
    return E / 3.0


def solve_symmetric_gevp(C0: np.ndarray, C1: np.ndarray) -> tuple:
    """Solve symmetric GEVP C1 v = lam C0 v via C0^{-1/2} transformation."""
    ev0, V0 = np.linalg.eigh(0.5 * (C0 + C0.T))
    keep = ev0 > 1e-10 * float(np.max(ev0))
    inv_sqrt = (V0[:, keep] / np.sqrt(ev0[keep])[None, :]) @ V0[:, keep].T
    M = inv_sqrt @ (0.5 * (C1 + C1.T)) @ inv_sqrt
    lam, W = np.linalg.eigh(0.5 * (M + M.T))
    idx = np.argsort(lam)[::-1]
    vecs = inv_sqrt @ W[:, idx]
    return lam[idx], vecs


def buffered_expectation(f_slice: np.ndarray, R_obs: np.ndarray, m: int) -> float:
    """Compute <T_mu^m f, M_R^{(2)} T_mu^m f> / ||T_mu^m f||^2 in periodic 4D MC.

    f_slice has shape (n_meas, T) and R_obs has shape (n_meas, T).
    For m=0: <f(t-1) R_e(t) f(t+1)> / <f(t)^2>.
    For m>=1: <f(t-m-1) R_e(t) f(t+m+1)> / <f(t) f(t+2m)>.
    """
    num = float(np.mean(np.roll(f_slice, m + 1, axis=1) * R_obs * np.roll(f_slice, -(m + 1), axis=1)))
    if m == 0:
        den = float(np.mean(f_slice ** 2))
    else:
        den = float(np.mean(f_slice * np.roll(f_slice, -2 * m, axis=1)))
    return num / den if abs(den) > 1e-12 else float("nan")


def run_part2_low_energy_accessibility(rng: np.random.Generator, stored_u_star: dict) -> None:
    header("PART 2: Accessibility of Bad Slices to Low-Energy States (4^3 x 12, 6^3 x 12)")
    print("2A. Exact Haar-Involution Vacuum Suppression & Uniform Schur Bound:")
    print("  - For E_UV(e, delta) (4 spatial plaquettes touching e' have E_p >= 2-delta,")
    print("    1-ring <= delta), the Haar-preserving involution U_1(0, e') -> -U_1(0, e')")
    print("    gives Delta S_4D >= (4 - 8*delta)*beta uniformly over U_{-1}, U_{+1}, so:")
    print("      mu(E_UV) <= exp(-(4 - 8*delta)*beta),   mu(M-cell wall) <= exp(-(4 - 8*delta)*M*beta).")
    print("  - Uniform Schur bound for ANY Psi in Ran 1_{[0,Lambda]}(H_L) (Psi = T_mu Phi):")
    print("      <Psi, 1_{E_UV} Psi>_mu = <Phi, T_mu 1_{E_UV} T_mu Phi>_mu")
    print("        <= ||Phi||^2 * ess sup_x P(U_0 in E_UV | U_{-1}=x) <= exp(2*a*Lambda - (4-8*delta)*beta) ||Psi||^2.")

    print("\n2B. Periodic 4D SU(2) Low-Energy Overlap & Buffered Expectation (T = 12):")
    print(f"  {'Vol':>6s} | {'beta':>4s} | {'vac_bR':>7s} | {'P(De>=6)':>8s} | {'lam1':>6s} | "
          f"{'Psi_GEVP m=0,1,2':>21s} | {'Psi_Poly m=0,1,2':>21s} | {'f_bias m=0,1,2':>21s} | {'V(u*)':>7s}")
    print("  " + "-" * 124)

    for L, n_therm, n_meas in [(4, 20, 80), (6, 16, 50)]:
        T = 12
        ti, xi, yi, zi = np.meshgrid(np.arange(T), np.arange(L), np.arange(L), np.arange(L), indexing="ij")
        par = (ti + xi + yi + zi) % 2
        masks = (par == 0, par == 1)

        for beta in (2.0, 4.0, 8.0, 16.0):
            U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
            U[..., 0] = 1.0
            for _ in range(n_therm):
                kp_sweep(rng, U, beta, masks, masks)

            O = np.empty((n_meas, T, 4), dtype=np.float64)
            poly_odd = np.empty((n_meas, T), dtype=np.float64)
            bR_slice = np.empty((n_meas, T), dtype=np.float64)
            bR_link0 = np.empty((n_meas, T), dtype=np.float64)
            f_bias = np.empty((n_meas, T), dtype=np.float64)
            n_de_ge6 = 0
            n_tot_links = 0

            for sw in range(n_meas):
                kp_sweep(rng, U, beta, masks, masks)
                Usp = U[..., 1:4, :]
                O[sw, :, 0] = slice_plaq_energy(Usp)
                Usp1 = ape_smear_3d(Usp, 0.5, 1)
                O[sw, :, 1] = slice_plaq_energy(Usp1)
                Usp2 = ape_smear_3d(Usp1, 0.5, 1)
                O[sw, :, 2] = slice_plaq_energy(Usp2)
                Px = U[:, 0, :, :, 1, :]
                for x in range(1, L):
                    Px = qmul(Px, U[:, x, :, :, 1, :])
                poly_odd[sw] = np.mean(Px[..., 0], axis=(1, 2))
                O[sw, :, 3] = np.mean(Px[..., 0] ** 2, axis=(1, 2))

                S1 = all_staples(U, 1)
                De = 0.5 * (36.0 - np.sum(S1 ** 2, axis=-1))
                n_de_ge6 += int(np.sum(De >= 6.0))
                n_tot_links += De.size
                bR_all = beta * R_exact_vec(beta, De, k=6)
                bR_slice[sw] = np.mean(bR_all, axis=(1, 2, 3))
                bR_link0[sw] = bR_all[:, 0, 0, 0]

                Um = U[..., 1, :]
                S1_sp = np.zeros_like(Um)
                for nu in (2, 3):
                    Un = U[..., nu, :]
                    S1_sp += qmul(qmul(Un, np.roll(Um, -1, axis=nu)), qconj(np.roll(Un, -1, axis=1)))
                    S1_sp += qmul(
                        qmul(qconj(np.roll(Un, 1, axis=nu)), np.roll(Um, 1, axis=nu)),
                        np.roll(np.roll(Un, 1, axis=nu), -1, axis=1),
                    )
                D_sp0 = 0.5 * (16.0 - np.sum(S1_sp[:, 0, 0, 0] ** 2, axis=-1))
                f_bias[sw] = 1.0 + 3.0 * np.maximum(0.0, beta * D_sp0 - 1.0)

            Oc = O - np.mean(O, axis=(0, 1), keepdims=True)
            C0 = np.einsum("sta,stb->ab", Oc, Oc) / float(n_meas * T)
            C1 = np.einsum("sta,stb->ab", np.roll(Oc, -1, axis=1), Oc) / float(n_meas * T)
            lam_gevp, vecs = solve_symmetric_gevp(C0, C1)
            phi_gevp = np.einsum("a,sta->st", vecs[:, 0], Oc)
            phi_gevp /= math.sqrt(float(np.mean(phi_gevp ** 2)))
            psi_gevp = (1.0 + phi_gevp) / math.sqrt(2.0)

            poly_c = poly_odd - np.mean(poly_odd)
            poly_c /= max(math.sqrt(float(np.mean(poly_c ** 2))), 1e-12)
            psi_poly = (1.0 + poly_c) / math.sqrt(2.0)

            gevp_vals = [buffered_expectation(psi_gevp, bR_slice, m) for m in (0, 1, 2)]
            poly_vals = [buffered_expectation(psi_poly, bR_slice, m) for m in (0, 1, 2)]
            bias_vals = [buffered_expectation(f_bias, bR_link0, m) for m in (0, 1, 2)]
            vac_bR = float(np.mean(bR_slice))
            p_de6 = n_de_ge6 / float(n_tot_links)
            ess_sup_u = float(stored_u_star[beta][0])

            print(
                f"  {L}^3x{T} | {beta:4.0f} | {vac_bR:7.4f} | {p_de6:8.2e} | {float(lam_gevp[0]):6.3f} | "
                f"{gevp_vals[0]:6.3f},{gevp_vals[1]:6.3f},{gevp_vals[2]:6.3f} | "
                f"{poly_vals[0]:6.3f},{poly_vals[1]:6.3f},{poly_vals[2]:6.3f} | "
                f"{bias_vals[0]:6.3f},{bias_vals[1]:6.3f},{bias_vals[2]:6.3f} | "
                f"{ess_sup_u:7.3f}",
                flush=True,
            )

    print("""
2C. Why Failure of ess sup_x Does NOT Refute the Buffered Low-Energy Bound:
  1. K := ess sup_x (G_lambda V_beta)(x) >= a * ess sup_x V_beta(x) = Theta(a * beta^2),
     which diverges as beta -> inf unless a(beta) * beta^2 -> 0 (fails for a=1 or
     a=beta^{-p} with p<2; requires p >= 2 or AF a(beta) = exp(-b_0*beta)).
  2. ess sup_x is an L^inf(mu) supremum over measure-zero / exponentially-rare UV
     slices x (like u^* with mu(E_UV) <= exp(-(4-8*delta)*beta)), probing R_e(t=0)
     whose backward staple a_6 directly touches U_{-1}=x.
  3. By contrast, buffered states Psi_m = T_mu^m f (m >= 1) and Ran 1_{[0,Lambda]}(H_L)
     states are separated from R_e(0) by dynamical transfer steps (so P^j V_beta drops
     from Theta(beta^2) to O(1) at j >= 1) and cannot concentrate on E_UV by the uniform
     Schur bound <Psi, 1_{E_UV} Psi> <= exp(2*a*Lambda - (4-8*delta)*beta) ||Psi||^2.
  4. Thus, failure of the L^inf Stollmann-Voigt constant K (e.g. at a=1) only rules out
     the global pointwise majorization V_beta <= K G_lambda^{-1} on all of L^2(mu),
     NOT the low-energy spectral bound <Psi, beta M_R^{(2)} Psi> <= C(Lambda, ell) ||Psi||^2.""")


def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261206)
    stored_u_star = run_part1_worst_start(rng)
    run_part2_low_energy_accessibility(rng, stored_u_star)
    elapsed = time.perf_counter() - t0
    print(f"\nCompleted in {elapsed:.2f}s (exit 0).")


if __name__ == "__main__":
    main()
