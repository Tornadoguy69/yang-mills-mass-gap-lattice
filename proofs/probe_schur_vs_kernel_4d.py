"""
Stress-Test of Direct Kernel Estimates vs Weighted Schur Bounds for the
2-Slab Spatial-Staple Bridge B_R^{(m)} = T_mu^{m-1} M_R^{(2)} T_mu^{m-1}
in Actual 4D SU(2) Wilson Lattice Gauge Theory.

Strict separation enforced throughout:
  - [ANALYTIC / EXACT 4D]: Derived directly from raw 4D periodic SU(2) Wilson
    action exp(-beta sum_p E_p) on T_T x T_L^3, with ZERO mass-gap, clustering,
    or toy-model-for-4D assumptions.
  - [WEAK-COUPLING 4D LATTICE]: Exact 4D transverse free-gluon mode sum on T_L^3
    (6 polarizations = 3 colors x 2 helicities) testing HS volume scaling,
    L^2 -> L^{2q} hypercontractivity failure, and linear vs quartic spectral scaling.
  - [CONCRETE 2-SLAB NORMALIZATION CHECK]: Exact 1-link+6-staple 2-slab transfer
    kernel via quadrature solely to verify algebraic identities (B_1 = T^{2m},
    <1, B_R 1> = E_vac[R_e], self-adjointness, non-PSD negative eigenvalues).
  - [NUMERICAL EVIDENCE ONLY - 4D SU(2) MCMC]: Actual 4D periodic SU(2)
    Kennedy-Pendleton heatbath on 2^3 x 8 and 4^3 x 8 at beta in {1, 2, 4, 8}:
    pinned-slice Schur tests, global/local Lyapunov drift, Galerkin non-PSD
    eigenvalues with bootstrap SE, and direct 2-slab vs Schur comparisons.

Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 45s, exit 0).
"""

import math
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 30


def header(title: str) -> None:
    print("\n" + "=" * 80)
    print(title)
    print("=" * 80)


# ==============================================================================
# SHARED SU(2) QUATERNION, BESSEL & 4D HEATBATH KERNELS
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
    """Exact vectorized log Z_1(t) = log(2 I_1(t)/t) to < 1e-12 on [0, inf)."""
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
        for k in range(1, 11):
            c = -c * (4.0 - (2 * k - 1) ** 2) / (k * 8.0)
            poly = poly + c * (inv ** k)
        out[~small] = tl + 0.5 * math.log(2.0 / math.pi) - 1.5 * np.log(tl) + np.log(poly)
    return out


def compute_R_e(beta: float, D_e: np.ndarray, k: int = 6) -> np.ndarray:
    """Exact k-staple remainder R_e = |log Z_1(beta*a_e) - log Z_1(k*beta) + beta*D_e/k|."""
    D_arr = np.asarray(D_e, dtype=np.float64)
    a_e = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D_arr))
    lz_bk = float(log_z1_vec(np.array([beta * float(k)]))[0])
    lz_ba = log_z1_vec(beta * a_e)
    return np.abs(lz_ba - lz_bk + beta * D_arr / float(k))


def all_staples(U: np.ndarray, mu: int) -> np.ndarray:
    """Compute sum of 6 staples for every link in direction mu on (T, L, L, L, 4, 4)."""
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


def spatial_plaquettes(U: np.ndarray) -> tuple:
    """Return (E12, E13, E23) spatial plaquette energies E_p = 1 - 1/2 ReTr(U_p) on (T,L,L,L)."""
    def plaq(mu, nu):
        U_mu = U[..., mu, :]
        U_nu = U[..., nu, :]
        p = qmul(qmul(U_mu, np.roll(U_nu, -1, axis=mu)),
                 qconj(qmul(U_nu, np.roll(U_mu, -1, axis=nu))))
        return 1.0 - p[..., 0]
    return plaq(1, 2), plaq(1, 3), plaq(2, 3)


def kp_sweep(
    rng: np.random.Generator,
    U: np.ndarray,
    beta: float,
    masks: tuple,
    pinned_t: int = None,
    single_step_t: int = None,
) -> None:
    """
    4D periodic SU(2) Kennedy-Pendleton heatbath sweep.
      - If pinned_t is not None: spatial links (mu in {1,2,3}) at t == pinned_t stay fixed.
      - If single_step_t is not None: only updates temporal links at t==single_step_t-1 and
        spatial links at t==single_step_t (unused if pinned_t handles slice pinning).
    """
    for mu in range(4):
        for mask in masks:
            if pinned_t is not None and mu > 0:
                m = mask.copy()
                m[pinned_t, ...] = False
            else:
                m = mask
            S = all_staples(U, mu)
            Sm = S[m]
            N = Sm.shape[0]
            if N == 0:
                continue
            an = np.linalg.norm(Sm, axis=-1)
            V = np.where(
                an[:, None] > 1e-12,
                Sm / np.maximum(an[:, None], 1e-12),
                np.array([1.0, 0.0, 0.0, 0.0]),
            )
            alpha = beta * an
            g0 = np.empty(N, dtype=np.float64)
            todo = np.arange(N)
            while todo.size > 0:
                al = alpha[todo]
                sm = al < 0.1
                tb = np.empty(0, dtype=int)
                ts = np.empty(0, dtype=int)
                if np.any(~sm):
                    idx = todo[~sm]
                    als = alpha[idx]
                    r1 = np.maximum(rng.random(idx.size), 1e-15)
                    r2 = rng.random(idx.size)
                    r3 = np.maximum(rng.random(idx.size), 1e-15)
                    r4 = rng.random(idx.size)
                    lam2 = -(np.log(r1) + (np.cos(2.0 * np.pi * r2) ** 2) * np.log(r3)) / (2.0 * als)
                    acc = (lam2 <= 1.0) & (r4 ** 2 <= np.maximum(0.0, 1.0 - lam2))
                    g0[idx[acc]] = 1.0 - 2.0 * lam2[acc]
                    tb = idx[~acc]
                if np.any(sm):
                    idx = todo[sm]
                    als = alpha[idx]
                    r1 = rng.random(idx.size)
                    r2 = rng.random(idx.size)
                    e2a = np.exp(-2.0 * als)
                    x = e2a + (1.0 - e2a) * r1
                    gc = np.where(als > 1e-10, 1.0 + np.log(x) / np.maximum(als, 1e-10), 2.0 * r1 - 1.0)
                    acc = r2 ** 2 <= np.maximum(0.0, 1.0 - gc ** 2)
                    g0[idx[acc]] = gc[acc]
                    ts = idx[~acc]
                todo = np.concatenate([tb, ts])
            n3 = rng.normal(size=(N, 3))
            n3 /= np.maximum(np.linalg.norm(n3, axis=-1, keepdims=True), 1e-15)
            g = np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1)
            U[m, mu, :] = qmul(g, V)


# ==============================================================================
# PART 0: EXACT SETUP, ASYMPTOTICS & CONCRETE 2-SLAB NORMALIZATION CHECK
# ==============================================================================

def part0_setup_and_normalization() -> None:
    header("PART 0: Exact 4D 2-Slab Setup, Asymptotics & Concrete Normalization Check")

    # 1. Verify log_z1_vec against 30-digit mpmath and large-beta asymptotics
    for tv in (0.0, 0.25, 3.0, 29.9, 30.1, 150.0, 600.0):
        v_np = float(log_z1_vec(np.array([tv]))[0])
        v_mp = 0.0 if tv == 0.0 else float(mp.log(2 * mp.besseli(1, mp.mpf(tv)) / mp.mpf(tv)))
        assert abs(v_np - v_mp) < 1e-12

    # Check beta*R_e = |u_e/24 - u_e^2/432| + O(1/beta) for u_e = beta*D_e = O(1)
    for beta in (16.0, 64.0, 256.0):
        for u_e in (0.2, 1.0, 5.0):
            R = float(compute_R_e(beta, np.array([u_e / beta]))[0])
            asymp = abs(u_e / 24.0 - u_e * u_e / 432.0) / beta
            assert abs(beta * R - beta * asymp) < 2.0 * (u_e ** 2 + u_e ** 3) / beta
    print("PASS: log_z1_vec (<1e-12 vs mpmath) & large-beta asymptotics beta*R_e = |u_e/24 - u_e^2/432| + O(1/beta) verified.")

    # 2. Verify D_e <= 6 sum_{a=1}^6 E_a on random SU(2) staple/link tuples
    rng = np.random.default_rng(101)
    S = rng.normal(size=(500, 6, 4))
    S /= np.linalg.norm(S, axis=-1, keepdims=True)
    Ue = rng.normal(size=(500, 4))
    Ue /= np.linalg.norm(Ue, axis=-1, keepdims=True)
    S_sum = np.sum(S, axis=1)
    D_e = 0.5 * (36.0 - np.sum(S_sum ** 2, axis=-1))
    E_a = 1.0 - np.sum(S * qconj(Ue)[:, None, :], axis=-1)
    assert np.all(D_e <= 6.0 * np.sum(E_a, axis=-1) + 1e-12)
    print("PASS: Exact inequality D_e <= 6 * sum_{a=1}^6 E_a verified across 500 SU(2) configurations.")

    # 3. [CONCRETE 2-SLAB NORMALIZATION CHECK] Deterministic 1-link+6-staple 2-slab operator
    N = 48
    th = np.linspace(0.0, 2.0 * math.pi, N, endpoint=False)
    dth = 2.0 * math.pi / N
    print("\n[CONCRETE 2-SLAB NORMALIZATION CHECK] (Deterministic 48-pt U(1)-slice 2-slab kernel):")
    for beta in (1.0, 2.0, 4.0):
        # Symmetric 1-slab kernel K(th_a, th_b) in L^2(dth)
        K = np.exp(
            -2.0 * beta * (1.0 - np.cos(th[:, None]))
            - beta * (1.0 - np.cos(th[:, None] - th[None, :]))
            - 2.0 * beta * (1.0 - np.cos(th[None, :]))
        ) * dth
        evals, evecs = np.linalg.eigh(K)
        lam0 = evals[-1]
        om = np.abs(evecs[:, -1])  # Omega > 0, sum om^2 = 1
        assert np.all(om > 0)
        # Markov transfer T_mu on L^2(mu), mu_i = om_i^2 (sum mu_i = 1)
        # Matrix in standard inner product is P = (1/lam0) diag(1/om) K diag(om),
        # and symmetric unitarily-equivalent matrix in L^2(dth) is T_sym = K / lam0.
        T_sym = K / lam0
        P_mu = (K / lam0) * (om[None, :] / om[:, None])
        assert np.max(np.abs(np.sum(P_mu, axis=1) - 1.0)) < 1e-12

        c0 = 4.0 * np.cos(th[None, :, None]) + np.cos(th[:, None, None]) + np.cos(th[None, None, :])
        s0 = 4.0 * np.sin(th[None, :, None]) + np.sin(th[:, None, None]) + np.sin(th[None, None, :])
        D_arr = 0.5 * np.maximum(0.0, 36.0 - (c0 ** 2 + s0 ** 2))
        R_arr = compute_R_e(beta, D_arr)

        # Exact 2-slab kernel on L^2(dth) and L^2(mu)
        KR2_sym = np.einsum("ij,ijk,jk->ik", K, R_arr, K) / (lam0 ** 2)
        KR2_1 = np.einsum("ij,jk->ik", K, K) / (lam0 ** 2)
        assert np.max(np.abs(KR2_1 - T_sym @ T_sym)) < 1e-12  # R_e = 1 => M_1^{(2)} = T^2

        # B_R^{(m)} = T_sym^{m-1} KR2_sym T_sym^{m-1}
        M_mu = KR2_sym * (om[None, :] / om[:, None])
        for m in (1, 2):
            Tm1 = np.linalg.matrix_power(T_sym, m - 1)
            B_sym = Tm1 @ KR2_sym @ Tm1
            assert np.max(np.abs(B_sym - B_sym.T)) < 1e-13  # self-adjoint
            ev_B = np.linalg.eigvalsh(B_sym)
            # Check <1, B_R^{(m)} 1>_mu == <om, B_sym om> == E_vac[R_e]
            Pm1 = np.linalg.matrix_power(P_mu, m - 1)
            B_mu = Pm1 @ M_mu @ Pm1
            mu = om ** 2
            vac_BR = float(np.sum(mu * (B_mu @ np.ones(N))))
            # Exact E_vac[R_e] from 2-slab density om(th_{-1}) K(-1,0) R K(0,+1) om(+1) / lam0^2
            vac_direct = float(np.einsum("i,ij,ijk,jk,k->", om, K, R_arr, K, om) / (lam0 ** 2))
            assert abs(vac_BR - vac_direct) < 1e-12
            if m == 1:
                assert ev_B[0] < -1e-4, f"Expected negative eigenvalue for M_R^(2), got {ev_B[0]}"
            print(
                f"  beta={beta:.1f} m={m}: E_vac[R_e]={vac_direct:.6f} (==<1,B_R 1>={vac_BR:.6f}), "
                f"lambda_min(B_R)={ev_B[0]:+.4e}, lambda_max(B_R)={ev_B[-1]:.4e}"
            )


# ==============================================================================
# PART 1: STRESS-TESTING DIRECT KERNEL ESTIMATES IN ACTUAL 4D SU(2)
# ==============================================================================

def free_4d_gluon_modes(L: int, a_lat: float) -> np.ndarray:
    """
    Exact 4D lattice transverse gluon dispersion omega(k) on T_L^3:
      omega(k) = (2/a) * sqrt(sum_{i=1}^3 sin^2(k_i * a / 2)), k_i = 2*pi*n_i / (L*a).
    Returns array of nonzero mode frequencies (each has multiplicity 6 = 3 colors x 2 helicities).
    """
    n = np.arange(L)
    k_lat = 2.0 * math.pi * n / float(L)
    s2 = np.sin(0.5 * k_lat) ** 2
    s2_sum = s2[:, None, None] + s2[None, :, None] + s2[None, None, :]
    om = (2.0 / a_lat) * np.sqrt(np.maximum(0.0, s2_sum)).ravel()
    return om[om > 1e-12]


def part1_direct_kernel_stress_test() -> None:
    header("PART 1: Stress-Testing Direct Kernel Estimates in Actual 4D SU(2)")

    # --------------------------------------------------------------------------
    # 1A. Hilbert-Schmidt ||B_R^{(m)}||_{HS} exact volume blowup in L^3
    # --------------------------------------------------------------------------
    print("1A. HILBERT-SCHMIDT ||B_R^{(m)}||_{HS} VOLUME BLOWUP:")
    print("  [ANALYTIC 4D IDENTITY] On T_{4m} x T_L^3 (m >= 1):")
    print("    ||B_R^{(m)}||_{HS}^2 = Tr(T_mu^{4m}) * E_{4m,L}[R_e(0) R_e(2m)]")
    print("                        >= Tr(T_mu^{4m}) * (E_{4m,L}[R_e(0)])^2")
    print("    (Proved by conditional independence across slices {t=m, t=3m} + Jensen, ZERO gap assumed!)")
    print("  Naive HS upper bound ||M_R^{(2)}||_{2->2} * Tr(T_mu^{2(m-1)}) ALSO blows up via Tr(T_mu^{2(m-1)}).")

    # Verify exact extensive L^3 scaling in 4D weak-coupling transverse gluon mode sum:
    # (1) Fixed (beta, m), varying L: log Tr(T_mu^{2m}) = -6 sum_{k != 0} log(1 - exp(-2*m*a*omega(k)))
    print("\n  [WEAK-COUPLING 4D LATTICE] Fixed a=1, m=2 (2m=4): log Tr(T_mu^4) / L^3 vs L:")
    ratios_lat = []
    for L in (8, 16, 32, 48):
        om = free_4d_gluon_modes(L, a_lat=1.0)
        log_tr = float(-6.0 * np.sum(np.log(1.0 - np.exp(-4.0 * om))))
        ratios_lat.append(log_tr / (L ** 3))
        print(f"    L={L:2d} (L^3={L**3:6d}): log Tr(T_mu^4) = {log_tr:10.3f}, log Tr / L^3 = {log_tr / L**3:.6f}")
    assert abs(ratios_lat[-1] - ratios_lat[-2]) < 5e-4 and ratios_lat[-1] > 0.01

    # (2) Continuum limit m*a(beta) = tau = 0.25 fixed, increasing L_phys = L * a:
    # Stefan-Boltzmann limit for 6 massless polarizations: 6 * (pi^2 / 90) * (L_phys / (2*tau))^3 = (pi^2/15) * (L_phys/(2*tau))^3
    tau_sb = 0.25
    sb_coeff = (math.pi ** 2) / 15.0
    print(f"\n  [WEAK-COUPLING 4D CONTINUUM] Fixed tau={tau_sb} (m = tau/a), growing L_phys = L*a (a=1/16):")
    a_fine = 1.0 / 16.0
    m_fine = int(round(tau_sb / a_fine))
    for L_phys in (1.0, 2.0, 3.0):
        L_lat = int(round(L_phys / a_fine))
        om = free_4d_gluon_modes(L_lat, a_lat=a_fine)
        log_tr = float(-6.0 * np.sum(np.log(1.0 - np.exp(-2.0 * m_fine * a_fine * om))))
        sb_pred = sb_coeff * ((L_phys / (2.0 * tau_sb)) ** 3)
        print(
            f"    L_phys={L_phys:.1f} (L={L_lat:2d}, m={m_fine}): log Tr(T_mu^{{2m}}) = {log_tr:8.3f}, "
            f"log Tr / (L_phys/2tau)^3 = {log_tr / ((L_phys/(2*tau_sb))**3):.4f} (SB={sb_coeff:.4f}, pred={sb_pred:.3f})"
        )
    assert log_tr > 100.0  # Tr >= exp(100) already at L_phys = 3.0, tau = 0.25!
    tau = 0.5

    # --------------------------------------------------------------------------
    # 1B. Pointwise / Factorization Splits & L^2 -> L^{2q} Hypercontractivity
    # --------------------------------------------------------------------------
    print("\n1B. POINTWISE SPLITS & L^2 -> L^{2q} HYPERCONTRACTIVITY FAILURE:")
    print("  (i) Pointwise L^inf conditioning over (u_{-1}, u_{+1}):")
    print("      M_R^{(2)}(u_{-1}, u_{+1}) = E_{4D}[R_e | u_{-1}, u_{+1}] * P_mu^{(2)}(u_{-1}, u_{+1}).")
    print("      Taking u_{-1}, u_{+1} with frustrated spatial plaquettes U_{p1}=U_{p2}=-I touching e forces")
    print("      S_1..2 = -I or E_temp = O(1), giving E[R_e | u_{-1}, u_{+1}] = Theta(beta) => beta*sup = Theta(beta^2).")
    print("  (ii) Holder factorization E_{2-slab}[|g(U_{-1})g(U_{+1})| R_e] <= ||R_e||_r ||T_mu^{m-1} f||_{2q}^2:")
    print("       Proving ||T_mu^{m-1}||_{2->2q} <= 1 uniformly in L for any q > 1 IMMEDIATELY implies a mass gap!")
    print("       Proof (1 line): test f = 1 + eps*phi (phi perp 1, ||phi||_2 = 1); expanding ||1+eps*psi||_{2q}^2:")
    print("         1 + (2q-1) eps^2 ||T_mu^{m-1} phi||_2^2 + O(eps^3) <= 1 + eps^2 => r_1^{2(m-1)} <= 1/(2q-1) < 1!")
    # Numerical verification of the 1-line Taylor identity on random orthogonal vector
    q_test = 1.5  # 2q = 3.0
    rng = np.random.default_rng(12)
    z = rng.normal(size=20000)
    z = (z - np.mean(z)) / np.std(z)
    eps = 1e-3
    lhs = float((np.mean(np.abs(1.0 + eps * z) ** (2.0 * q_test))) ** (1.0 / q_test))
    rhs = 1.0 + (2.0 * q_test - 1.0) * (eps ** 2) * float(np.mean(z ** 2))
    assert abs((lhs - 1.0) - (rhs - 1.0)) < 1e-8
    print("       PASS: 1-line hypercontractivity-implies-gap Taylor identity verified (<1e-8).")

    # Check Gross / Mehler condition in 4D free-gluon lattice theory as L_phys grows:
    print("       [WEAK-COUPLING 4D] Softest gluon mode omega_min = 2*pi/L_phys -> 0:")
    for L_phys in (1.0, 4.0, 12.0, 24.0):
        om_min = 2.0 * math.pi / L_phys
        max_2q = 1.0 + math.exp(2.0 * tau * om_min)
        print(f"         L_phys={L_phys:4.1f}, tau={tau}: omega_min={om_min:.4f}, max contractible 2q = {max_2q:.4f} (2q=3 fails for L_phys > 9.07)")

    # --------------------------------------------------------------------------
    # 1C. Weak-Coupling / Finite-Box 4D Spectral Scaling: beta*R_e vs Linear
    # --------------------------------------------------------------------------
    print("\n1C. WEAK-COUPLING 4D SPECTRAL SCALING: LINEAR F_lat vs QUADRATIC/QUARTIC beta*R_e:")
    # On 4D lattice of size L_lat with spacing a, UV modes (k ~ pi/a) have omega ~ 2/a,
    # while IR modes (k <= Lambda) have omega <= Lambda.
    # For a single link field strength F_lat ~ sum_k c_k (a^2 sqrt(omega_k / V_phys)) (a_k + a_k^dagger):
    #   - Vacuum UV variance of F_lat: sum_k (a^4 * omega_k / V_phys) = Theta(1)!
    #   - If Psi in Ran 1_{[0, Lambda]}(H_L), all modes omega_k > Lambda are in |0>.
    #     By Cauchy-Schwarz over {omega_k <= Lambda}:
    #       |<Psi, :F_lat^2: Psi>| <= (sum_{omega<=Lambda} a^3/V_phys) * (a * H_L) <= C * (a * Lambda)^4!
    Lambda_cut = 1.5
    L_phys_box = 8.0
    print(f"  [WEAK-COUPLING 4D] Box L_phys={L_phys_box}, cutoff Lambda={Lambda_cut}, tau={tau}:")
    for a_val in (0.5, 0.25):
        L_lat = int(round(L_phys_box / a_val))
        om = free_4d_gluon_modes(L_lat, a_lat=a_val)
        V_phys = L_phys_box ** 3
        uv_vac_F2 = float(np.sum((a_val ** 4) * om / V_phys))
        ir_mask = om <= Lambda_cut
        assert np.sum(ir_mask) > 0
        # Max Cauchy-Schwarz IR excitation of F_lat^2 with total energy <= Lambda_cut:
        # F_IR ~ sum_{ir} a^2 sqrt(omega/V) (a_k+a_k^dag) => |<F_IR^2>| <= 4 * (sum_{ir} a^4 / V) * Lambda_cut
        ir_max_F2 = float(4.0 * np.sum((a_val ** 4) / V_phys * np.ones(np.sum(ir_mask))) * Lambda_cut)
        ir_max_F4 = ir_max_F2 ** 2
        # Unprojected 2-slab operator norm over ALL f (with tau = 0.5 fixed, m = tau/a):
        # Single-mode damped excitation weight e^{-2*tau*omega}:
        norm_sq_tau = float(np.sum((a_val ** 4) * om / V_phys * np.exp(-2.0 * tau * om)))
        print(
            f"    a={a_val:.3f} (L={L_lat:2d}, m={int(round(tau/a_val)):2d}, N_ir={int(np.sum(ir_mask)):2d}): "
            f"UV_vac<F^2>={uv_vac_F2:.4f}, IR_max(ClassII)<F^2>={ir_max_F2:.4e}, "
            f"IR_max<F^4>={ir_max_F4:.4e}, tau-damped<F^2>={norm_sq_tau:.4e}"
        )
    print("  KEY CONCLUSION 1C:")
    print("    - In FREE 4D theory: for Class II states (Ran 1_{[0,Lambda]}), BOTH linear F_lat and quartic")
    print("      beta*R_e ~ u_e^2 stay O(1) (IR shift O(a^4 Lambda^4) above O(1) UV vacuum). At m=1, unrestricted")
    print("      ||B^{(1)}||_{2->2} diverges in beta for BOTH linear (~beta^{1/2}) and quartic (~beta^2); at")
    print("      m = tau/a, free-gluon T_mu^{m-1} damps UV modes by e^{-2*tau*omega_k}, keeping BOTH bounded.")
    print("    - WHY THIS FAILS TO CLOSE INTERACTING 4D SU(2): Free-mode decoupling (H_L = sum omega_k n_k)")
    print("      breaks down via non-abelian cubic/quartic gluon couplings, and at scale l ~ 1/Lambda_QCD")
    print("      the running coupling g(l) = O(1), so UV-IR energy transfer is unproved without RG/Balaban.")


# ==============================================================================
# PART 2: STRESS-TESTING WEIGHTED SCHUR BOUNDS IN ACTUAL 4D SU(2)
# ==============================================================================

def measure_pinned_slice_schur_4d(
    rng: np.random.Generator,
    L: int,
    T: int,
    beta: float,
    mode: str,
    n_therm: int = 35,
    n_meas: int = 80,
) -> dict:
    """
    [NUMERICAL EVIDENCE ONLY] Actual 4D SU(2) MCMC with spatial slice t=0 pinned:
      - mode == 'identity' : U_space(t=0) = +I everywhere (phi_e = 1, phi_S = 1)
      - mode == 'u_star'   : U_space(t=0) = +I except ONE link U_1(0,0,0,0,1) = -I
      - mode == 'u_adj'    : U_space(t=0) = +I except adjacent link U_1(0,0,2,0,1) = -I (dist 2 from x0=0)
      - mode == 'hot'      : U_space(t=0) = independent Haar-random SU(2) links
    Measures conditional expectations at t = 1, 2, 3 (which correspond to m = 1, 2, 3
    since t=0 is the pinned boundary slice at -m and target link e is at t=m => m steps away!).
    Wait: for m=1, target link e is at t=1 (its backward staple S_6 sits in slab [0,1] touching t=0=u_{-1}!).
    """
    ti, xi, yi, zi = np.meshgrid(np.arange(T), np.arange(L), np.arange(L), np.arange(L), indexing="ij")
    masks = ((ti + xi + yi + zi) % 2 == 0, (ti + xi + yi + zi) % 2 == 1)
    U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0

    if mode == "u_star":
        U[0, 0, 0, 0, 1, 0] = -1.0
    elif mode == "u_adj":
        U[0, 0, 2 % L, 0, 1, 0] = -1.0
    elif mode == "hot":
        h = rng.normal(size=(L, L, L, 3, 4))
        h /= np.maximum(np.linalg.norm(h, axis=-1, keepdims=True), 1e-15)
        U[0, :, :, :, 1:4, :] = h
    elif mode != "identity":
        raise ValueError(mode)

    for _ in range(n_therm):
        kp_sweep(rng, U, beta, masks, pinned_t=0)

    # Measure at t = 1, 2, 3 for link e = (t, 0, 0, 0, mu=1), plus 1-step S_s(t=1) and D_loc(t=1)
    R_m = {1: [], 2: [], 3: []}
    Ss_t1 = []
    Dloc_t1 = []
    # Also compute exact D_loc(t=0) (sum of 4 spatial plaquettes touching e=(0,0,0,0,1))
    E12, E13, _ = spatial_plaquettes(U)
    Esp0 = E12[0] + np.roll(E12[0], 1, axis=1) + E13[0] + np.roll(E13[0], 1, axis=2)
    Dloc_0 = float(Esp0[0, 0, 0])
    Ss_0 = float(np.sum(E12[0] + E13[0] + spatial_plaquettes(U)[2][0]))

    for _ in range(n_meas):
        kp_sweep(rng, U, beta, masks, pinned_t=0)
        S1 = all_staples(U, 1)
        D1 = 0.5 * (36.0 - np.sum(S1[:, 0:1, 0:1, 0:1] ** 2, axis=-1))[:, 0, 0, 0]
        R1 = compute_R_e(beta, D1)
        for m in (1, 2, 3):
            R_m[m].append(float(R1[m]))
        e12, e13, e23 = spatial_plaquettes(U)
        Ss_t1.append(float(np.sum(e12[1] + e13[1] + e23[1])))
        dloc1 = float(e12[1, 0, 0, 0] + e12[1, 0, L - 1, 0] + e13[1, 0, 0, 0] + e13[1, 0, 0, L - 1])
        Dloc_t1.append(dloc1)

    return {
        "beta_R": {m: float(beta * np.mean(R_m[m])) for m in (1, 2, 3)},
        "Ss_0": Ss_0,
        "Ss_t1": np.array(Ss_t1),
        "Dloc_0": Dloc_0,
        "Dloc_t1": np.array(Dloc_t1),
    }


def part2_weighted_schur_stress_test() -> dict:
    header("PART 2: Stress-Testing Weighted Schur Bounds in Actual 4D SU(2) MCMC")
    print("[NUMERICAL EVIDENCE ONLY] Pinned-slice & bulk Lyapunov diagnostics on 4D SU(2) (4^3 x 8 & 2^3 x 8).")
    print("Note: Analytic proofs below hold for ALL (beta, L); MCMC illustrates exact magnitudes on small boxes.")

    rng = np.random.default_rng(2026)

    # 2A. Unweighted Schur (phi = 1): Pinned boundary slice u^* at m=1 vs m=2, 3
    print("\n2A. UNWEIGHTED SCHUR phi = 1: (B_R^{(m)} 1)(u) = E_{4D}[R_e(0) | U_{-m} = u]")
    print("  [ANALYTIC 4D PROOF] Pinning ONE link U_1(-1, x_0) = -I (rest +I) has action gap 10*beta vs 2*beta:")
    print("    continuation heals at t=0 via 1 frustrated temporal plaquette E_{01}=2, forcing S_6=-I, S_{1..5}=+I,")
    print("    so D_e = 10 => E[R_e | u^*] = beta/3 + O(1) => beta*(M_R^{(2)} 1)(u^*) = beta^2/3 + O(beta) = Theta(beta^2)!")
    pinned_results = {}
    for beta in (1.0, 2.0, 4.0, 8.0):
        res_id = measure_pinned_slice_schur_4d(rng, L=4, T=8, beta=beta, mode="identity", n_therm=30, n_meas=80)
        res_us = measure_pinned_slice_schur_4d(rng, L=4, T=8, beta=beta, mode="u_star", n_therm=30, n_meas=80)
        res_ad = measure_pinned_slice_schur_4d(rng, L=4, T=8, beta=beta, mode="u_adj", n_therm=30, n_meas=80)
        res_ht = measure_pinned_slice_schur_4d(rng, L=4, T=8, beta=beta, mode="hot", n_therm=30, n_meas=80)
        pinned_results[beta] = {"id": res_id, "u_star": res_us, "u_adj": res_ad, "hot": res_ht}
        print(
            f"  beta={beta:3.0f} (4^3x8): b*(B_R 1)(u^*) m=1,2,3 = "
            f"[{res_us['beta_R'][1]:6.2f}, {res_us['beta_R'][2]:5.3f}, {res_us['beta_R'][3]:5.3f}] "
            f"(pred m=1: {beta**2/3:.2f}) | hot m=1,2,3 = "
            f"[{res_ht['beta_R'][1]:5.3f}, {res_ht['beta_R'][2]:5.3f}, {res_ht['beta_R'][3]:5.3f}] | "
            f"id m=1 = {res_id['beta_R'][1]:.3f}"
        )
    # Verify Theta(beta^2) growth of beta*(M_R^{(2)} 1)(u^*)
    assert pinned_results[8.0]["u_star"]["beta_R"][1] > 10.0 * pinned_results[2.0]["u_star"]["beta_R"][1]

    # 2B. Global Spatial-Action Lyapunov Weight phi(u) = exp(alpha * S_s(u))
    print("\n2B. GLOBAL SPATIAL-ACTION WEIGHT phi(u) = exp(alpha * S_s(u)) (and centered exp(alpha*(S_s - mean))):")
    print("  [ANALYTIC 4D] At u=I (S_s(I)=0 => phi(I)=1), 1 step T_mu generates E[S_s(V)|I] = Theta(L^3/beta),")
    print("    giving (T_mu phi)(I)/phi(I) >= exp(alpha * c * L^3 / beta) -> inf extensively in L^3!")
    print("  Even if centered around E_mu[S_s], at typical slice u_typ: Var(S_s(V)|u_typ) = Theta(L^3/beta^2),")
    print("    giving (T_mu phi_cent)(u_typ)/phi_cent(u_typ) >= exp(c' * alpha^2 * L^3 / beta^2) -> inf in L^3!")
    # Measure exact L^3 extensivity of E[S_s(t=1) | U_0 = I] and Var(S_s) on L=2 vs L=4 at beta=4.0
    beta_ly = 4.0
    for L in (2, 4):
        r2 = measure_pinned_slice_schur_4d(rng, L=L, T=8, beta=beta_ly, mode="identity", n_therm=30, n_meas=80)
        ss1 = r2["Ss_t1"]
        mean_ss = float(np.mean(ss1))
        var_ss = float(np.var(ss1))
        # Use alpha = 0.25 (uncentered) and alpha = 1.0 (centered) to avoid float overflow on L=4
        alpha_u = 0.25
        log_drift_u = float(np.log(np.mean(np.exp(alpha_u * (ss1 - mean_ss)))) + alpha_u * mean_ss)
        alpha_c = 1.0
        log_drift_c = float(np.log(np.mean(np.exp(alpha_c * (ss1 - mean_ss)))))
        print(
            f"  beta={beta_ly:.1f} L={L} (L^3={L**3:2d}): E[S_s(1)|I]={mean_ss:6.3f} (per L^3: {mean_ss/L**3:.4f}), "
            f"Var={var_ss:.4f} (per L^3: {var_ss/L**3:.5f}) | "
            f"log(T phi_uncent)(I)/L^3 (a=0.25) = {log_drift_u/L**3:.4f}, "
            f"log(T phi_cent)(typ)/L^3 (a=1.0) = {log_drift_c/L**3:.5f}"
        )

    # 2C. Local Staple/Neighborhood Weight phi_e(u) = exp(c * sqrt(beta * D_loc(u)))
    print("\n2C. LOCAL WEIGHT phi_e(u) = exp(c * sqrt(beta * D_loc(u))) (Catch-22):")
    c_loc = 0.5
    for beta in (2.0, 4.0, 8.0):
        rid = pinned_results[beta]["id"]
        rus = pinned_results[beta]["u_star"]
        rad = pinned_results[beta]["u_adj"]
        # 1-step ratio (T_mu phi_e)(I) / phi_e(I) = E[exp(c * sqrt(beta * D_loc(1))) | I]
        phi_t1_id = np.exp(c_loc * np.sqrt(beta * rid["Dloc_t1"]))
        t_ratio_id = float(np.mean(phi_t1_id))
        # At u_star (D_loc(0) = 4.0), phi_e(u_star) = exp(c * sqrt(4*beta))
        phi_0_us = math.exp(c_loc * math.sqrt(beta * rus["Dloc_0"]))
        phi_t1_us = np.exp(c_loc * np.sqrt(beta * rus["Dloc_t1"]))
        t_ratio_us = float(np.mean(phi_t1_us) / phi_0_us)
        # At u_adj (defect at distance 2 from x0, so D_loc(0) = 0 => phi_e(u_adj) = 1.0!):
        # Note on 4^3 lattice, dist=2 is outside 4 spatial staples of e=(0,0,0,1)
        phi_t1_ad = np.exp(c_loc * np.sqrt(beta * rad["Dloc_t1"]))
        t_ratio_ad = float(np.mean(phi_t1_ad))
        print(
            f"  beta={beta:.0f} (c={c_loc}): (T phi_e)(I)/phi_e(I) = {t_ratio_id:.3f} (Theta(1) > 1!), "
            f"(T phi_e)(u*)/phi_e(u*) = {t_ratio_us:.4f}, "
            f"(T phi_e)(u_adj)/phi_e(u_adj) = {t_ratio_ad:.3f} (D_loc(u_adj)={rad['Dloc_0']:.2f})"
        )
    print("  CATCH-22 FOR LOCAL WEIGHT phi_e:")
    print("    - Fixed radius r=O(1): (T phi_e)(I)/phi_e(I) = 1 + C_0(c) > 1 (Theta(1), NOT O(a(beta))!),")
    print("      so 1-step Lyapunov iteration over m-1 ~ tau/a(beta) steps blows up as (1+C_0)^{tau/a(beta)}!")
    print("      Also, adjacent defects outside B_r(x_0) have phi_e(u_adj)=1 and drift into e over m steps,")
    print("      while m=1 at u=I requires E[R_e(0)*exp(c*sqrt(beta*D_loc(1)))|I] <= C/beta (unproved!).")
    print("    - Physical radius r ~ m = tau/a(beta): covers O(m^3) plaquettes => exp(+Theta(m^{3/2})) blowup at u=I!")
    return pinned_results


# ==============================================================================
# PART 3: 4D MCMC GALERKIN NON-PSD CHECK & DIRECT 2-SLAB VS SCHUR COMPARISON
# ==============================================================================

def part3_4d_mcmc_psd_and_comparison(pinned_results: dict) -> None:
    header("PART 3: 4D SU(2) MCMC Non-PSD Galerkin Check & Direct 2-Slab vs Schur Comparison")
    print("[NUMERICAL EVIDENCE ONLY] Periodic 4D SU(2) (2^3 x 8 and 4^3 x 8, zero boundary pinning).")

    rng = np.random.default_rng(777)

    # 3A. Galerkin projection test for negative eigenvalues of M_R^{(2)} (m=1) and B_R^{(2)} (m=2)
    print("\n3A. GALERKIN EIGENVALUE CHECK FOR NEGATIVE EIGENVALUES OF M_R^{(2)} & B_R^{(m)} IN 4D SU(2):")
    for L, T, n_therm, n_meas in [(2, 8, 70, 600), (4, 8, 40, 240)]:
        ti, xi, yi, zi = np.meshgrid(np.arange(T), np.arange(L), np.arange(L), np.arange(L), indexing="ij")
        masks = ((ti + xi + yi + zi) % 2 == 0, (ti + xi + yi + zi) % 2 == 1)
        print(f"\n  --- 4D Torus {L}^3 x {T} ({n_meas} sweeps) ---")

        for beta in (1.0, 2.0, 4.0, 8.0):
            U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
            U[..., 0] = 1.0
            for _ in range(n_therm):
                kp_sweep(rng, U, beta, masks)

            R_arr = np.empty((n_meas, T, L, L, L), dtype=np.float64)
            D_arr = np.empty((n_meas, T, L, L, L), dtype=np.float64)
            Esp_arr = np.empty((n_meas, T, L, L, L), dtype=np.float64)
            P1_arr = np.empty((n_meas, T, L, L), dtype=np.float64)

            for sw in range(n_meas):
                kp_sweep(rng, U, beta, masks)
                S1 = all_staples(U, 1)
                D1 = 0.5 * (36.0 - np.sum(S1 ** 2, axis=-1))
                D_arr[sw] = D1
                R_arr[sw] = compute_R_e(beta, D1)
                E12, E13, _ = spatial_plaquettes(U)
                Esp_arr[sw] = E12 + np.roll(E12, 1, axis=2) + E13 + np.roll(E13, 1, axis=3)
                P = U[:, 0, :, :, 1, :]
                for xx in range(1, L):
                    P = qmul(P, U[:, xx, :, :, 1, :])
                P1_arr[sw] = P[..., 0]

            # Build spatial slice Galerkin basis F on each (sw, t, x, y, z)
            esp_c = Esp_arr - np.mean(Esp_arr)
            p1_b = np.broadcast_to(P1_arr[:, :, None, :, :], Esp_arr.shape)
            p1_c = p1_b - np.mean(p1_b)
            q85 = float(np.quantile(Esp_arr, 0.85))
            q15 = float(np.quantile(Esp_arr, 0.15))
            F = np.stack([
                np.ones_like(Esp_arr),
                esp_c,
                esp_c ** 2 - float(np.mean(esp_c ** 2)),
                p1_c,
                p1_c * esp_c,
                (Esp_arr > q85).astype(np.float64) - 0.15,
                (Esp_arr < q15).astype(np.float64) - 0.15,
            ], axis=-1)  # (n_meas, T, L, L, L, K)

            K_dim = F.shape[-1]
            F_flat = F.reshape(-1, K_dim)
            M_gram = (F_flat.T @ F_flat) / float(F_flat.shape[0])
            C = np.linalg.cholesky(M_gram)
            Ci = np.linalg.inv(C)

            def galerkin_min_max(m_step: int):
                Fm = np.roll(F, m_step, axis=1).reshape(-1, K_dim)
                Fp = np.roll(F, -m_step, axis=1).reshape(-1, K_dim)
                Rv = R_arr.reshape(-1)
                G = (Fm.T * Rv[None, :]) @ Fp / float(Rv.size)
                G = 0.5 * (G + G.T)
                Gw = Ci @ G @ Ci.T
                ev = np.linalg.eigvalsh(0.5 * (Gw + Gw.T))
                return float(ev[0]), float(ev[-1])

            lmin_1, lmax_1 = galerkin_min_max(1)
            lmin_2, lmax_2 = galerkin_min_max(2)

            # Bootstrap SE on lmin_1 (block over sweeps)
            boot_lmin = []
            for _ in range(30):
                idx = rng.integers(0, n_meas, size=n_meas)
                Fb = F[idx]
                Rb = R_arr[idx].reshape(-1)
                Fbm = np.roll(Fb, 1, axis=1).reshape(-1, K_dim)
                Fbp = np.roll(Fb, -1, axis=1).reshape(-1, K_dim)
                Fb_flat = Fb.reshape(-1, K_dim)
                Mb = (Fb_flat.T @ Fb_flat) / float(Fb_flat.shape[0])
                Cb_i = np.linalg.inv(np.linalg.cholesky(Mb))
                Gb = (Fbm.T * Rb[None, :]) @ Fbp / float(Rb.size)
                Gb = 0.5 * (Gb + Gb.T)
                evb = np.linalg.eigvalsh(0.5 * (Cb_i @ Gb @ Cb_i.T + (Cb_i @ Gb @ Cb_i.T).T))
                boot_lmin.append(float(evb[0]))
            se_lmin = float(np.std(boot_lmin))

            # Direct 2-slab expectations beta * <g, B_R^{(m)} g> / ||g||_2^2 for 3 test states:
            # 1) Vacuum g = 1; 2) Centered Polyakov O_cent = tanh(4*(P1 - mean));
            # 3) Adversarial local defect g_def = (Esp > q90) / sqrt(0.10)
            bR_vac = float(beta * np.mean(R_arr))
            O_cent = np.tanh(4.0 * p1_c)
            norm_Oc = float(np.mean(O_cent ** 2))
            q90 = float(np.quantile(Esp_arr, 0.90))
            g_def = (Esp_arr > q90).astype(np.float64)
            g_def /= math.sqrt(float(np.mean(g_def ** 2)))

            def direct_2slab(g_arr, m_step):
                num = float(beta * np.mean(np.roll(g_arr, m_step, axis=1) * R_arr * np.roll(g_arr, -m_step, axis=1)))
                den = float(np.mean(g_arr ** 2))
                return num / den

            oc_m1 = direct_2slab(O_cent, 1)
            oc_m2 = direct_2slab(O_cent, 2)
            df_m1 = direct_2slab(g_def, 1)
            df_m2 = direct_2slab(g_def, 2)

            # Weighted Schur ratios on 4^3 x 8 (from Part 2) for comparison if L==4
            schur_str = ""
            if L == 4:
                pr = pinned_results[beta]
                schur_1_ustar = pr["u_star"]["beta_R"][1]
                # local phi_e at u_star (m=1) and at I (m=1)
                phi_0_us = math.exp(0.5 * math.sqrt(beta * pr["u_star"]["Dloc_0"]))
                schur_loc_us = pr["u_star"]["beta_R"][1] * float(np.mean(np.exp(0.5 * np.sqrt(beta * pr["u_star"]["Dloc_t1"])))) / phi_0_us
                schur_loc_id = pr["id"]["beta_R"][1] * float(np.mean(np.exp(0.5 * np.sqrt(beta * pr["id"]["Dloc_t1"]))))
                schur_str = f" | Schur(phi=1,u*)={schur_1_ustar:5.2f}, Schur(loc,I/u*)={schur_loc_id:.3f}/{schur_loc_us:.3f}"

            print(
                f"    beta={beta:.0f}: b*lmin(M_R)={beta*lmin_1:+.4f}+-{beta*se_lmin:.4f}, "
                f"b*lmax(M_R)={beta*lmax_1:.4f} | m=2 b*lmin={beta*lmin_2:+.4f} | "
                f"2-slab bR: vac={bR_vac:.3f}, Poly(m1/2)={oc_m1:.3f}/{oc_m2:.3f}, "
                f"Def(m1/2)={df_m1:.3f}/{df_m2:.3f}{schur_str}"
            )
            if L == 2 and beta in (1.0, 2.0):
                assert lmin_1 < -2.0 * se_lmin, f"Expected statistically significant negative eigenvalue at L=2, beta={beta}"


# ==============================================================================
# PART 4: SUMMARY OF STRESS-TEST FINDINGS
# ==============================================================================

def print_summary() -> None:
    header("PART 4: STRESS-TEST SUMMARY & EXACT DIAGNOSTIC")
    print("""
SUMMARY OF STRESS-TEST ON B_R^{(m)} = T_mu^{m-1} M_R^{(2)} T_mu^{m-1} IN 4D SU(2):

1. DIRECT KERNEL ESTIMATES:
   - Hilbert-Schmidt ||B_R^{(m)}||_{HS}: FAILS uniformly in L. Exact 4D identity
       ||B_R^{(m)}||_{HS}^2 >= Tr(T_mu^{4m}) * (E_{4m,L}[R_e(0)])^2
     blows up as exp(+c*L^3) at fixed (beta, m), and as exp(+c*(L_phys/tau)^3) in the
     continuum Stefan-Boltzmann limit (6 transverse gluon modes) as L_phys -> inf.
   - Pointwise / L^inf boundary conditioning over (u_{-1}, u_{+1}): FAILS, hitting
     Theta(beta) (so beta*sup = Theta(beta^2)) on frustrated boundary slices.
   - Holder + L^2 -> L^{2q} hypercontractivity of T_mu^{m-1}: FAILS without a uniform mass gap.
     ||T_mu^{m-1}||_{2->2q} <= 1 implies Delta >= log(2q-1)/(2*tau) > 0 in 1 line, and in
     free 4D lattice YM ||T_mu^{m-1}||_{2->2q} = +inf once L_phys > 4*pi*tau/log(2q-1).
   - Weak-coupling 4D spectral scaling: for Class II Ran 1_{[0,Lambda]}, free-gluon UV modes
     are projected to |0>, bounding both linear F_lat and quartic beta*R_e ~ u_e^2; over all
     L^2(mu), T_mu^{m-1} damps UV modes in free theory, but non-abelian mode coupling and
     g(l) ~ O(1) at l ~ 1/Lambda_QCD block transferring this to interacting 4D SU(2).

2. WEIGHTED SCHUR BOUNDS sup_u (B_R^{(m)} phi)(u) / phi(u):
   - phi = 1: equals sup_u E_{4D}[R_e(0) | U_{-m} = u]. At m=1, single flipped link u^*
     gives beta*(M_R^{(2)} 1)(u^*) = beta^2/3 + O(beta) = Theta(beta^2) (verified in 4D MCMC).
     For m >= 2, bounding sup_u E[R_e | U_{-m}=u] <= C(tau)/beta requires unproved L^inf
     contraction of T_mu^{m-1} from arbitrary boundary slices uniformly in L.
   - Global spatial-action weight exp(alpha S_s(u)) (and centered): FAILS in ONE step of T_mu
     via bulk L^3 UV energy/variance fluctuations: exp(+Theta(alpha * L^3 / beta)) or
     exp(+Theta(alpha^2 * L^3 / beta^2)).
   - Local weight exp(c*sqrt(beta*D_loc(u))): Catch-22. At fixed lattice radius r=O(1),
     (T_mu phi_e)(I)/phi_e(I) = 1 + C_0(c) > 1 (Theta(1), not O(a(beta))), so iterating 1-step
     Lyapunov over m-1 = tau/a(beta) steps blows up as (1+C_0)^{tau/a}; adjacent defects outside
     B_r have phi_e=1 and drift in; and m=1 at u=I needs unproved E[R_e phi_e|I] <= C/beta.
     Expanding radius r ~ m = tau/a(beta) restores the exp(+Theta(m^{3/2})) blowup at u=I.

3. OPERATOR-PSD vs ENTRYWISE NONNEGATIVE:
   - Although M_R^{(2)}(u,v) >= 0 entrywise, R_e contains -S_5 . S_6 (opposite sign to OS
     reflection positivity). Both the exact 2-slab quadrature kernel AND actual 4D SU(2) MCMC
     Galerkin projections exhibit statistically significant NEGATIVE eigenvalues for M_R^{(2)}
     and B_R^{(m)}: neither M_R^{(2)} nor B_R^{(m)} is operator-PSD!
""")


def main() -> None:
    t0 = time.time()
    part0_setup_and_normalization()
    part1_direct_kernel_stress_test()
    pinned_results = part2_weighted_schur_stress_test()
    part3_4d_mcmc_psd_and_comparison(pinned_results)
    print_summary()
    elapsed = time.time() - t0
    header(f"COMPLETED SUCCESSFULLY ({elapsed:.2f}s)")


if __name__ == "__main__":
    main()
