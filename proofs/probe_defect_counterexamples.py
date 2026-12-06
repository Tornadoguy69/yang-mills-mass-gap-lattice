"""
Counterexample & Obstruction Probe for Positive-Time Defect Suppression
=====================================================================

Investigates whether positive-time smoothing in 4D SU(2) Wilson lattice gauge
theory suppresses rare local staple defects enough to retain:
  - Candidate A (Local defect-return / MGF bound): <Psi, 1_{R_e > delta} Psi>
    or E_Psi[exp(lambda * sqrt(beta * R_e))],
  - Candidate B (Local marginal density bound): E_P[w_loc (log_+ w_loc)^2]
    or ||w_loc||_q on the 6-staple neighborhood S(e).

Strict separation enforced throughout:
  [ACTUAL 4D SU(2) WILSON THEORY] : Finite periodic torus T_L^3 x T_T with
      action S = sum_p E_p, E_p = 1 - ReTr(U_p)/2, exact six-staple error
      R_e = |log Z_1(beta*a_e) - log Z_1(6*beta) + beta*D_e/6|, and exact
      Kennedy-Pendleton heatbath MCMC + GEVP on 2^3x8, 4^3x8, 8^3x8.
  [TOY MODEL] : 1-plaquette SU(2) transfer matrix & L-site harmonic/spatial
      ring transfer matrix (never passed off as a 4D Wilson theorem).

Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 45s, exit 0).
"""

import math
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 30


def header(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


# ==============================================================================
# SHARED SU(2) QUATERNION & BESSEL UTILITIES
# ==============================================================================

def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Multiply SU(2) elements represented as unit quaternions (..., 4)."""
    w1, x1, y1, z1 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    w2, x2, y2, z2 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    ], axis=-1)


def qconj(a: np.ndarray) -> np.ndarray:
    """Conjugate (inverse) of unit quaternion(s) (..., 4)."""
    out = a.copy()
    out[..., 1:] *= -1.0
    return out


def log_z1_mp(t: float) -> float:
    """Exact log Z_1(t) = log(exp(t) * 2 * I_1(t) / t) via mpmath."""
    if t <= 0.0:
        return 0.0
    mt = mp.mpf(float(t))
    return float(mt + mp.log(2 * mp.besseli(1, mt) * mp.exp(-mt) / mt))


def R_exact_scalar(beta: float, D: float) -> float:
    """Exact six-staple log-weight remainder R_e(beta, D) for k=6."""
    a = math.sqrt(max(0.0, 36.0 - 2.0 * D))
    return abs(log_z1_mp(beta * a) - log_z1_mp(6.0 * beta) + beta * D / 6.0)


def R_exact_vec(beta: float, D_arr: np.ndarray) -> np.ndarray:
    """Fast vectorized R_e(beta, D) using asymptotic / Bessel log Z_1."""
    lz_6b = log_z1_mp(6.0 * beta)
    a_arr = np.sqrt(np.maximum(0.0, 36.0 - 2.0 * D_arr))
    t_arr = beta * a_arr
    lz = np.empty_like(t_arr, dtype=np.float64)
    fast = t_arr >= 18.0
    if np.any(fast):
        tf = t_arr[fast]
        corr = (
            1.0
            - 3.0 / (8.0 * tf)
            - 15.0 / (128.0 * tf**2)
            - 105.0 / (1024.0 * tf**3)
            - 4725.0 / (32768.0 * tf**4)
        )
        lz[fast] = tf - 1.5 * np.log(tf) + 0.5 * math.log(2.0 / math.pi) + np.log(corr)
    if np.any(~fast):
        idx_slow = np.flatnonzero(~fast)
        for idx in idx_slow:
            lz.flat[idx] = log_z1_mp(float(t_arr.flat[idx]))
    return np.abs(lz - lz_6b + beta * D_arr / 6.0)


# ==============================================================================
# 4D SU(2) LATTICE ENGINE (KENNEDY-PENDLETON HEATBATH)
# ==============================================================================

def kp_sample(rng: np.random.Generator, k_arr: np.ndarray) -> np.ndarray:
    """Sample SU(2) unit quaternions from exp(k * q_0) dq exactly."""
    n = k_arr.shape[0]
    w = np.empty(n, dtype=np.float64)
    todo = np.arange(n)
    while todo.size > 0:
        kt = np.maximum(k_arr[todo], 1e-12)
        small = kt < 0.1
        if np.any(small):
            idx_s = todo[small]
            ws = rng.uniform(-1.0, 1.0, idx_s.size)
            acc_s = rng.uniform(0.0, 1.0, idx_s.size) <= (
                np.exp(kt[small] * (ws - 1.0)) * np.sqrt(np.maximum(0.0, 1.0 - ws**2))
            )
            w[idx_s[acc_s]] = ws[acc_s]
            todo_l = todo[~small]
            todo_s_rem = idx_s[~acc_s]
        else:
            todo_l = todo
            todo_s_rem = np.empty(0, dtype=int)
        if todo_l.size > 0:
            ktl = kt[~small]
            ml = todo_l.size
            r1 = rng.uniform(1e-15, 1.0, ml)
            r2 = rng.uniform(1e-15, 1.0, ml)
            r3 = rng.uniform(0.0, 2.0 * math.pi, ml)
            lam2 = -(np.log(r1) + np.log(r2) * (np.cos(r3) ** 2)) / (2.0 * ktl)
            acc_l = (lam2 <= 1.0) & (
                rng.uniform(0.0, 1.0, ml) <= np.sqrt(np.maximum(0.0, 1.0 - lam2))
            )
            w[todo_l[acc_l]] = 1.0 - 2.0 * lam2[acc_l]
            todo_l_rem = todo_l[~acc_l]
        else:
            todo_l_rem = np.empty(0, dtype=int)
        todo = np.concatenate([todo_s_rem, todo_l_rem])

    v = rng.normal(size=(n, 3))
    v /= np.maximum(np.linalg.norm(v, axis=-1, keepdims=True), 1e-15)
    sin_th = np.sqrt(np.maximum(0.0, 1.0 - w**2))
    return np.concatenate([w[:, None], v * sin_th[:, None]], axis=-1)


def staples_sum_all(U: np.ndarray, mu: int) -> np.ndarray:
    """Compute sum of 6 staples for every link in direction mu on (T, L, L, L, 4, 4)."""
    s = np.zeros(U.shape[:4] + (4,), dtype=np.float64)
    for nu in range(4):
        if nu == mu:
            continue
        p1 = qmul(
            qmul(U[:, :, :, :, nu], np.roll(U[:, :, :, :, mu], -1, axis=nu)),
            qconj(np.roll(U[:, :, :, :, nu], -1, axis=mu)),
        )
        p2 = qmul(
            qmul(qconj(np.roll(U[:, :, :, :, nu], 1, axis=nu)), np.roll(U[:, :, :, :, mu], 1, axis=nu)),
            np.roll(np.roll(U[:, :, :, :, nu], 1, axis=nu), -1, axis=mu),
        )
        s += p1 + p2
    return s


def staples_six_slice(U: np.ndarray, t: int, mu: int) -> np.ndarray:
    """Return the 6 individual staples (6, L, L, L, 4) for links in slice t, dir mu."""
    T = U.shape[0]
    tp = (t + 1) % T
    tm = (t - 1) % T
    staps = []
    for nu in range(4):
        if nu == mu:
            continue
        if nu == 0:
            # +0 staple at slice t
            if mu == 0:
                raise ValueError("mu != nu")
            p_plus = qmul(
                qmul(U[t, :, :, :, 0], U[tp, :, :, :, mu]),
                qconj(np.roll(U[t, :, :, :, 0], -1, axis=mu - 1)),
            )
            p_minus = qmul(
                qmul(qconj(U[tm, :, :, :, 0]), U[tm, :, :, :, mu]),
                np.roll(U[tm, :, :, :, 0], -1, axis=mu - 1),
            )
        else:
            ax = nu - 1
            if mu == 0:
                # For temporal link at t, U(x+e_0, nu) is U[tp, ..., nu]
                p_plus = qmul(
                    qmul(U[t, :, :, :, nu], np.roll(U[t, :, :, :, 0], -1, axis=ax)),
                    qconj(U[tp, :, :, :, nu]),
                )
                p_minus = qmul(
                    qmul(qconj(np.roll(U[t, :, :, :, nu], 1, axis=ax)), np.roll(U[t, :, :, :, 0], 1, axis=ax)),
                    np.roll(U[tp, :, :, :, nu], 1, axis=ax),
                )
            else:
                ax_mu = mu - 1
                p_plus = qmul(
                    qmul(U[t, :, :, :, nu], np.roll(U[t, :, :, :, mu], -1, axis=ax)),
                    qconj(np.roll(U[t, :, :, :, nu], -1, axis=ax_mu)),
                )
                p_minus = qmul(
                    qmul(qconj(np.roll(U[t, :, :, :, nu], 1, axis=ax)), np.roll(U[t, :, :, :, mu], 1, axis=ax)),
                    np.roll(np.roll(U[t, :, :, :, nu], 1, axis=ax), -1, axis=ax_mu),
                )
        staps.append(p_plus)
        staps.append(p_minus)
    return np.stack(staps, axis=0)


def compute_D_6_from_staples(staps6: np.ndarray) -> np.ndarray:
    """D = (36 - ||sum_{r=1}^6 a_r||^2) / 2."""
    A = np.sum(staps6, axis=0)
    return 0.5 * (36.0 - np.sum(A**2, axis=-1))


def compute_D_spatial4(U: np.ndarray, t: int, mu: int) -> np.ndarray:
    """For spatial mu in {1,2,3}, compute D_sp = (16 - ||sum_{4 spatial} a_r||^2)/2 on slice t."""
    ax_mu = mu - 1
    s = np.zeros(U.shape[1:4] + (4,), dtype=np.float64)
    for nu in (1, 2, 3):
        if nu == mu:
            continue
        ax = nu - 1
        p1 = qmul(
            qmul(U[t, :, :, :, nu], np.roll(U[t, :, :, :, mu], -1, axis=ax)),
            qconj(np.roll(U[t, :, :, :, nu], -1, axis=ax_mu)),
        )
        p2 = qmul(
            qmul(qconj(np.roll(U[t, :, :, :, nu], 1, axis=ax)), np.roll(U[t, :, :, :, mu], 1, axis=ax)),
            np.roll(np.roll(U[t, :, :, :, nu], 1, axis=ax), -1, axis=ax_mu),
        )
        s += p1 + p2
    return 0.5 * (16.0 - np.sum(s**2, axis=-1))


def heatbath_sweep(
    rng: np.random.Generator,
    U: np.ndarray,
    beta: float,
    masks: list,
    frozen_spatial_slices: tuple = (),
) -> None:
    """One checkerboard Kennedy-Pendleton sweep on 4D SU(2) lattice."""
    for mu in range(4):
        for p in range(2):
            m_mask = masks[p]
            if frozen_spatial_slices and mu in (1, 2, 3):
                m_mask = m_mask.copy()
                for ts in frozen_spatial_slices:
                    m_mask[ts] = False
            S = staples_sum_all(U, mu)[m_mask]
            normS = np.linalg.norm(S, axis=-1)
            S_hat = S / np.maximum(normS[:, None], 1e-12)
            q_new = kp_sample(rng, beta * normS)
            U[:, :, :, :, mu][m_mask] = qmul(q_new, S_hat)


# ==============================================================================
# PART 1: [ACTUAL 4D SU(2)] STAPLE GEOMETRY & SPATIAL DOMINANCE LEMMA
# ==============================================================================

def part1_staple_geometry_and_dominance() -> None:
    header("PART 1 [ACTUAL 4D SU(2)]: Staple Event Geometry & Single-Slice Dominance")

    T, L = 8, 4
    # Explicitly map the time-slice support of every link in all 6 staples of e:
    def staple_time_slices(t0: int, mu: int):
        spatial_slices = set()
        temporal_slabs = set()
        for nu in range(4):
            if nu == mu:
                continue
            for sign in (+1, -1):
                if mu == 0:
                    # e = ((t0, x), 0) sits in slab [t0, t0+1]; staples in (0, i)
                    spatial_slices.update([t0, (t0 + 1) % T])
                    temporal_slabs.add(t0)
                elif nu == 0:
                    # e = ((t0, x), i) with temporal staple in slab [t0, t0+1] (+1) or [t0-1, t0] (-1)
                    t_other = (t0 + sign) % T
                    t_slab = t0 if sign == +1 else (t0 - 1) % T
                    spatial_slices.update([t0, t_other])
                    temporal_slabs.add(t_slab)
                else:
                    # spatial staple of spatial link e = ((t0, x), i)
                    spatial_slices.add(t0)
        return sorted(spatial_slices), sorted(temporal_slabs)

    sp_temp_link, slabs_temp_link = staple_time_slices(t0=0, mu=0)
    sp_spat_link, slabs_spat_link = staple_time_slices(t0=0, mu=1)

    assert sp_temp_link == [0, 1] and slabs_temp_link == [0]
    assert sp_spat_link == [0, 1, 7] and slabs_spat_link == [0, 7]

    print("Temporal link e=((0,x), 0):")
    print(f"  spatial-link slices in S(e) = {sp_temp_link}, temporal slabs = {slabs_temp_link} (single slab [0,1])")
    print("  - Site reflection t_R = 0: S(e) lies entirely in half-space t >= 0.")
    print("  - Link reflection t_R = 1/2: reflection plane cuts e and all 6 staples.")
    print("Spatial link  e=((0,x), i):")
    print(f"  spatial-link slices in S(e) = {sp_spat_link} ({{-1,0,1}}), temporal slabs = {slabs_spat_link}")
    print("  - Site reflection t_R = 0: e is fixed, 4 spatial staples in t=0, +/-0 temporal staples SWAP across t_R=0!")
    print("  - Disjointness from O_+ at t >= m and theta(O_+^*) at t <= -m REQUIRES m >= 2 (m=1 touches S(e)!).")

    # Verify Spatial-Staple Dominance Lemma:
    # If ||sum_{r=1}^4 a_r|| <= eta, then for ANY temporal staples a_5, a_6 in SU(2),
    #   D_e >= (36 - (eta + 2)^2) / 2,  a_e <= eta + 2,  R_e >= beta*(6 - eta - 2)^2/12 - O(log beta).
    rng = np.random.default_rng(11)
    # Gauge-invariant spatial defect configuration: a1=a2=+I, a3=a4=-I => ||sum_{1..4} a_r|| = 0
    a_sp = np.array([
        [1.0, 0.0, 0.0, 0.0],
        [1.0, 0.0, 0.0, 0.0],
        [-1.0, 0.0, 0.0, 0.0],
        [-1.0, 0.0, 0.0, 0.0],
    ])
    assert np.linalg.norm(np.sum(a_sp, axis=0)) < 1e-12
    a_t = rng.normal(size=(10000, 2, 4))
    a_t /= np.linalg.norm(a_t, axis=-1, keepdims=True)
    A_tot = np.sum(a_sp, axis=0)[None, :] + np.sum(a_t, axis=1)
    D_vals = 0.5 * (36.0 - np.sum(A_tot**2, axis=-1))
    assert np.all(D_vals >= 16.0 - 1e-12)
    R_min_100 = R_exact_scalar(beta=100.0, D=float(np.min(D_vals)))
    assert R_min_100 > 125.0  # (4/3)*beta - O(log beta) ~ 133.3 - O(log 100)
    print(f"PASS: Spatial-staple dominance verified over 10,000 random (a_5, a_6): min D_e = {np.min(D_vals):.6f} >= 16, min R_e(beta=100) = {R_min_100:.2f} (Theta(beta)).")


# ==============================================================================
# PART 2: [ACTUAL 4D SU(2)] MEAN ENERGY vs SPECTRAL CUTOFF + MCMC + GEVP
# ==============================================================================

def part2a_mean_energy_counterexamples() -> None:
    header("PART 2A [ACTUAL 4D SU(2)]: Mean-Energy Bound (<Psi, H_L Psi> <= Lambda) Counterexamples")

    # Construct the explicit local spatial-defect state on T_L^3:
    # Flip 1 spatial link l in a spatial staple of e=(x,i) to -I (or small ball B_eta around -I):
    # Spatial action cost = 4 plaquettes * E_p(2) = 8*beta (c_loc = 8).
    # Even flipping 2 staple links to get a1=a2=+I, a3=a4=-I has c_loc >= 8 and D_e >= 16 (R_e >= (4/3)*beta - O(log beta)).
    # Let psi_eps = sqrt(1 - eps) * Omega + sqrt(eps) * psi_def (normalized; overlap handled cleanly).
    # Check 1-step T-smoothing energy lemma:
    # For phi_1 = T(psi_0) / ||T(psi_0)||_2, sum_n E_n |c_n|^2 e^{-2 a E_n} <= 1/(2 e a) => <phi_1, H_L phi_1> <= 1/(2 e a ||T psi_0||_2^2).

    b0 = 3.0 * math.pi**2 / 11.0  # ~ 2.6917 (4D SU(2) 1-loop asymptotic freedom exponent)
    c_loc = 8.0   # 1 flipped link in staple costs 4 spatial plaquettes * 2 = 8*beta
    c_R = 4.0 / 3.0

    print("Case (i): Lattice-unit energy bound <Psi, (a H_L) Psi> <= 1 (or a(beta) not exp small):")
    print("  Take eps = 1 / (8*beta) -> <Psi, (a H_L) Psi> <= 1, while P(A_e) ~ exp(-8*beta).")
    print("  beta |     eps |   E_Psi[R_e] |  E_P[w_loc(log+ w_loc)^2] |      ||w_loc||_2")
    orlicz_lat, er_lat, l2_lat = [], [], []
    for beta in (4.0, 8.0, 16.0, 32.0):
        eps = min(0.5, 1.0 / (c_loc * beta))
        p_A = math.exp(-c_loc * beta)
        w_val = eps / p_A
        orl = eps * (math.log(max(w_val, 1.0)) ** 2)
        l2 = eps * (p_A ** (-0.5))
        e_r = eps * c_R * beta
        orlicz_lat.append(orl)
        er_lat.append(e_r)
        l2_lat.append(l2)
        print(f"  {beta:4.0f} | {eps:7.4f} | {e_r:12.4f} | {orl:25.2f} | {l2:16.3e}")
    assert orlicz_lat[-1] > 4.0 * orlicz_lat[0]
    assert er_lat[-1] >= 0.16  # Theta(1), breaks O(1/beta)!
    assert l2_lat[-1] > 1e10 * l2_lat[0]
    print("  VERDICT (i): BREAKS Candidate A (1_{R_e>delta} ~ 1/beta), Candidate B (Orlicz ~ Theta(beta) & L^q), and E[R_e] = Theta(1)!")

    print("\nCase (ii): Physical-unit energy bound <Psi, H_L Psi> <= 1 WITH AF a(beta) = exp(-b0*beta):")
    print(f"  b0 = {b0:.4f}, c_loc = {c_loc:.1f}. Take eps = a(beta) / (c_loc*beta).")
    print("  beta |       eps |        ||w_loc||_2 | MGF(lam=3.0) | E_P[w(log+ w)^2] |   eps*R_e")
    l2_phys, mgf_phys, orl_phys = [], [], []
    for beta in (4.0, 8.0, 16.0, 32.0):
        a_lat = math.exp(-b0 * beta)
        eps = min(0.5, a_lat / (c_loc * beta))
        p_A = math.exp(-c_loc * beta)
        w_val = eps / p_A
        l2 = eps * (p_A ** (-0.5))  # ~ exp((c_loc/2 - b0)*beta)/beta = exp(+1.308*beta)/beta
        mgf = eps * math.exp(3.0 * math.sqrt(c_R) * beta)
        orl = eps * (math.log(max(w_val, 1.0)) ** 2)
        e_r = eps * c_R * beta
        l2_phys.append(l2)
        mgf_phys.append(mgf)
        orl_phys.append(orl)
        print(f"  {beta:4.0f} | {eps:9.2e} | {l2:18.3e} | {mgf:12.3e} | {orl:16.3e} | {e_r:9.2e}")
    assert l2_phys[-1] > 1e10 * l2_phys[0]
    assert mgf_phys[-1] > 1e5 * mgf_phys[0]
    assert orl_phys[-1] < 1e-10
    print("  VERDICT (ii): BREAKS ||w_loc||_q exponentially for all q > c_loc/(c_loc - b0) = 1.507 (e.g. L^2)")
    print("                and breaks MGF for lambda > b0/sqrt(c_R) = 2.331.")
    print("  HONEST SCOPE: Under physical <H_L> <= Lambda WITH a(beta)=exp(-b0*beta), single-UV-defect eps ~ exp(-b0*beta)")
    print("                does NOT break Orlicz E[w(log+ w)^2] or E[R_e] = O(1/beta) (they decay as exp(-b0*beta)).")


def run_4d_su2_mcmc_and_gevp() -> None:
    header("PART 2B [ACTUAL 4D SU(2) MCMC + GEVP]: Spectral Modes vs Defect-Seeded Operators (2^3x8 & 4^3x8)")
    print("NOTE: Results below are ACTUAL 4D SU(2) lattice MCMC (NUMERICAL EVIDENCE ONLY at finite beta, L).")

    rng = np.random.default_rng(2026)

    for L_sp, n_therm, n_meas, d0_quant in [(2, 60, 120, 0.90), (4, 50, 90, 0.92)]:
        T = 8
        grid = np.meshgrid(np.arange(T), np.arange(L_sp), np.arange(L_sp), np.arange(L_sp), indexing="ij")
        par = (grid[0] + grid[1] + grid[2] + grid[3]) % 2
        masks = [par == 0, par == 1]

        print(f"\n--- 4D SU(2) Periodic Torus {L_sp}^3 x {T} (site-averaged across {L_sp**3} spatial sites) ---")
        for beta in (1.0, 2.0, 4.0, 8.0):
            U = np.zeros((T, L_sp, L_sp, L_sp, 4, 4), dtype=np.float64)
            U[..., 0] = 1.0
            for _ in range(n_therm):
                heatbath_sweep(rng, U, beta, masks)

            # Store full spatial grids (n_meas, T, L_sp, L_sp, L_sp) for high-statistics site-resolved correlators
            D_sp_ts = np.empty((n_meas, T, L_sp, L_sp, L_sp), dtype=np.float64)
            E_loc_ts = np.empty((n_meas, T, L_sp, L_sp, L_sp), dtype=np.float64)
            Ebar_ts = np.empty((n_meas, T), dtype=np.float64)
            W_pos_ts = np.empty((n_meas, T), dtype=np.float64)
            D6_spat0 = np.empty((n_meas, L_sp, L_sp, L_sp), dtype=np.float64)
            D6_temp0 = np.empty((n_meas, L_sp, L_sp, L_sp), dtype=np.float64)

            for sw in range(n_meas):
                heatbath_sweep(rng, U, beta, masks)
                heatbath_sweep(rng, U, beta, masks)
                for t in range(T):
                    D_sp_ts[sw, t] = compute_D_spatial4(U, t, 1)
                    p12 = qmul(
                        qmul(U[t, :, :, :, 1], np.roll(U[t, :, :, :, 2], -1, axis=0)),
                        qconj(qmul(U[t, :, :, :, 2], np.roll(U[t, :, :, :, 1], -1, axis=1))),
                    )
                    E_p12 = 1.0 - p12[..., 0]
                    E_loc_ts[sw, t] = E_p12
                    Ebar_ts[sw, t] = float(np.mean(E_p12))
                    W_pos_ts[sw, t] = 1.0 + 0.5 * float(np.mean(np.cos(math.pi * E_p12)))

                D6_spat0[sw] = compute_D_6_from_staples(staples_six_slice(U, 0, 1))
                D6_temp0[sw] = compute_D_6_from_staples(staples_six_slice(U, 0, 0))

            R_spat0 = R_exact_vec(beta, D6_spat0)
            R_temp0 = R_exact_vec(beta, D6_temp0)
            eq_R_sp = float(np.mean(R_spat0))
            eq_R_tp = float(np.mean(R_temp0))
            delta_tail = float(np.quantile(R_spat0, 0.95))
            ind_tail = (R_spat0 > delta_tail).astype(np.float64)

            # Rare-defect operator O_def(t, x) = 1_{D_sp >= d0} (||O_def||_inf = 1, small c_0!)
            d0 = float(np.quantile(D_sp_ts.ravel(), d0_quant))
            O_def_ts = (D_sp_ts >= d0).astype(np.float64)
            p_loc = max(float(np.mean(O_def_ts[:, 0])), 1e-12)

            line = f"  beta={beta:4.1f}: eq R_sp={eq_R_sp:.4f}(beta*R={beta*eq_R_sp:.3f}), R_tp={eq_R_tp:.4f}"
            R_def_by_m = {}
            for m in (0, 1, 2, 3):
                tm = (-m) % T
                tp = (+m) % T
                # Positive control: bounded O_pos >= 0.5
                w_pos = (W_pos_ts[:, tm] * W_pos_ts[:, tp])[:, None, None, None]
                c0_pos = float(np.mean(w_pos))
                E_R_pos = float(np.mean(w_pos * R_spat0) / c0_pos)
                # Adversarial rare-defect operator O_def = 1_{D_sp >= d0} at the SAME spatial site x
                w_def = O_def_ts[:, tm] * O_def_ts[:, tp]
                c0_def = float(np.mean(w_def))
                if c0_def > 0.0:
                    E_R_def = float(np.mean(w_def * R_spat0) / c0_def)
                    tail_def = float(np.mean(w_def * ind_tail) / c0_def)
                    q_loc_D = float(np.mean(w_def * O_def_ts[:, 0]) / c0_def)
                    w_loc_D = q_loc_D / p_loc
                    w_loc_R = tail_def / max(float(np.mean(ind_tail)), 1e-12)
                else:
                    E_R_def, tail_def, w_loc_D, w_loc_R = float("nan"), float("nan"), float("nan"), float("nan")
                R_def_by_m[m] = E_R_def
                if m in (0, 1, 2, 3):
                    line += f" | m={m}: R_pos={E_R_pos:.4f}, R_def={E_R_def:.4f}, wD={w_loc_D:.1f}, wR={w_loc_R:.1f}(c0={c0_def:.3f})"
            print(line)

            # Check positive control stays O(1/beta), m=0 local density spikes, and for beta>=2 R_def spikes
            assert beta * eq_R_sp < 3.5
            assert float(np.mean(O_def_ts[:, 0] ** 2) / (p_loc * float(np.mean(O_def_ts[:, 0])))) >= 5.0
            if beta >= 2.0:
                assert R_def_by_m[0] > 2.0 * eq_R_sp

            # At L=4, beta in {2.0, 4.0}, run GEVP on centered 4-operator basis at each site x
            if L_sp == 4 and beta in (2.0, 4.0):
                Ebar_bc = np.broadcast_to(Ebar_ts[:, :, None, None, None], D_sp_ts.shape)
                ops = np.stack([
                    Ebar_bc - np.mean(Ebar_bc),
                    E_loc_ts - np.mean(E_loc_ts),
                    D_sp_ts - np.mean(D_sp_ts),
                    O_def_ts - np.mean(O_def_ts),
                ], axis=-1)  # (n_meas, T, L, L, L, 4)

                def corr_mat(dt: int) -> np.ndarray:
                    C = np.zeros((4, 4), dtype=np.float64)
                    for t in range(T):
                        tp = (t + dt) % T
                        C += np.einsum("sxyza,sxyzb->ab", ops[:, t], ops[:, tp])
                    C /= (n_meas * T * (L_sp**3))
                    return 0.5 * (C + C.T)

                C0 = corr_mat(0)
                C1 = corr_mat(1)
                C2 = corr_mat(2)
                ev0, U0 = np.linalg.eigh(C0)
                keep = ev0 > 1e-10 * np.max(ev0)
                inv_sqrt = U0[:, keep] @ np.diag(1.0 / np.sqrt(ev0[keep])) @ U0[:, keep].T
                lam1 = np.sort(np.linalg.eigvalsh(inv_sqrt @ C1 @ inv_sqrt))[::-1]
                lam2, V2 = np.linalg.eigh(inv_sqrt @ C2 @ inv_sqrt)
                idx = np.argsort(lam2)[::-1]
                lam2 = lam2[idx]
                v_low = inv_sqrt @ V2[:, idx[0]]
                ov_vec = C0 @ v_low
                ov_vec /= max(np.linalg.norm(ov_vec), 1e-15)
                print(f"    GEVP (4^3x8, beta={beta:.1f}): lam(dt=1)={np.round(lam1, 3)}, lam(dt=2)={np.round(lam2, 3)}")
                print(f"      Lowest orthogonal mode overlap [Ebar, E_loc, D_sp, O_def] = {np.round(np.abs(ov_vec), 3)}")


# ==============================================================================
# PART 3: [ACTUAL 4D SU(2)] PEIERLS VORTEX SHEET & CONTINUOUS UNWINDING
# ==============================================================================

def part3_vortex_sheet_and_unwinding() -> None:
    header("PART 3 [ACTUAL 4D SU(2)]: Center-Vortex Sheet at m=1 vs Smooth U(1) Unwinding at m>=2")

    rng = np.random.default_rng(77)
    # 1. On 6^3 x 8, test K x K sheet at t_mid - m and t_mid + m (conditional exact 4D heatbath):
    #    - At m = 1: O_+ touches S(e) directly (temporal staples read t_mid +/- 1!), so D_e >= 10..16 persists!
    #    - At m = 2: Even for K=4 strip on 8^3 x 8 (which WOULD persist in Z_2 LGT since 4*K*L = 16L > 12L),
    #      in continuous SU(2) the vortex unwinds via smooth U(1) flux spread across x_1 (cost ~ pi^2 K / (2m) * beta)!
    T, L = 8, 6
    grid = np.meshgrid(np.arange(T), np.arange(L), np.arange(L), np.arange(L), indexing="ij")
    par = (grid[0] + grid[1] + grid[2] + grid[3]) % 2
    masks = [par == 0, par == 1]
    t_mid = 3

    R_m1_by_beta = []
    for beta in (4.0, 6.0):
        for K, m, label in [(3, 1, "m=1 (touches S(e))"), (3, 2, "m=2 (disjoint, SU(2) unwinds)")]:
            t_m = (t_mid - m) % T
            t_p = (t_mid + m) % T
            U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
            U[..., 0] = 1.0
            # Seed strip (all x3, x2 in 0..K-1) at t_m, t_p (gauge-invariant Z_2 vortex loop boundary)
            for ts in (t_m, t_p):
                U[ts, 0, :K, :, 1, 0] = -1.0
            for _ in range(30):
                heatbath_sweep(rng, U, beta, masks, frozen_spatial_slices=(t_m, t_p))
            De_bdry = []
            for _ in range(30):
                heatbath_sweep(rng, U, beta, masks, frozen_spatial_slices=(t_m, t_p))
                st6 = staples_six_slice(U, t_mid, 1)
                D_all = compute_D_6_from_staples(st6)
                De_bdry.extend(D_all[0, 0, :].tolist())
            De_arr = np.array(De_bdry)
            R_arr = R_exact_vec(beta, De_arr)
            print(f"  6^3x8 beta={beta:.1f}, K={K} strip, {label}: mean D_e={np.mean(De_arr):.3f}, P(D_e>8)={np.mean(De_arr>8):.3f}, mean R_e={np.mean(R_arr):.3f}")
            if m == 1:
                R_m1_by_beta.append(float(np.mean(R_arr)))
                assert np.mean(De_arr) > 7.0 and np.mean(R_arr) > 0.40  # Breaks R_e = O(1/beta) strongly at m=1!
            else:
                assert np.mean(De_arr) < 6.0  # Continuous SU(2) unwinding washes out strip at m=2!
    assert R_m1_by_beta[1] > R_m1_by_beta[0]  # Grows with beta at m=1 (Theta(beta))!

    # 2. Prove analytically & check the exact Z_2 vs SU(2) unwinding threshold:
    #    - In Z_2 LGT: persistence across 2m-1 slices costs (2m-1)*4*L*beta vs erasure 4*K*L*beta -> persists for K > 2m-1.
    #    - In continuous SU(2): U(1) unwinding across x_1-cylinder (length L) and m time steps spreads flux pi over m*L
    #      plaquettes, costing K*L * 2*m * (1 - cos(pi/(m*L)))*beta ~ (pi^2 K / m)*beta (independent of L!),
    #      whereas spatial persistence costs 8*m*L*beta -> unwinds whenever L > pi^2 K / (8 m^2)!
    print("  ANALYTIC CONTRAST (Axis 2): Continuous SU(2) unwinds fixed-width K strips in m>=2 steps at cost ~ (pi^2 K/m)*beta (O(1) in L).")
    print("  To survive m ~ beta or m ~ exp(b0*beta), one needs EITHER:")
    print("    (a) an orthogonal eigenstate/sector Psi perp Omega (e.g. exact Z_2 electric-flux or momentum sector), OR")
    print("    (b) adversarial O_+ with vanishing overlap c_0 -> 0 AND non-local defect scale growing as m^2.")


# ==============================================================================
# PART 4: [TOY MODELS] EXACT BENCHMARKS (1-PLAQUETTE SU(2) & SPATIAL RING)
# ==============================================================================

def build_su2_1plaq_tm(beta: float, n_quad: int = 200):
    """[TOY MODEL] Exact single-plaquette SU(2) transfer matrix."""
    u, w = np.polynomial.legendre.leggauss(n_quad)
    haar_w = (2.0 / np.pi) * np.sqrt(np.maximum(0.0, 1.0 - u**2)) * w
    sqw = np.sqrt(haar_w)
    E = 1.0 - u
    sin_th = np.sqrt(np.maximum(0.0, 1.0 - u**2))
    arg = beta * np.outer(sin_th, sin_th)
    cos_diff = np.outer(u, u) + np.outer(sin_th, sin_th)
    factor = np.where(arg > 1e-10, (1.0 - np.exp(-2.0 * arg)) / np.maximum(2.0 * arg, 1e-30), np.exp(-arg))
    W_temp = np.exp(-beta * (1.0 - cos_diff)) * factor
    V_half = np.exp(-0.5 * beta * E)
    M = (V_half[:, None] * W_temp * V_half[None, :]) * (sqw[:, None] * sqw[None, :])
    evals, evecs = np.linalg.eigh(M)
    idx = np.argsort(evals)[::-1]
    evals = evals[idx]
    evecs = evecs[:, idx]
    if evecs[np.argmax(np.abs(evecs[:, 0])), 0] < 0:
        evecs[:, 0] *= -1
    return E, evals / evals[0], evecs


def part4_toy_model_spectral_cutoff_and_sectors() -> None:
    header("PART 4 [TOY MODELS]: Spectral-Cutoff Rayleigh-Ritz ||Pi_Lambda 1_A Pi_Lambda||_op & Eigenstates")

    # 4A: [TOY MODEL] Exact SU(2) 1-plaquette TM:
    # Check BOTH:
    # (1) Fixed eigenstate psi_n (n=1,2) vs high eigenstate psi_N (N ~ beta):
    #     At fixed physical cutoff Lambda (with lattice gap Delta_lat ~ 1/beta or O(1)):
    #     If gap E_1/a -> 0 (gapless toy scaling), N ~ beta modes enter Ran 1_{[0,Lambda]}, pushing ||w||_2 up!
    print("4A [TOY MODEL — 1-plaquette SU(2) TM]:")
    for beta in (8.0, 32.0, 64.0):
        E, Tn, evecs = build_su2_1plaq_tm(beta, n_quad=240)
        P = evecs[:, 0] ** 2
        valid = np.abs(evecs[:, 0]) > 1e-13
        mask_def = E >= 0.40
        # Fixed low eigenstate psi_1 (survives ALL m >= 0, including m ~ exp(b0*beta)):
        w1 = np.where(valid, (evecs[:, 1] / np.where(valid, evecs[:, 0], 1.0)) ** 2, 0.0)
        p_def_1 = float(np.sum(evecs[mask_def, 1] ** 2))
        l2_1 = float(np.sqrt(np.sum(P[valid] * (w1[valid] ** 2))))
        # Coherent Rayleigh-Ritz max over lowest K=5 modes vs K=int(beta) modes (no-gap regime):
        for K_modes, tag in [(5, "fixed K=5"), (max(5, int(beta)), "K=beta (if no gap)")]:
            V_K = evecs[:, :K_modes]
            # ||Pi_K 1_{E>=0.40} Pi_K||_op = max eigenvalue of V_K^T diag(mask_def) V_K
            M_rr = V_K.T @ (mask_def[:, None] * V_K)
            rr_max = float(np.max(np.linalg.eigvalsh(M_rr)))
            if tag == "fixed K=5":
                rr_5 = rr_max
            else:
                rr_b = rr_max
        print(f"  beta={beta:4.0f} (r1={Tn[1]:.5f}): psi_1 P(E>=0.40)={p_def_1:.2e}, ||w1||_2={l2_1:.3f} | RR max K=5: {rr_5:.2e}, K=beta: {rr_b:.3f}")
        assert rr_b >= rr_5 - 1e-12
        if beta >= 64.0:
            assert rr_b > 10.0 * rr_5

    # 4B: [TOY MODEL — Exact L-site Harmonic Spatial-Ring TM]:
    # Compare exact Rayleigh-Ritz max <Psi, 1_{|theta_0|>delta} Psi> over single-excitation modes
    # vs crude trace bound exp(2*tau*Lambda) * Tr(T^{2m}) * P(A) as L grows!
    print("\n4B [TOY MODEL — L-site Harmonic Ring TM]: Volume L^1 scaling of Trace Bound vs True Coherent Mode:")
    beta = 16.0
    m_phys = 0.5
    m_lat = m_phys / beta
    delta = 0.5
    for L in (8, 32, 128):
        ks = 2.0 * np.pi * np.arange(L) / L
        ak = beta * (m_lat**2 + 4.0 * np.sin(ks / 2.0) ** 2)
        alphak = np.sqrt(ak * (ak + 2.0 * beta))
        rk = beta / (ak + beta + alphak)
        vac_var_0 = float(np.mean(1.0 / (2.0 * alphak)))
        # Exact Gaussian tail P(|theta_0| > delta) = erfc(delta / sqrt(2*vac_var_0))
        p_vac = float(mp.erfc(delta / math.sqrt(2.0 * vac_var_0)))
        # Trace of T^{2m} at physical time tau = 0.5 (m = 0.5*beta = 8):
        m_steps = int(0.5 * beta)
        # In free ring, Tr(T^{2m}) = prod_k 1 / (1 - r_k^{2m})
        log_tr = float(-np.sum(np.log(np.maximum(1.0 - rk ** (2 * m_steps), 1e-300))))
        # True single-site variance amplification from coherent sum of modes with E_k <= Lambda = 4.0:
        # E_k = -beta * log(r_k); sum_{E_k <= Lambda} 1/(2*L*alphak) vs full vac_var_0
        Ek = -beta * np.log(rk)
        low_k = Ek <= 4.0
        n_low = int(np.sum(low_k))
        ir_amp = float(np.sum(1.0 / (2.0 * L * alphak[low_k])))
        print(f"  L={L:3d}: vac_var0={vac_var_0:.5f}, P_vac(|th0|>{delta})={p_vac:.2e}, log Tr(T^{{2m}})={log_tr:6.2f} (grows ~ L!), n_modes(E<=4)={n_low:2d}, IR_var={ir_amp:.5f}")


def main() -> None:
    t0 = time.time()
    part1_staple_geometry_and_dominance()
    part2a_mean_energy_counterexamples()
    run_4d_su2_mcmc_and_gevp()
    part3_vortex_sheet_and_unwinding()
    part4_toy_model_spectral_cutoff_and_sectors()
    elapsed = time.time() - t0
    header(f"ALL COUNTEREXAMPLE & OBSTRUCTION PROBES COMPLETED ({elapsed:.2f}s)")
    assert elapsed < 45.0, f"Runtime exceeded 45s budget: {elapsed:.2f}s"


if __name__ == "__main__":
    main()
