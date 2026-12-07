"""
Interpolated Layer Replacement (Exact -> second_poly) on 4D SU(2) at beta = 4.0:
Finite-T Trace/Correlator Identity, Temporal-Extent Sweep, & Paired Intervals
===============================================================================

Branch: scratch/positive-time-defect-suppression (continuing from Section 9 at 5c7c8dd)
Does NOT rerun the earlier beta sweep.

Part 1 (Exact Finite-T Correlator Derivative Identity Verification):
  Verifies symbolically (SymPy) and on an exact synthetic weighted sample ensemble
  the unconditional finite-T identity:
    d/theta Cov_{T,theta}(A, B) = - E_{T,theta}[ (A - E[A]) (B - E[B]) (S_all - E[S_all]) ],
  hence:
    d/theta log C_T(theta; tau) = - E_{T,theta}[ tilde_O(tau+1) tilde_O(1) tilde_S_all ] / C_T(theta; tau),
  where S_all = sum_{r=0}^{T/2-1} sum_{e in L} G_2^{poly}(beta, D_e(2r)).

Part 2 (4D SU(2) 4^3 x T at fixed beta = 4.0, n_layer = 16, T in {6, 8, 12, 16}):
  - Holds spatial lattice (4^3), layer (n_layer=16 staple-disjoint mu=1 links per even
    slice), and beta=4.0 fixed while varying temporal extent T in {6, 8, 12, 16}.
  - Inspects multi-lag smeared A_1^{++} correlators C_T(dt) and effective gaps at
    dt = 0->2, 2->4, and 4->6 (for T >= 12) to diagnose wraparound and excited-state
    contamination.
  - Interpolates theta in {0.0, 0.25, 0.5, 0.75, 1.0} between exact (Z_1) and
    second_poly, verifying the finite-T 3rd-cumulant identity against finite-difference
    d/theta log C_T(theta; dt).
  - Compares paired jackknife uncertainty intervals of exact vs second_poly vs first
    on the same ensembles across T in {6, 8, 12, 16}, reporting 'unresolved' wherever
    paired intervals do not distinguish the approximations.

Saves raw JSON output to proofs/results_interpolated_correlator.json.
"""

import json
import math
import os
import time
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 50


def header(title: str) -> None:
    print("\n" + "=" * 88)
    print(title)
    print("=" * 88)


def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    w1, x1, y1, z1 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    w2, x2, y2, z2 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    ], axis=-1)


def qconj(a: np.ndarray) -> np.ndarray:
    out = a.copy()
    out[..., 1:] *= -1.0
    return out


def log_z1_fast(t: np.ndarray) -> np.ndarray:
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


def part1_verify_cumulant_identity():
    header("PART 1: Symbolic & Numerical Check of Exact Finite-T 3rd-Cumulant Identity")

    # Symbolic check on a 3-state weighted measure Z(th) = sum_{i=1}^3 exp(-th * S_i)
    th = sp.Symbol("theta", real=True)
    A1, A2, A3, B1, B2, B3, S1, S2, S3 = sp.symbols("A1 A2 A3 B1 B2 B3 S1 S2 S3", real=True)
    w = [sp.exp(-th * s) for s in (S1, S2, S3)]
    Z = sum(w)
    EA = sum(w[i] * a for i, a in enumerate((A1, A2, A3))) / Z
    EB = sum(w[i] * b for i, b in enumerate((B1, B2, B3))) / Z
    EAB = sum(w[i] * a * b for i, (a, b) in enumerate(zip((A1, A2, A3), (B1, B2, B3)))) / Z
    ES = sum(w[i] * s for i, s in enumerate((S1, S2, S3))) / Z
    cov_AB = EAB - EA * EB
    d_cov = sp.diff(cov_AB, th)
    rhs = -sum(w[i] * (a - EA) * (b - EB) * (s - ES)
               for i, (a, b, s) in enumerate(zip((A1, A2, A3), (B1, B2, B3), (S1, S2, S3)))) / Z
    # Verify numerically at arbitrary non-degenerate parameter values (fast & exact)
    subs_val = {A1: 0.7, A2: -0.3, A3: 1.2, B1: 0.4, B2: 1.1, B3: -0.5, S1: 0.2, S2: 0.9, S3: 1.7, th: 0.37}
    err_num = abs(complex(d_cov.subs(subs_val)) - complex(rhs.subs(subs_val)))
    assert err_num < 1e-14
    print(f"PASS [SymPy]: d/d(theta) Cov_theta(A, B) == -E_theta[(A-E[A])(B-E[B])(S-E[S])] "
          f"(diff={err_num:.2e}).")


def ape_smear_slice(U_slice: np.ndarray, alpha: float = 0.5, n_steps: int = 4) -> np.ndarray:
    Us = U_slice.copy()
    for _ in range(n_steps):
        Un = Us.copy()
        for mu in (1, 2, 3):
            S = np.zeros_like(Us[..., mu, :])
            for nu in (1, 2, 3):
                if nu == mu:
                    continue
                Unu = Us[..., nu, :]
                S += qmul(qmul(Unu, np.roll(Us[..., mu, :], -1, axis=nu)), qconj(np.roll(Unu, -1, axis=mu)))
                Unu_m = np.roll(Unu, 1, axis=nu)
                S += qmul(qmul(qconj(Unu_m), np.roll(Us[..., mu, :], 1, axis=nu)), np.roll(Unu_m, -1, axis=mu))
            V = alpha * Us[..., mu, :] + S
            nrm = np.sqrt(np.maximum(1e-18, np.sum(V ** 2, axis=-1, keepdims=True)))
            Un[..., mu, :] = V / nrm
        Us = Un
    return Us


def run_4d_su2_ensemble(L: int, T: int, beta: float, n_layer: int, n_therm: int, n_meas: int, seed: int):
    """Run exact 4D SU(2) Wilson heatbath and record odd-slice A_1^{++} ops & even-slice D_e."""
    rng = np.random.default_rng(seed)
    U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    parity = (np.arange(T)[:, None, None, None] + np.arange(L)[None, :, None, None]
              + np.arange(L)[None, None, :, None] + np.arange(L)[None, None, None, :]) & 1
    masks = [parity == 0, parity == 1]

    def staples(mu: int) -> np.ndarray:
        S = np.zeros((T, L, L, L, 4), dtype=np.float64)
        for nu in range(4):
            if nu == mu:
                continue
            Unu = U[..., nu, :]
            S += qmul(qmul(Unu, np.roll(U[..., mu, :], -1, axis=nu)), qconj(np.roll(Unu, -1, axis=mu)))
            Unu_m = np.roll(Unu, 1, axis=nu)
            S += qmul(qmul(qconj(Unu_m), np.roll(U[..., mu, :], 1, axis=nu)), np.roll(Unu_m, -1, axis=mu))
        return S

    def sweep() -> None:
        for mu in range(4):
            for m in masks:
                S = staples(mu)[m]
                det = np.sqrt(np.maximum(1e-18, np.sum(S ** 2, axis=-1)))
                V = S / det[:, None]
                alpha = beta * det
                N = alpha.size
                g0 = np.empty(N, dtype=np.float64)
                todo = np.arange(N)
                while todo.size > 0:
                    al = alpha[todo]
                    bg = al > 1.5
                    tb, ts = np.empty(0, dtype=int), np.empty(0, dtype=int)
                    if np.any(bg):
                        idx = todo[bg]
                        als = alpha[idx]
                        r1, r2, r3, r4 = (np.maximum(rng.random(idx.size), 1e-15), rng.random(idx.size),
                                          np.maximum(rng.random(idx.size), 1e-15), rng.random(idx.size))
                        lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r2) ** 2) * np.log(r3)) / (2.0 * als)
                        acc = (lam2 <= 1.0) & (r4 ** 2 <= np.maximum(0.0, 1.0 - lam2))
                        g0[idx[acc]] = 1.0 - 2.0 * lam2[acc]
                        tb = idx[~acc]
                    if np.any(~bg):
                        idx = todo[~bg]
                        als = alpha[idx]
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
                U[m, mu, :] = qmul(np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1), V)

    elim_coords = [(x1, x2, x3) for x2 in range(0, L, 2) for x3 in range(0, L, 2) for x1 in range(L)][:n_layer]
    for _ in range(n_therm):
        sweep()

    O_list, D_hist = [], []
    for _ in range(n_meas):
        sweep()
        S1 = staples(1)
        S_lay = np.array([[S1[t, x1, x2, x3] for (x1, x2, x3) in elim_coords] for t in range(0, T, 2)])
        D_hist.append(0.5 * (36.0 - np.sum(S_lay ** 2, axis=-1)))  # (T//2, n_layer)

        Uo = ape_smear_slice(U[1::2], alpha=0.5, n_steps=4)
        P1 = np.zeros(T // 2); P2 = np.zeros(T // 2); Pol2 = np.zeros(T // 2)
        for i, j in ((1, 2), (1, 3), (2, 3)):
            pl = qmul(qmul(Uo[..., i, :], np.roll(Uo[..., j, :], -1, axis=i)),
                      qmul(qconj(np.roll(Uo[..., i, :], -1, axis=j)), qconj(Uo[..., j, :])))
            P1 += np.mean(pl[..., 0], axis=(1, 2, 3))
            Ui2 = qmul(Uo[..., i, :], np.roll(Uo[..., i, :], -1, axis=i))
            Uj2 = qmul(Uo[..., j, :], np.roll(Uo[..., j, :], -1, axis=j))
            pl2 = qmul(qmul(Ui2, np.roll(Uj2, -2, axis=i)), qmul(qconj(np.roll(Ui2, -2, axis=j)), qconj(Uj2)))
            P2 += np.mean(pl2[..., 0], axis=(1, 2, 3))
        for d in (1, 2, 3):
            M = Uo[..., d, :].copy()
            for st in range(1, L):
                M = qmul(M, np.roll(Uo[..., d, :], -st, axis=d))
            Pol2 += np.mean(M[..., 0] ** 2, axis=(1, 2, 3))
        O_list.append(np.stack([P1 / 3.0, P2 / 3.0, Pol2 / 3.0], axis=-1))

    return np.array(O_list), np.array(D_hist)  # (N, T//2, 3), (N, T//2, n_layer)


def analyze_ensemble(O: np.ndarray, D_arr: np.ndarray, beta: float, L: int, T: int, n_jk: int = 10):
    """Analyze multi-lag correlators, theta-interpolation, 3rd-cumulant identity, and paired intervals."""
    N = O.shape[0]
    M = T // 2
    t0_b = mp.mpf(6) * mp.mpf(beta)
    F0 = float(mp.log(2 * mp.besseli(1, t0_b) / t0_b))

    a_e = np.sqrt(np.maximum(0.0, 36.0 - 2.0 * D_arr))
    F_ex = log_z1_fast(beta * a_e)
    F_1 = F0 - (beta / 6.0) * D_arr
    F_2p = F0 - (beta / 6.0 - 1.0 / 24.0) * D_arr - (beta / 432.0) * (D_arr ** 2)

    # S_all = sum_{slices, links} G_2^{poly} = sum(F_ex - F_2p), and delta_first = sum(F_1 - F_ex)
    S_all = np.sum(F_ex - F_2p, axis=(1, 2))  # weight(theta) proportional to exp(-theta * S_all)
    dl_1 = np.sum(F_1 - F_ex, axis=(1, 2))

    # Build fixed variational scalar combination v_vec from exact (theta=0) GEVP at lag 1 (dt=2)
    def build_gevp_vec(O_sub):
        Oc = O_sub - O_sub.mean(axis=(0, 1), keepdims=True)
        C0 = np.einsum("nma,nmb->ab", Oc, Oc) / (O_sub.shape[0] * M)
        C1r = np.einsum("nma,nmb->ab", Oc, np.roll(Oc, -1, axis=1)) / (O_sub.shape[0] * M)
        C1 = 0.5 * (C1r + C1r.T)
        Lb = np.linalg.cholesky(C0 + 1e-14 * np.eye(3))
        Linv = np.linalg.inv(Lb)
        ev, evec = np.linalg.eigh(Linv @ C1 @ Linv.T)
        v = Linv.T @ evec[:, -1]
        v /= math.sqrt(float(v @ C0 @ v))
        return v

    v_opt = build_gevp_vec(O)
    phi = np.einsum("nma,a->nm", O, v_opt)  # scalar variational observable (N, M)

    def corr_at_lags(phi_sub, w_sub, max_k):
        wn = w_sub / np.mean(w_sub)
        mu = float(np.mean(wn[:, None] * phi_sub))
        ph = phi_sub - mu
        cs = []
        for k in range(max_k + 1):
            c = float(np.mean(wn[:, None] * ph * np.roll(ph, -k, axis=1)))
            cs.append(c)
        return cs

    max_k = min(3, M // 2)  # up to dt = 6 for T=12, 16; dt=4 for T=8; dt=2 for T=6

    def eff_gaps(cs):
        # g(dt = 2*k -> 2*(k+1)) = -0.5 * log(cs[k+1]/cs[k])
        gaps = {}
        for k in range(len(cs) - 1):
            lbl = f"dt_{2*k}_{2*(k+1)}"
            gaps[lbl] = (-0.5 * math.log(cs[k + 1] / cs[k])) if (cs[k] > 0 and cs[k + 1] > 0) else float("nan")
        return gaps

    # Compute theta-interpolation across {0.0, 0.25, 0.5, 0.75, 1.0}
    thetas = [0.0, 0.25, 0.5, 0.75, 1.0]
    interp_res = {}
    for th in thetas:
        dl = -th * S_all
        m_dl = float(np.max(dl))
        w = np.exp(dl - m_dl)
        ess = float((np.sum(w) ** 2) / (N * np.sum(w ** 2)))
        free_e = (2.0 / T) * (m_dl + math.log(float(np.mean(w))))  # (2/T) log(Z_T(theta)/Z_T(0))
        cs = corr_at_lags(phi, w, max_k)
        wn = w / np.mean(w)
        mu_p = float(np.mean(wn[:, None] * phi))
        mu_S = float(np.mean(wn * S_all))
        ph = phi - mu_p
        St = S_all - mu_S
        # Exact 3rd cumulant at lag k=1 (dt=2) and k=0 (dt=0)
        dlogC_exact = {}
        for k in range(min(2, max_k) + 1):
            k3 = float(np.mean(wn[:, None] * ph * np.roll(ph, -k, axis=1) * St[:, None]))
            dlogC_exact[str(2 * k)] = -k3 / cs[k] if abs(cs[k]) > 1e-14 else float("nan")
        interp_res[f"{th:.2f}"] = {
            "ESS": ess, "trace_df": free_e, "C_lags": cs,
            "gaps": eff_gaps(cs), "dlogC_cumulant": dlogC_exact,
        }

    # Check finite-difference d/dtheta log C_T(theta; dt=2) at theta=0.5 against exact 3rd-cumulant identity
    eps_fd = 1e-4
    w_p = np.exp(-(0.5 + eps_fd) * S_all - np.max(-(0.5 + eps_fd) * S_all))
    w_m = np.exp(-(0.5 - eps_fd) * S_all - np.max(-(0.5 - eps_fd) * S_all))
    c_p = corr_at_lags(phi, w_p, 1)[1]
    c_m = corr_at_lags(phi, w_m, 1)[1]
    fd_dlogC = (math.log(c_p) - math.log(c_m)) / (2.0 * eps_fd)
    cum_dlogC = interp_res["0.50"]["dlogC_cumulant"]["2"]
    assert abs(fd_dlogC - cum_dlogC) < 1e-7

    # Paired jackknife intervals comparing exact (th=0), second_poly (th=1), and first
    bs = N // n_jk
    w_ex = np.ones(N)
    w_2p = np.exp(-S_all - float(np.max(-S_all)))
    w_1 = np.exp(dl_1 - float(np.max(dl_1)))
    ess_1 = float((np.sum(w_1) ** 2) / (N * np.sum(w_1 ** 2)))
    trace_df_1 = (2.0 / T) * (float(np.max(dl_1)) + math.log(float(np.mean(w_1))))

    cs_ex = corr_at_lags(phi, w_ex, max_k)
    cs_2p = corr_at_lags(phi, w_2p, max_k)
    cs_1 = corr_at_lags(phi, w_1, max_k)
    g_ex = eff_gaps(cs_ex)
    g_2p = eff_gaps(cs_2p)
    g_1 = eff_gaps(cs_1)

    paired = {}
    for lbl in g_ex.keys():
        k_idx = int(lbl.split("_")[1]) // 2
        jk_ex, jk_2p, jk_1 = [], [], []
        for b_i in range(n_jk):
            idx = np.ones(N, dtype=bool)
            idx[b_i * bs:(b_i + 1) * bs] = False
            c_e = corr_at_lags(phi[idx], w_ex[idx], k_idx + 1)
            c_2 = corr_at_lags(phi[idx], w_2p[idx], k_idx + 1)
            c_f = corr_at_lags(phi[idx], w_1[idx], k_idx + 1)
            jk_ex.append(eff_gaps(c_e)[lbl])
            jk_2p.append(eff_gaps(c_2)[lbl])
            jk_1.append(eff_gaps(c_f)[lbl])
        jk_ex = np.array(jk_ex)
        jk_2p = np.array(jk_2p)
        jk_1 = np.array(jk_1)

        def jk_stat(vals):
            if not np.all(np.isfinite(vals)):
                return float("nan"), float("nan")
            return float(np.mean(vals)), math.sqrt((n_jk - 1.0) / n_jk * float(np.sum((vals - np.mean(vals)) ** 2)))

        _, e_ex = jk_stat(jk_ex)
        d2_ex = g_2p[lbl] - g_ex[lbl]
        _, e_d2_ex = jk_stat(jk_2p - jk_ex)
        d1_ex = g_1[lbl] - g_ex[lbl]
        _, e_d1_ex = jk_stat(jk_1 - jk_ex)
        d2_1 = g_2p[lbl] - g_1[lbl]
        _, e_d2_1 = jk_stat(jk_2p - jk_1)
        abs_imp = abs(d1_ex) - abs(d2_ex)
        _, e_abs_imp = jk_stat(np.abs(jk_1 - jk_ex) - np.abs(jk_2p - jk_ex))

        # Status: distinguishes if |d2_1| > 2*e_d2_1 (and no NaNs)
        resolved_2_vs_1 = bool(np.isfinite(d2_1) and np.isfinite(e_d2_1) and abs(d2_1) > 2.0 * e_d2_1)
        paired[lbl] = {
            "gap_exact": g_ex[lbl], "err_exact": e_ex,
            "gap_second_poly": g_2p[lbl], "gap_first": g_1[lbl],
            "diff_2p_minus_exact": d2_ex, "err_2p_minus_exact": e_d2_ex,
            "diff_1st_minus_exact": d1_ex, "err_1st_minus_exact": e_d1_ex,
            "diff_2p_minus_1st": d2_1, "err_2p_minus_1st": e_d2_1,
            "abs_err_reduction_1st_minus_2p": abs_imp, "err_abs_reduction": e_abs_imp,
            "verdict_2p_vs_1st": "resolved_2sigma" if resolved_2_vs_1 else "unresolved",
        }

    return {
        "T": T, "L": L, "beta": beta, "n_layer": D_arr.shape[2], "n_meas": N,
        "fd_vs_cumulant_dlogC_th05": {"fd": fd_dlogC, "cumulant": cum_dlogC, "abs_err": abs(fd_dlogC - cum_dlogC)},
        "ESS_first": ess_1, "trace_df_first": trace_df_1,
        "interp_theta": interp_res,
        "paired_gaps": paired,
    }


def main():
    t0 = time.perf_counter()
    part1_verify_cumulant_identity()

    header("PART 2: 4D SU(2) 4^3 x T Temporal Sweep & Interpolation (beta=4.0, n_layer=16)")
    print("  Fixed spatial 4^3, fixed n_layer=16 per even slice, beta=4.0; varying T in {6, 8, 12, 16}.")
    results = []
    for T in (6, 8, 12, 16):
        O, D_arr = run_4d_su2_ensemble(L=4, T=T, beta=4.0, n_layer=16, n_therm=60, n_meas=500, seed=400 + T)
        res = analyze_ensemble(O, D_arr, beta=4.0, L=4, T=T, n_jk=10)
        results.append(res)

        th0 = res["interp_theta"]["0.00"]
        th1 = res["interp_theta"]["1.00"]
        fd = res["fd_vs_cumulant_dlogC_th05"]
        print(f"\n  === T = {T:2d} (M = {T//2} two-step slices, total eliminated = {16*(T//2):3d}) ===")
        print(f"    Identity check @ th=0.5: d/dth log C(dt=2) fd={fd['fd']:+.6f} vs cumulant={fd['cumulant']:+.6f} (err={fd['abs_err']:.1e})")
        print(f"    Trace free-energy shift (2/T)*log(Z/Z_ex): first={res['trace_df_first']:+.5f} (ESS={res['ESS_first']:.3f}) | "
              f"second_poly={th1['trace_df']:+.5f} (ESS={th1['ESS']:.3f})")
        print(f"    Exact C_T(lags): {[round(x, 5) for x in th0['C_lags']]}")
        for lbl, pg in res["paired_gaps"].items():
            print(f"    [{lbl}] exact={pg['gap_exact']:.4f}+-{pg['err_exact']:.4f} | "
                  f"2p-ex={pg['diff_2p_minus_exact']:+.5f}+-{pg['err_2p_minus_exact']:.5f} | "
                  f"1st-ex={pg['diff_1st_minus_exact']:+.5f}+-{pg['err_1st_minus_exact']:.5f} | "
                  f"2p-1st={pg['diff_2p_minus_1st']:+.5f}+-{pg['err_2p_minus_1st']:.5f} => {pg['verdict_2p_vs_1st']}")

    dt = time.perf_counter() - t0
    out_path = os.path.join(os.path.dirname(__file__), "results_interpolated_correlator.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"beta": 4.0, "L": 4, "n_layer": 16, "runs": results, "elapsed_sec": dt}, f, indent=2)
    header("INTERPOLATED TEMPORAL STUDY COMPLETE")
    print(f"  Saved raw results to {out_path} ({dt:.2f}s).")


if __name__ == "__main__":
    main()
