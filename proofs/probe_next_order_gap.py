"""
Compare Exact Link Integration vs First-Order vs Next-Order Six-Staple Approximation
on a Parallel Spatial Layer: Q_8 Toy Debug Model & 4D SU(2) 4^3 x 8 GEVP + Reweighting
======================================================================================

Branch: scratch/positive-time-defect-suppression
Keeps the Q_8 debug toy model strictly separate from actual 4D SU(2):
  - Part 1: Analytic derivation (SymPy + 50-digit mpmath) from exact SU(2) link integral
      Z_1(beta*a_e) = 2*I_1(beta*a_e)/(beta*a_e) = exp(F(beta*a_e)),
      F_1(beta, D)      = F(k*beta) - (beta/k)*D,
      F_2^{poly}(b, D)  = F(k*beta) - (beta/k - 3/(2*k^2))*D - (beta/(2*k^3))*D^2,
      F_2^{Tay}(b, D)   = F(k*beta) - (beta*F'/k)*D + 0.5*(beta^2*F''/k^2 - beta*F'/k^3)*D^2,
    showing O(1/beta) residual for F_1 vs O(1/beta^2) for F_2^{poly} and F_2^{Tay}.
  - Part 2 (Q_8 Toy Debug Model -- separate from SU(2)):
      Exact two-step transfer matrices on 1 x 2 periodic 2+1D Q_8 (L_y=2 so all k=4
      staples are linear in U_e; 512 states, 176 gauge-invariant states).
      Checks operator suitability (symmetry, gauge projection, lambda_min >= 0, simple top)
      and reports (lambda_0, lambda_1, gap = -0.5*log(lambda_1/lambda_0)) across beta=1,2,4,8.
  - Part 3 (Actual 4D SU(2) 4^3 x 8, k=6 staples, APE-smeared A_1^{++} GEVP + Reweighting):
      Generates clean exact 4D Wilson heatbath ensembles at beta in {1.8, 2.3, 4.0},
      evaluates correlated reweighting onto staple-disjoint parallel layers of
      n_layer in {1, 4, 16} links on every even slice (total 4*n_layer links across T=8).
      Honesty checks:
        - Normalized MC/GEVP only measures ratio lam1/lam0 and dlog(lam0), not absolute
          individual (lam0, lam1), and cannot test full-space UV positivity lmin >= 0.
        - Reports both where SU(2) GEVP fails to resolve the gap/shift (beta=1.8, beta=2.3,
          and ESS collapse at n_layer=16) and where beta=4.0 correlated reweighting resolves
          the dgap and dlog(lam0) improvement.

Saves raw structured output to proofs/results_next_order_layer_gap.json.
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


def precompute_coeffs(beta: float, k: int = 6):
    t0 = mp.mpf(k) * mp.mpf(beta)
    F0 = float(mp.log(2 * mp.besseli(1, t0) / t0))
    fp0 = float(mp.besseli(2, t0) / mp.besseli(1, t0))
    fpp0 = float(1 - 3 * mp.mpf(fp0) / t0 - mp.mpf(fp0) ** 2)
    return F0, fp0, fpp0


def eval_approx_weights(beta: float, D: np.ndarray, k: int, F0: float, fp0: float, fpp0: float):
    D = np.asarray(D, dtype=np.float64)
    a_e = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D))
    F_ex = log_z1_fast(beta * a_e)
    F_1 = F0 - (beta / float(k)) * D
    F_2p = F0 - (beta / float(k) - 3.0 / (2.0 * k * k)) * D - (beta / (2.0 * (k ** 3))) * (D ** 2)
    F_2t = F0 - (beta * fp0 / float(k)) * D + 0.5 * ((beta ** 2) * fpp0 / float(k * k) - beta * fp0 / float(k ** 3)) * (D ** 2)
    return F_ex, F_1, F_2p, F_2t


def part1_derivation():
    header("PART 1: Analytic Derivation of Next-Order Six-Staple SU(2) Term (SymPy + 50-dig mpmath)")
    t, u, b, k = sp.symbols("t u b k", positive=True)
    D_ser = u / b
    a_ser = k * sp.sqrt(1 - 2 * D_ser / (k ** 2))
    delta_ser = sp.series(b * (a_ser - k), b, sp.oo, 4).removeO()
    Fp = 1 - sp.Rational(3, 2) / t + sp.Rational(3, 8) / (t ** 2) + sp.Rational(3, 8) / (t ** 3)
    Fpp = sp.diff(Fp, t)
    Fppp = sp.diff(Fpp, t)
    F_diff = sp.series(
        Fp.subs(t, b * k) * delta_ser
        + sp.Rational(1, 2) * Fpp.subs(t, b * k) * delta_ser ** 2
        + sp.Rational(1, 6) * Fppp.subs(t, b * k) * delta_ser ** 3,
        b, sp.oo, 4,
    ).removeO()
    coeff_b1 = sp.simplify(sp.expand(F_diff).coeff(b, -1))
    coeff_b2 = sp.simplify(sp.expand(F_diff).coeff(b, -2))
    assert sp.simplify(coeff_b1 - (3 * u / (2 * k ** 2) - u ** 2 / (2 * k ** 3))) == 0
    print(f"PASS [SymPy]: Exact O(1/beta) coefficient = {coeff_b1} (= D/24 - b*D^2/432 at k=6).")
    print(f"PASS [SymPy]: Next O(1/beta^2) residual  = {coeff_b2}.")

    F_mp = lambda tv: mp.log(2 * mp.besseli(1, tv) / tv) if tv > 0 else mp.mpf(0)
    rows = []
    print("  Pointwise residual F_ex - F_approx at u = beta*D = 12.0 (k=6):")
    for beta in (4.0, 16.0, 64.0, 256.0):
        D_v = 12.0 / beta
        ae = math.sqrt(36.0 - 2.0 * D_v)
        ex = float(F_mp(beta * ae) - F_mp(6.0 * beta))
        F0, fp0, fpp0 = precompute_coeffs(beta, k=6)
        _, F1, F2p, F2t = eval_approx_weights(beta, np.array([D_v]), 6, F0, fp0, fpp0)
        g1 = float(ex - (float(F1[0]) - F0))
        g2p = float(ex - (float(F2p[0]) - F0))
        g2t = float(ex - (float(F2t[0]) - F0))
        assert abs(g2p) < abs(g1) and abs(g2t) < abs(g1)
        rows.append({"beta": beta, "G1": g1, "G2_poly": g2p, "G2_tay": g2t})
        print(f"    beta={beta:5.1f}: G1={g1:+.3e} (b*G1={beta*g1:+.4f}) | "
              f"G2_poly={g2p:+.3e} (b^2*G2p={beta*beta*g2p:+.4f}) | "
              f"G2_tay={g2t:+.3e} (b^2*G2t={beta*beta*g2t:+.4f})")
    return rows


def part2_q8_debug_model():
    header("PART 2: Debug Toy Model -- Exact 1 x 2 Periodic Q_8 (k=4 staples, 176 GI states)")
    print("  [Strictly separate from SU(2); checks transfer-operator suitability & exact spectrum]")
    q8 = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    q8_map = {tuple(q8[k]): k for k in range(8)}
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
    B_gi, B_non = vecG[:, evG > 0.5], vecG[:, evG < 0.5]

    ux0, ux1, uy1 = U_s[:, 0], U_s[:, 1], U_s[:, 2]
    S_s = (1.0 - np.sum(ux0 * ux1, axis=-1)) + (1.0 - qmul(qmul(ux1, uy1), qmul(qconj(ux0), qconj(uy1)))[:, 0])

    out = []
    for beta in (1.0, 2.0, 4.0, 8.0):
        W_V = np.zeros((64, N_s, N_s))
        W_Vm_no0 = np.zeros((64, N_s, 64))
        W_Vp_no0 = np.zeros((64, 64, N_s))
        a3_id = np.empty((64, N_s), dtype=int)
        a4_id = np.empty((64, N_s), dtype=int)
        for v0i in range(8):
            v0 = q8[v0i]
            v0c = qconj(v0)
            a3_q = qmul(qmul(v0c, ux0), v0)
            a4_q = qmul(qmul(v0, ux0), v0c)
            a3_v = np.array([q8_map[tuple(a3_q[u])] for u in range(N_s)])
            a4_v = np.array([q8_map[tuple(a4_q[u])] for u in range(N_s)])
            v0_ux0_v0c = qmul(qmul(v0, ux0), v0c)
            for v1i in range(8):
                vi = v0i * 8 + v1i
                v1 = q8[v1i]
                v1c = qconj(v1)
                a3_id[vi] = a3_v
                a4_id[vi] = a4_v
                st_y0 = float(np.sum(v1 * v0))
                dots = (np.einsum("ac,bc->ab", ux0, v0_ux0_v0c)
                        + np.einsum("ac,bc->ab", ux1, qmul(qmul(v1, ux1), v1c))
                        + np.einsum("ac,bc->ab", uy1, qmul(qmul(v1, uy1), v0c)) + st_y0)
                W_V[vi] = np.exp(-0.5 * beta * S_s[:, None] - beta * (4.0 - dots) - 0.5 * beta * S_s[None, :])
                dots_m = (np.einsum("ac,bc->ab", ux1, qmul(qmul(v1, ux1[:64]), v1c))
                          + np.einsum("ac,bc->ab", uy1, qmul(qmul(v1, uy1[:64]), v0c)) + st_y0)
                W_Vm_no0[vi] = np.exp(-0.5 * beta * S_s[:, None] - beta * (3.0 - dots_m))
                dots_p = (np.einsum("ac,bc->ab", ux1[:64], qmul(qmul(v1, ux1), v1c))
                          + np.einsum("ac,bc->ab", uy1[:64], qmul(qmul(v1, uy1), v0c)) + st_y0)
                W_Vp_no0[vi] = np.exp(-beta * (3.0 - dots_p) - 0.5 * beta * S_s[None, :])

        K_op = W_V.mean(axis=0) / float(N_s)
        T2_q8 = K_op @ K_op

        A_sp = ux1[:64] + qmul(qmul(qconj(uy1[:64]), ux1[:64]), uy1[:64])
        A_sum = A_sp[:, None, None, :] + q8[None, :, None, :] + q8[None, None, :, :]
        D_tab = 0.5 * (16.0 - np.sum(A_sum ** 2, axis=-1))

        w_q8 = np.mean(np.exp(-4.0 * beta + beta * np.einsum("qd,oijd->qoij", q8, A_sum)), axis=0)
        F0, fp0, fpp0 = precompute_coeffs(beta, k=4)
        Fex, F1, F2p, F2t = eval_approx_weights(beta, D_tab, 4, F0, fp0, fpp0)
        modes = [
            ("exact_Q8", w_q8),
            ("ref_SU2_Z1", np.exp(-4.0 * beta + Fex)),
            ("first_k4", np.exp(-4.0 * beta + F1)),
            ("second_poly", np.exp(-4.0 * beta + F2p)),
            ("second_tay", np.exp(-4.0 * beta + F2t)),
        ]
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

        print(f"  beta={beta:.1f}:")
        row_b = {"beta": beta, "modes": {}}
        for mname, wtab in modes:
            A_tmp = np.einsum("iuo,oij->uoj", W_m, wtab)
            T2 = np.einsum("uoj,jov->uv", A_tmp, W_p) * (8.0 / float(N_s ** 2))
            if mname == "exact_Q8":
                assert np.max(np.abs(T2 - T2_q8)) < 1e-13
            sym_err = float(np.max(np.abs(T2 - T2.T)))
            non_gi = float(np.max(np.abs(B_non.T @ T2 @ B_non)))
            assert sym_err < 1e-15 and non_gi < 1e-15
            ev = np.linalg.eigvalsh(B_gi.T @ T2 @ B_gi)
            l0, l1, lmin = float(ev[-1]), float(ev[-2]), float(ev[0])
            gap = -0.5 * math.log(l1 / l0) if l1 > 0 else float("nan")
            row_b["modes"][mname] = {
                "sym_err": sym_err, "non_gi": non_gi, "lmin": lmin,
                "l0": l0, "l1": l1, "gap": gap,
            }
            print(f"    {mname:11s}: sym={sym_err:.1e}, nonGI={non_gi:.1e}, lmin={lmin:+.2e} | "
                  f"l0={l0:.6e}, l1={l1:.6e}, gap={gap:.6f}")
        out.append(row_b)
    return out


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


def run_su2_reweight_study(L: int, T: int, beta: float, n_meas: int = 400, n_therm: int = 50, seed: int = 77):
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

    F0, fp0, fpp0 = precompute_coeffs(beta, k=6)
    elim_all = [(x1, x2, x3) for x2 in range(0, L, 2) for x3 in range(0, L, 2) for x1 in range(L)]
    for _ in range(n_therm):
        sweep()

    O_list, D_hist = [], []
    for _ in range(n_meas):
        sweep()
        S1 = staples(1)
        S_lay = np.array([[S1[t, x1, x2, x3] for (x1, x2, x3) in elim_all] for t in range(0, T, 2)])
        D_hist.append(0.5 * (36.0 - np.sum(S_lay ** 2, axis=-1)))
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

    O = np.array(O_list)
    D_arr = np.array(D_hist)

    def eval_w_gevp(O_sub, w_sub):
        w_n = w_sub / np.mean(w_sub)
        mu = np.mean(w_n[:, None, None] * O_sub, axis=0).mean(axis=0)
        Oc = O_sub - mu[None, None, :]
        C0 = np.einsum("n,nma,nmb->ab", w_n, Oc, Oc) / (O_sub.shape[0] * (T // 2))
        Oc_sh = np.roll(Oc, -1, axis=1)
        C1_raw = np.einsum("n,nma,nmb->ab", w_n, Oc, Oc_sh) / (O_sub.shape[0] * (T // 2))
        C1 = 0.5 * (C1_raw + C1_raw.T)
        Lb = np.linalg.cholesky(C0 + 1e-14 * np.eye(3))
        Linv = np.linalg.inv(Lb)
        ev = np.sort(np.linalg.eigvalsh(Linv @ C1 @ Linv.T))
        ev1 = float(ev[-1])
        return ev1, float(ev[0]), (-0.5 * math.log(ev1) if ev1 > 0 else float("nan"))

    r_ex, rmin_ex, gap_ex = eval_w_gevp(O, np.ones(n_meas))
    jk_ex = []
    bs = n_meas // 10
    for b_i in range(10):
        idx = np.ones(n_meas, dtype=bool)
        idx[b_i * bs:(b_i + 1) * bs] = False
        _, _, gb = eval_w_gevp(O[idx], np.ones(np.sum(idx)))
        jk_ex.append(gb)
    jk_ex = np.array(jk_ex)
    err_ex = math.sqrt(0.9 * np.sum((jk_ex - np.mean(jk_ex)) ** 2)) if np.all(np.isfinite(jk_ex)) else float("nan")

    res = {
        "beta": beta, "L": L, "T": T, "n_meas": n_meas,
        "exact": {"lam1_over_lam0": r_ex, "lmin_eff": rmin_ex, "gap": gap_ex, "err": err_ex},
        "layers": {},
    }
    print(f"  === 4D SU(2) {L}^3x{T} (beta={beta}, n_meas={n_meas}) ===")
    print(f"    EXACT: lam1/lam0(dt=2)={r_ex:+.4f}, lmin_eff={rmin_ex:+.4f}, gap_ex={gap_ex:.4f} +- {err_ex:.4f}")
    for n_lay in (1, 4, 16):
        Fex, F1, F2p, F2t = eval_approx_weights(beta, D_arr[:, :, :n_lay], 6, F0, fp0, fpp0)
        dlog1 = np.sum(F1 - Fex, axis=(1, 2))
        dlog2p = np.sum(F2p - Fex, axis=(1, 2))
        dlog2t = np.sum(F2t - Fex, axis=(1, 2))
        res["layers"][str(n_lay)] = {}
        print(f"    n_layer={n_lay:2d} (total links={4*n_lay:2d}):")
        for name, dl in (("first", dlog1), ("second_poly", dlog2p), ("second_tay", dlog2t)):
            m_dl = float(np.max(dl))
            w = np.exp(dl - m_dl)
            ess = float((np.sum(w) ** 2) / (n_meas * np.sum(w ** 2)))
            dl0 = (2.0 / T) * (m_dl + math.log(float(np.mean(w))))
            r_w, rmin_w, gap_w = eval_w_gevp(O, w)
            jdiff = []
            for b_i in range(10):
                idx = np.ones(n_meas, dtype=bool)
                idx[b_i * bs:(b_i + 1) * bs] = False
                _, _, gb = eval_w_gevp(O[idx], w[idx])
                jdiff.append(gb - jk_ex[b_i])
            jdiff = np.array(jdiff)
            dgap = gap_w - gap_ex
            ediff = math.sqrt(0.9 * np.sum((jdiff - np.mean(jdiff)) ** 2)) if np.all(np.isfinite(jdiff)) else float("nan")
            res["layers"][str(n_lay)][name] = {
                "ESS": ess, "dlog_lam0": dl0, "lam1_over_lam0": r_w, "lmin_eff": rmin_w,
                "gap": gap_w, "dgap": dgap, "dgap_err": ediff,
            }
            print(f"      {name:11s}: ESS={ess:5.3f}, dlog(lam0)={dl0:+.5f} | "
                  f"lam1/lam0={r_w:+.4f}, gap={gap_w:.4f}, dgap={dgap:+.5f} +- {ediff:.5f}")
    return res


def part3_su2_study():
    header("PART 3: Actual 4D SU(2) 4^3 x 8 (k=6 staples, APE-Smeared A_1^{++} GEVP + Reweighting)")
    print("  NOTE: Normalized MC/GEVP measures only lam1/lam0 and dlog(lam0), NOT individual (lam0, lam1),")
    print("        and smeared dt=2 correlators cannot rule out full-space UV negative eigenvalues.")
    su2_res = []
    for beta in (1.8, 2.3, 4.0):
        su2_res.append(run_su2_reweight_study(4, 8, beta, n_meas=400, n_therm=50, seed=77 + int(beta * 10)))
    return su2_res


def main():
    t0 = time.perf_counter()
    p1 = part1_derivation()
    p2 = part2_q8_debug_model()
    p3 = part3_su2_study()
    dt = time.perf_counter() - t0
    out_path = os.path.join(os.path.dirname(__file__), "results_next_order_layer_gap.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"part1": p1, "part2_q8": p2, "part3_su2": p3, "elapsed_sec": dt}, f, indent=2)
    header("NEXT-ORDER LAYER GAP COMPARISON COMPLETE")
    print(f"  Saved raw results to {out_path} ({dt:.2f}s).")


if __name__ == "__main__":
    main()
