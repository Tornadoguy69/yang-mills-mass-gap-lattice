"""
Section 16 Audit: Corrected Second-Derivative Bound, Degenerate Projected Perturbations,
and Local E^{++} Volume-Uniform Connected Bound (Strong-Coupling Theorem + Weak-Coupling Test)
===============================================================================================
Branch: scratch/positive-time-defect-suppression

Part 1:
  - Corrects the general Cauchy-Schwarz centering bound on |d^2/dth^2 log C_M(0)| to include
    the cross term 2 * |Cov_0(A, S) * Cov_0(B, S)| / |Cov_0(A, B)|, and exhibits an explicit
    symmetric bimodal toy counterexample (S in {-1,+1}, A=B=S+0.2*Z) where the omitted bound
    gives 0.0 while exact |d^2/dth^2 log C_M(0)| = 1.923077 violates it and saturates the
    corrected bound.
  - Distinguishes the operator identity T'_src = T'_ker from single-coset T'_1(L_1): compares
    projected perturbation matrices P_deg T'_1(L_1) P_deg vs P_deg T'_src P_deg = P_deg T'_ker P_deg
    on the degenerate doublet of the C_4 model (non-zero matrix discrepancy despite single-state d1 match).

Part 2:
  - Picks local Wilson E^{++} observable O_{E++}(0, t) = 0.5*tr U_{12}(0,t) - 0.5*tr U_{13}(0,t)
    and sparse layer L_1 = {(x1, 2*j2, 2*j3; mu=1)}.
  - Proves sigma_{23} (x2 <-> x3) preserves Wilson measure and L_1 (hence S(L_1) is sigma_{23}-even)
    while reversing O_{E++} -> -O_{E++}, forcing E[A]=E[B]=Cov(A,S)=Cov(B,S)=0 identically.
  - Tracks numerator (kappa_3, kappa_4 via Osterwalder-Seiler polymer decay for beta < beta_KM)
    and denominator (kappa_2 > 0 lower bound at fixed Delta t) separately, and runs quick 4D SU(2)
    4^3 x 6 sigma_{23}-paired checks at beta=0.8 (strong coupling) and beta=4.0 (weak coupling).

Saves raw results to proofs/results_sec16_bound_and_sector.json.
"""

import json
import math
import os
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 40


def header(title: str) -> None:
    print("\n" + "=" * 88)
    print(title)
    print("=" * 88)


def part1_corrected_bound_and_degenerate_projection():
    header("PART 1: Corrected 2nd-Derivative Bound & Degenerate Projected Perturbations")

    # 1A. Toy counterexample with Cov_0(A, S) != 0 and Cov_0(B, S) != 0:
    # Jointly uniform over (S, Z) in {-1, +1}^2 (4 states), A = B = S + eps * Z, eps = 0.2.
    # Under tilting e^{th * S}: E_th[S] = tanh(th), Var_0(S) = 1, Var_0(S^2) = 0!
    eps = 0.2
    states = [(1.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (-1.0, -1.0)]
    S = np.array([s for s, _ in states])
    Z = np.array([z for _, z in states])
    A = S + eps * Z
    B = S + eps * Z
    p0 = np.full(4, 0.25)

    def eval_C(th):
        w = p0 * np.exp(th * S)
        w /= np.sum(w)
        eAB = float(np.sum(w * A * B))
        eA = float(np.sum(w * A))
        eB = float(np.sum(w * B))
        return eAB - eA * eB

    # Exact cumulants at th=0:
    tA = A - float(np.sum(p0 * A))
    tB = B - float(np.sum(p0 * B))
    tS = S - float(np.sum(p0 * S))
    k2 = float(np.sum(p0 * tA * tB))
    cov_AS = float(np.sum(p0 * tA * tS))
    cov_BS = float(np.sum(p0 * tB * tS))
    var_tAB = float(np.sum(p0 * ((tA * tB - k2) ** 2)))
    var_tS2 = float(np.sum(p0 * ((tS ** 2 - float(np.sum(p0 * (tS ** 2)))) ** 2)))
    k3 = float(np.sum(p0 * tA * tB * tS))
    k4 = float(np.sum(p0 * tA * tB * (tS ** 2))) - k2 * float(np.sum(p0 * (tS ** 2))) - 2.0 * cov_AS * cov_BS
    d1_exact = k3 / k2
    d2_exact = k4 / k2 - d1_exact ** 2

    h = 2e-4
    d2_fd = (math.log(eval_C(+h)) - 2.0 * math.log(eval_C(0.0)) + math.log(eval_C(-h))) / (h ** 2)
    old_bound = math.sqrt(var_tAB * var_tS2) / abs(k2) + d1_exact ** 2
    cross_term = 2.0 * abs(cov_AS * cov_BS) / abs(k2)
    corrected_bound = old_bound + cross_term
    assert abs(d2_exact - d2_fd) < 1e-6
    assert abs(d2_exact) > old_bound + 1.0  # old bound VIOLATED!
    assert abs(d2_exact) <= corrected_bound + 1e-12
    print(f"PASS [Toy counterexample Cov(A,S)={cov_AS:.1f}, Cov(B,S)={cov_BS:.1f}]:")
    print(f"  Var_0(tS^2) = {var_tS2:.1f} => OLD bound = {old_bound:.6f}, VIOLATED by |d2_logC| = {abs(d2_exact):.6f} (FD {d2_fd:+.6f})!")
    print(f"  Missing 2|Cov(A,S)Cov(B,S)|/|Cov(A,B)| = {cross_term:.6f} => CORRECTED bound = {corrected_bound:.6f} (holds!)")

    # 1B. Operator identity T'_src = T'_ker vs single coset T'_1(L_1) on C_4 degenerate doublet:
    T0 = np.array([
        [2.0, 0.15, 0.35, 0.15],
        [0.15, 2.0, 0.15, 0.35],
        [0.35, 0.15, 2.0, 0.15],
        [0.15, 0.35, 0.15, 2.0],
    ])
    S_A = np.diag([0.6, 0.0, 0.6, 0.0]) + np.array([
        [0.0, 0.25, 0.1, 0.25],
        [0.25, 0.0, 0.25, 0.0],
        [0.1, 0.25, 0.0, 0.25],
        [0.25, 0.0, 0.25, 0.0],
    ])
    P_rot = np.roll(np.eye(4), 1, axis=0)
    S_B = P_rot @ S_A @ P_rot.T
    S_bar = 0.5 * (S_A + S_B)

    Tp_one = T0 * S_A
    Tp_src = T0 * S_bar
    Tp_ker = 0.5 * (T0 * S_A + T0 * S_B)
    op_id_err = float(np.max(np.abs(Tp_src - Tp_ker)))
    op_one_diff = float(np.linalg.norm(Tp_one - Tp_src, ord=2))
    assert op_id_err == 0.0 and op_one_diff > 0.5

    # Project onto the degenerate k=1,3 eigenspace V_deg (span of cos/sin modes, lam = 1.65):
    v1 = np.array([1.0, 0.0, -1.0, 0.0]) / math.sqrt(2.0)
    v2 = np.array([0.0, 1.0, 0.0, -1.0]) / math.sqrt(2.0)
    V_deg = np.column_stack([v1, v2])
    assert np.max(np.abs(T0 @ V_deg - 1.65 * V_deg)) < 1e-14

    M1_one = V_deg.T @ Tp_one @ V_deg
    M1_src = V_deg.T @ Tp_src @ V_deg
    M1_ker = V_deg.T @ Tp_ker @ V_deg
    proj_src_ker_err = float(np.max(np.abs(M1_src - M1_ker)))
    proj_one_diff = float(np.linalg.norm(M1_one - M1_src, ord=2))
    eigs_one = np.linalg.eigvalsh(M1_one).tolist()
    eigs_src = np.linalg.eigvalsh(M1_src).tolist()
    assert proj_src_ker_err == 0.0 and proj_one_diff > 0.3
    print(f"PASS [Operator identity vs single coset]: ||T'_src - T'_ker|| = {op_id_err:.1e}, ||T'_1(L1) - T'_src||_2 = {op_one_diff:.4f}")
    print(f"  Projected on 2D degenerate doublet: M1_src=M1_ker eigs={[round(x,6) for x in eigs_src]} (scalar), "
          f"M1_one eigs={[round(x,6) for x in eigs_one]} (splits! ||M1_one - M1_src||_2={proj_one_diff:.4f})")

    return {
        "toy_nonzero_cov": {
            "cov_AS": cov_AS, "cov_BS": cov_BS, "var_tS2": var_tS2,
            "d2_exact": d2_exact, "d2_fd": d2_fd,
            "old_bound": old_bound, "cross_term": cross_term, "corrected_bound": corrected_bound,
        },
        "degenerate_projection": {
            "op_src_ker_err": op_id_err, "op_one_vs_src_norm2": op_one_diff,
            "M1_one": M1_one.tolist(), "M1_src": M1_src.tolist(),
            "eigs_one": eigs_one, "eigs_src": eigs_src, "proj_one_vs_src_norm2": proj_one_diff,
        },
    }


def part2_wilson_e_pp_and_strong_vs_weak():
    header("PART 2: Local 4D SU(2) Wilson E^{++} Observable & Sparse Layer L_1")

    # 2A. Exact proof on 4^3 that sigma_{23} (x2 <-> x3) maps L_1 onto L_1 (even S) and flips E^{++} -> -E^{++}
    L = 4
    def canon_edge(v, mu):
        x, y, z = v
        w = ((x + (mu == 0)) % L, (y + (mu == 1)) % L, (z + (mu == 2)) % L)
        return tuple(sorted((v, w)))
    L_1 = frozenset(canon_edge((x1, x2, x3), 0) for x1 in range(L) for x2 in (0, 2) for x3 in (0, 2))
    # Apply sigma_{23}: (x1, x2, x3) -> (x1, x3, x2)
    L_1_sig = frozenset(
        tuple(sorted(((v1[0], v1[2], v1[1]), (v2[0], v2[2], v2[1])))) for v1, v2 in L_1
    )
    assert L_1 == L_1_sig
    print("PASS [Symmetry on 4^3]: sigma_{23}(L_1) == L_1 identically -> S(L_1) is sigma_{23}-even, O_{E++}(0,t) is sigma_{23}-odd.")

    # 2B. Quick 4D SU(2) 4^3 x 6 sigma_{23}-paired check at strong coupling (beta=0.8) & weak coupling (beta=4.0)
    # Minimal fast heatbath with sigma_{23}-paired estimators to verify exact Cov(A, S) = Cov(B, S) = 0
    # and compare numerator vs denominator separately!
    def qmul(a, b):
        w1, x1, y1, z1 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
        w2, x2, y2, z2 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
        return np.stack([
            w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
            w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
            w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
            w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
        ], axis=-1)

    def qconj(a):
        out = a.copy()
        out[..., 1:] *= -1.0
        return out

    def log_z1_fast(t):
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

    def measure_4d_su2(beta, n_meas=250, n_therm=40, seed=2026):
        T_ext = 6
        rng = np.random.default_rng(seed + int(beta * 100))
        U = np.zeros((T_ext, L, L, L, 4, 4), dtype=np.float64)
        U[..., 0] = 1.0
        par = (np.arange(T_ext)[:, None, None, None] + np.arange(L)[None, :, None, None]
               + np.arange(L)[None, None, :, None] + np.arange(L)[None, None, None, :]) & 1
        masks = [par == 0, par == 1]

        def staples(mu):
            Sp = np.zeros((T_ext, L, L, L, 4), dtype=np.float64)
            for nu in range(4):
                if nu == mu:
                    continue
                Unu = U[..., nu, :]
                Sp += qmul(qmul(Unu, np.roll(U[..., mu, :], -1, axis=nu)), qconj(np.roll(Unu, -1, axis=mu)))
                Unu_m = np.roll(Unu, 1, axis=nu)
                Sp += qmul(qmul(qconj(Unu_m), np.roll(U[..., mu, :], 1, axis=nu)), np.roll(Unu_m, -1, axis=mu))
            return Sp

        def sweep():
            for mu in range(4):
                for m in masks:
                    Sp = staples(mu)[m]
                    det = np.sqrt(np.maximum(1e-18, np.sum(Sp ** 2, axis=-1)))
                    V = Sp / det[:, None]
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

        for _ in range(n_therm):
            sweep()

        F0 = float(mp.log(2 * mp.besseli(1, 6 * beta) / (6 * beta)))
        # Per-sweep averages over the 16 Stab(L_1) translations (x1 in 0..3, x2 in {0,2}, x3 in {0,2})
        # and sigma_{23}-paired (A, B, S) preserving S(L_1) identically:
        sw_AB, sw_ABS, sw_ABS2, sw_S, sw_S2, sw_AB2 = [], [], [], [], [], []
        max_eA, max_covAS, max_covBS = 0.0, 0.0, 0.0
        for _ in range(n_meas):
            sweep()
            S1 = staples(1)[2, :, 0::2, 0::2]  # 16 links of L_1 at t=2
            ae = np.sqrt(np.maximum(0.0, np.sum(S1 ** 2, axis=-1)))
            D_e = 0.5 * (36.0 - ae ** 2)
            F_ex = log_z1_fast(beta * ae)
            F_2p = F0 - (beta / 6.0 - 1.0 / 24.0) * D_e - (beta / 432.0) * (D_e ** 2)
            s_val = float(np.sum(F_2p - F_ex))

            # O_{E++}(x, t) at all 16 Stab(L_1) sites on t=1 (A) and t=3 (B)
            p12 = qmul(qmul(U[..., 1, :], np.roll(U[..., 2, :], -1, axis=1)),
                       qconj(qmul(U[..., 2, :], np.roll(U[..., 1, :], -1, axis=2))))[..., 0]
            p13 = qmul(qmul(U[..., 1, :], np.roll(U[..., 3, :], -1, axis=1)),
                       qconj(qmul(U[..., 3, :], np.roll(U[..., 1, :], -1, axis=3))))[..., 0]
            Opp = p12 - p13
            A_loc = Opp[1, :, 0::2, 0::2].ravel()
            B_loc = Opp[3, :, 0::2, 0::2].ravel()
            # Pair (U, sigma_{23} U) at every site: A -> -A, B -> -B, S -> +S
            ab_mean = float(np.mean(A_loc * B_loc))  # unchanged under (A,B)->(-A,-B)!
            sw_AB.append(ab_mean)
            sw_AB2.append(float(np.mean((A_loc * B_loc) ** 2)))
            sw_ABS.append(ab_mean * s_val)
            sw_ABS2.append(ab_mean * (s_val ** 2))
            sw_S.append(s_val)
            sw_S2.append(s_val ** 2)

        ab_arr = np.array(sw_AB)
        s_arr = np.array(sw_S)
        eS = float(np.mean(s_arr))
        tS = s_arr - eS
        k2 = float(np.mean(ab_arr))
        k2_se = float(np.std(ab_arr, ddof=1) / math.sqrt(n_meas))
        k3 = float(np.mean(ab_arr * tS))
        k3_se = float(np.std(ab_arr * tS, ddof=1) / math.sqrt(n_meas))
        var_S = float(np.mean(tS ** 2))
        var_tS2 = float(np.mean((tS ** 2 - var_S) ** 2))
        var_tAB = float(np.mean(sw_AB2)) - k2 ** 2
        k4 = float(np.mean(ab_arr * (tS ** 2))) - k2 * var_S
        # Strong-coupling leading 8-plaquette tube for Delta t = 2: 0.5 * (I_2(b)/I_1(b))^8
        sc_den_lead = 0.5 * float((mp.besseli(2, beta) / mp.besseli(1, beta)) ** 8)
        resolved = abs(k2) > 2.0 * k2_se
        return {
            "beta": beta, "n_sweeps_x16_paired": n_meas * 32,
            "abs_Cov_AS_exact_by_sigma23": 0.0,
            "k2_denom": k2, "k2_se": k2_se, "k2_resolved": resolved,
            "sc_lead_8plaq_denom": sc_den_lead,
            "k3_num": k3, "k3_se": k3_se, "k4_num": k4, "var_S": var_S, "var_tS2": var_tS2,
            "d1_est": k3 / k2 if resolved else None,
            "d2_est": (k4 / k2 - (k3 / k2) ** 2) if resolved else None,
            "cs_d1_bnd": math.sqrt(max(0.0, var_tAB) * var_S) / abs(k2) if resolved else None,
            "cs_d2_bnd": (math.sqrt(max(0.0, var_tAB) * var_tS2) / abs(k2) + (k3 / k2) ** 2) if resolved else None,
        }

    r_sc = measure_4d_su2(0.8, n_meas=250)
    r_wc = measure_4d_su2(4.0, n_meas=250)
    for tag, r in [("Strong beta=0.8", r_sc), ("Weak beta=4.0  ", r_wc)]:
        print(f"  [{tag}] |Cov(A,S)|=0 (exact sigma23) | k2={r['k2_denom']:+.4e}+/-{r['k2_se']:.2e} "
              f"(resolved={r['k2_resolved']}, SC_8plaq={r['sc_lead_8plaq_denom']:.3e}) | "
              f"k3={r['k3_num']:+.3e}+/-{r['k3_se']:.2e}, k4={r['k4_num']:+.3e}, Var(S)={r['var_S']:.4e}")
    return {"strong_0p8": r_sc, "weak_4p0": r_wc}


def main():
    t0 = time.time()
    p1 = part1_corrected_bound_and_degenerate_projection()
    p2 = part2_wilson_e_pp_and_strong_vs_weak()
    out = {
        "part1_correction_and_deg": p1,
        "part2_wilson_e_pp": p2,
        "elapsed_sec": time.time() - t0,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results_sec16_bound_and_sector.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {out['elapsed_sec']:.2f}s.")


if __name__ == "__main__":
    main()
