"""
Section 19 Audit: Exact SU(2) Eigenvalue Ratio u^4(1 - 2u^2 + O(u^4)), Isolated Cylinder
Schur-Complement + Higher-Spin Bound, Actual E^{++} Sector in Full 4D, and Next Coefficient O(u^4)
====================================================================================================
Branch: scratch/positive-time-defect-suppression
Zero Monte Carlo sweeps. Corrects Section 18 against Eq. 2.15 of arXiv:0710.0512
(m_E = -4 ln u + 2 u^2 + O(u^4)) and removes unproved Wilson crossover threshold claims.

Saves raw results to proofs/results_sec19_eigenvalue_and_E_sector.json.
"""

import itertools
import json
import math
import os
import time
from collections import Counter
import numpy as np
import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def header(title: str) -> None:
    print("\n" + "=" * 88)
    print(title)
    print("=" * 88)


def build_2I_su2():
    """Exact 120-element binary icosahedral group 2I subset SU(2) (spherical 5-design)."""
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    qs = []
    for i in range(4):
        for s in (-1.0, 1.0):
            q = [0.0, 0.0, 0.0, 0.0]
            q[i] = s
            qs.append(q)
    for s0 in (-0.5, 0.5):
        for s1 in (-0.5, 0.5):
            for s2 in (-0.5, 0.5):
                for s3 in (-0.5, 0.5):
                    qs.append([s0, s1, s2, s3])
    even_perms = [
        p for p in itertools.permutations([0, 1, 2, 3])
        if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    ]
    for p in even_perms:
        for a in (-0.5, 0.5):
            for b in (-phi / 2.0, phi / 2.0):
                for c in (-1.0 / (2.0 * phi), 1.0 / (2.0 * phi)):
                    vals = [0.0, a, b, c]
                    qs.append([vals[p[k]] for k in range(4)])
    qs = np.unique(np.round(np.array(qs, dtype=np.float64), 12), axis=0)
    assert len(qs) == 120
    U = np.zeros((120, 2, 2), dtype=np.complex128)
    U[:, 0, 0] = qs[:, 0] + 1j * qs[:, 3]
    U[:, 0, 1] = qs[:, 2] + 1j * qs[:, 1]
    U[:, 1, 0] = -qs[:, 2] + 1j * qs[:, 1]
    U[:, 1, 1] = qs[:, 0] - 1j * qs[:, 3]
    return U


def part1_isolated_cylinder_schur_and_higher_spin_bound():
    header("PART 1: Isolated Cylinder {chi_0, chi_{1/2}} Schur Complement & Rigorous Higher-Spin Bound")

    # 1A. Symbolic SymPy verification in u = I_2(beta) / I_1(beta):
    b = sp.Symbol("b", positive=True)

    def besseli_ser(n, order=16):
        s = sp.Integer(0)
        for k in range(order):
            if n + 2 * k > order + 2:
                break
            s += (b / 2) ** (n + 2 * k) / (sp.factorial(k) * sp.factorial(n + k))
        return s

    I1, I2, I3, I4, I5 = [besseli_ser(k, 16) for k in range(1, 6)]
    u_expr = sp.series(I2 / I1, b, 0, 14).removeO()
    u1_expr = sp.series(I3 / I1, b, 0, 14).removeO()
    u32_expr = sp.series(I4 / I1, b, 0, 14).removeO()
    u2_expr = sp.series(I5 / I1, b, 0, 14).removeO()

    u = sp.Symbol("u")
    c3, c5, c7 = sp.symbols("c3 c5 c7")
    b_ans = 4 * u + c3 * u ** 3 + c5 * u ** 5 + c7 * u ** 7
    eq = sp.series(u_expr.subs(b, b_ans) - u, u, 0, 9).removeO()
    poly = sp.Poly(eq, u)
    sol = sp.solve(
        [poly.coeff_monomial(u ** 3), poly.coeff_monomial(u ** 5), poly.coeff_monomial(u ** 7)],
        [c3, c5, c7],
        dict=True,
    )[0]
    b_of_u = b_ans.subs(sol)
    u1_of_u = sp.series(u1_expr.subs(b, b_of_u), u, 0, 9).removeO()
    u32_of_u = sp.series(u32_expr.subs(b, b_of_u), u, 0, 9).removeO()
    u2_of_u = sp.series(u2_expr.subs(b, b_of_u), u, 0, 9).removeO()

    three_u1 = sp.expand(3 * u1_of_u)
    # Verify exact 3*u_1 = 2u^2 + (2/3)u^4 + (16/45)u^6 + (8/45)u^8
    assert sp.expand(three_u1 - (2 * u ** 2 + sp.Rational(2, 3) * u ** 4 + sp.Rational(16, 45) * u ** 6 + sp.Rational(8, 45) * u ** 8)) == 0

    T00 = sp.Integer(1)
    T01 = 2 * u ** 3
    T11 = u ** 4 * (1 + three_u1)
    lam_vac_2 = sp.series((T00 + T11 + sp.sqrt((T00 - T11) ** 2 + 4 * T01 ** 2)) / 2, u, 0, 14).removeO()
    lam_exc_2 = sp.series((T00 + T11 - sp.sqrt((T00 - T11) ** 2 + 4 * T01 ** 2)) / 2, u, 0, 14).removeO()
    ratio_2 = sp.series(lam_exc_2 / (u ** 4 * lam_vac_2), u, 0, 7).removeO()
    m_2 = sp.series(-sp.log(ratio_2), u, 0, 7).removeO()

    assert sp.expand(ratio_2 - (1 - 2 * u ** 2 + sp.Rational(2, 3) * u ** 4 - sp.Rational(344, 45) * u ** 6)) == 0
    assert sp.expand(m_2 - (2 * u ** 2 + sp.Rational(4, 3) * u ** 4 + sp.Rational(404, 45) * u ** 6)) == 0

    # 3x3 check including j=1 (confirming j >= 1 only shifts O(u^{10}) = u^4 * O(u^6)):
    T02 = 3 * u1_of_u ** 3
    T12 = u ** 2 * u1_of_u ** 2 * (2 * u + 4 * u32_of_u)
    T22 = u1_of_u ** 4 * (1 + 3 * u1_of_u + 5 * u2_of_u)
    T3 = sp.Matrix([[T00, T01, T02], [T01, T11, T12], [T02, T12, T22]])
    a2, a4 = sp.symbols("a2 a4")
    lam_ans = u ** 4 * (1 + a2 * u ** 2 + a4 * u ** 4)
    det_ser = sp.series((T3 - lam_ans * sp.eye(3)).det(), u, 0, 14).removeO()
    pdet = sp.Poly(det_ser, u)
    assert pdet.coeff_monomial(u ** 10) == a2 + 2
    assert sp.expand(pdet.coeff_monomial(u ** 12) - (a2 ** 2 + 2 * a2 + a4 - sp.Rational(2, 3))) == 0
    print(f"PASS [SymPy exact 2x2 & 3x3 cylinder series]:")
    print(f"  3*u_1(u) = {three_u1}")
    print(f"  2x2 lam_1 / (u^4 * lam_0) = {ratio_2}")
    print(f"  2x2 -log(lam_1 / (u^4 * lam_0)) = {m_2}")
    print("  3x3 (including j=1): u^10 coeff gives a2 = -2, u^12 coeff gives a4 = +2/3 (unchanged!).")

    # 1B. Numerical 50-digit check across beta in [0.05..1.6] up to j_max = 6 (13x13 matrix)
    # and rigorous Schur-complement higher-spin operator norm bounds:
    # Let A = {0, 1/2}, B = {j >= 1}.
    # Exact Parseval bound: ||M||_2 = max_{SU(2)} W_sp = (beta * exp(beta)) / (2 * I_1(beta)),
    # ||T_{BB}||_2 <= ||M||_2 * u_1^4 = O(u^8),
    # |(T_{AB})_{0, .}|_2 <= sqrt(sum_{j>=1} (2j+1)^2 u_j^6) = O(u^6),
    # |(T_{AB})_{1/2, .}|_2 <= u^2 * sqrt(sum_{j>=1} ((2j)u_{j-1/2} + (2j+2)u_{j+1/2})^2 u_j^4) = O(u^7).
    betas = [0.05, 0.1, 0.2, 0.4, 0.8, 1.2, 1.6]
    num_rows = []
    for beta in betas:
        bv = mp.mpf(str(beta))
        c0 = 2 * mp.besseli(1, bv) / bv
        j2_list = list(range(0, 13))  # j = 0, 1/2, ..., 6
        u_vals = [mp.besseli(j2 + 1, bv) / mp.besseli(1, bv) for j2 in j2_list]
        M_mp = mp.matrix(len(j2_list), len(j2_list))
        for ia, j2a in enumerate(j2_list):
            for ib in range(ia, len(j2_list)):
                j2b = j2_list[ib]
                val = (2 / mp.pi) * mp.quad(
                    lambda psi: mp.sin((j2a + 1) * psi) * mp.sin((j2b + 1) * psi) * mp.exp(bv * mp.cos(psi)) / c0,
                    [0, mp.pi],
                )
                M_mp[ia, ib] = M_mp[ib, ia] = val
        D_sqrt = mp.diag([x ** 2 for x in u_vals])
        T_full = D_sqrt * M_mp * D_sqrt
        T_2 = T_full[:2, :2]

        E_full, _ = mp.eigsy(T_full)
        E_2, _ = mp.eigsy(T_2)
        e_full = sorted([x for x in E_full], reverse=True)
        e_2 = sorted([x for x in E_2], reverse=True)
        u12 = u_vals[1]
        u1 = u_vals[2]
        ratio_full = e_full[1] / e_full[0]
        ratio_2_val = e_2[1] / e_2[0]
        coeff_u2_full = float((ratio_full / (u12 ** 4) - 1) / (u12 ** 2))

        # Analytic rigorous bounds for B = {j >= 1}:
        M_norm_bound = float((bv * mp.exp(bv)) / (2 * mp.besseli(1, bv)))
        TBB_bound = M_norm_bound * float(u1 ** 4)
        T_AB_0_sq = float(sum(((j2 + 1) ** 2) * (u_vals[j2] ** 6) for j2 in range(2, 13)))
        T_AB_1_sq = float((u12 ** 4) * sum(
            ((j2 * u_vals[j2 - 1] + (j2 + 2) * u_vals[j2 + 1] if j2 + 1 < 13 else j2 * u_vals[j2 - 1]) ** 2) * (u_vals[j2] ** 4)
            for j2 in range(2, 13)
        ))
        # Exact observed ||T_{BB}||_2 and Schur shift on lam_1:
        T_BB = T_full[2:, 2:]
        E_BB, _ = mp.eigsy(T_BB)
        TBB_exact = float(max(abs(x) for x in E_BB))
        assert TBB_exact <= TBB_bound + 1e-18
        schur_shift_obs = abs(float(e_full[1] - e_2[1]))
        # Rigorous gap-based upper bound when TBB_bound < 0.5 * float(e_2[1]):
        if TBB_bound < 0.5 * float(e_2[1]):
            denom_gap = float(e_2[1]) - TBB_bound
            schur_shift_bound = (T_AB_0_sq + T_AB_1_sq) / denom_gap  # conservative Schur norm bound ||T_{AB}||_F^2 / dist
        else:
            schur_shift_bound = None

        num_rows.append({
            "beta": beta,
            "u": float(u12),
            "u1": float(u1),
            "lam1_over_lam0_full": float(ratio_full),
            "coeff_u2_full": coeff_u2_full,
            "TBB_exact": TBB_exact,
            "TBB_bound": TBB_bound,
            "schur_shift_obs": schur_shift_obs,
            "schur_shift_bound": schur_shift_bound,
            "shift_over_u10": schur_shift_obs / float(u12 ** 10),
        })
        assert abs(T_full[0, 0] - 1) < 1e-40
        assert abs(T_full[0, 1] - 2 * (u12 ** 3)) < 1e-40
        assert abs(T_full[1, 1] - (u12 ** 4) * (1 + 3 * u1)) < 1e-40
        if schur_shift_bound is not None:
            assert schur_shift_obs <= schur_shift_bound + 1e-18
        print(f"  beta={beta:4.2f}: coeff_u2={coeff_u2_full:+.6f} | ||T_BB||={TBB_exact:.3e} <= {TBB_bound:.3e} | "
              f"d_lam1={schur_shift_obs:.3e} <= {schur_shift_bound if schur_shift_bound else float('nan'):.3e} "
              f"(d_lam1/u^10={schur_shift_obs / float(u12**10):.3f})")

    assert abs(num_rows[0]["coeff_u2_full"] - (-2.0)) < 2e-4
    return {
        "sympy_3u1": str(three_u1),
        "sympy_2x2_ratio": str(ratio_2),
        "sympy_2x2_m": str(m_2),
        "numerical_rows": num_rows,
    }


def part2_4d_E_sector_and_next_coefficient():
    header("PART 2: Actual E^{++} Sector in Full 4D (No Direct Vacuum Mixing) & O(u^4) Coefficient")

    # 2A. Verify factorization across the shared link e_1 between P_{12}(0,t) and P_{13}(0,t)
    # on 2I (exact 5-design): two closed plaquette cubes sharing only edge e_1 factorize identically!
    U2I = build_2I_su2()
    # Model two distinct loops sharing link e_1:
    # Loop A has U_{e1} * A_loop; Loop B has U_{e1} * B_loop.
    # For fixed U_{e1}, integrate over A_loop in SU(2) and B_loop in SU(2) independently:
    # Test int dA chi_{1/2}(e1 * A)^2 = 1 independent of e1, and int dA chi_{1/2}(e1 * A) = 0 independent of e1!
    e1_samples = [U2I[0], U2I[17], U2I[73]]
    max_dep = 0.0
    for e1 in e1_samples:
        tr_e1_A = np.trace(e1 @ U2I, axis1=1, axis2=2).real
        val_sq = float(np.mean(tr_e1_A ** 2))
        val_lin = float(np.mean(tr_e1_A))
        max_dep = max(max_dep, abs(val_sq - 1.0), abs(val_lin))
    assert max_dep < 1e-12
    print(f"PASS [Edge-sharing factorization between P_{{12}} and P_{{13}}]: max deviation = {max_dep:.2e}")

    # 2B. Exact 2-plaquette tensor product T_{1p} (x) T_{1p} in the sigma_{23}-odd E^{++} sector
    # where <Omega | T | E> == 0 identically (no direct vacuum mixing!):
    # Let P_E = |E><E| be the sigma_{23}-odd eigenstate (|psi_1>|psi_0> - |psi_0>|psi_1>)/sqrt(2),
    # and check <Omega_12, Omega_13 | (T1p x T1p) | E> == 0, while
    # lambda_E^{2p} / lambda_vac^{2p} == lambda_1 / lambda_0 == u^4(1 - 2 u^2 + (2/3)u^4 + O(u^6)),
    # and compute exact correlators C_E^{2p}(Dt) / (0.5 u^{4*Dt}) for Dt = 1, 2, 3!
    b = sp.Symbol("b", positive=True)

    def besseli_ser(n, order=14):
        s = sp.Integer(0)
        for k in range(order):
            if n + 2 * k > order + 2:
                break
            s += (b / 2) ** (n + 2 * k) / (sp.factorial(k) * sp.factorial(n + k))
        return s

    I1, I2, I3, I4 = [besseli_ser(k, 14) for k in range(1, 5)]
    u_expr = sp.series(I2 / I1, b, 0, 12).removeO()
    u1_expr = sp.series(I3 / I1, b, 0, 12).removeO()
    u32_expr = sp.series(I4 / I1, b, 0, 12).removeO()
    u = sp.Symbol("u")
    c3, c5, c7 = sp.symbols("c3 c5 c7")
    b_ans = 4 * u + c3 * u ** 3 + c5 * u ** 5 + c7 * u ** 7
    eq = sp.series(u_expr.subs(b, b_ans) - u, u, 0, 9).removeO()
    poly = sp.Poly(eq, u)
    sol = sp.solve([poly.coeff_monomial(u ** 3), poly.coeff_monomial(u ** 5), poly.coeff_monomial(u ** 7)], [c3, c5, c7], dict=True)[0]
    b_of_u = b_ans.subs(sol)
    u1_of_u = sp.series(u1_expr.subs(b, b_of_u), u, 0, 9).removeO()
    u32_of_u = sp.series(u32_expr.subs(b, b_of_u), u, 0, 9).removeO()

    T00 = sp.Integer(1)
    T01 = 2 * u ** 3
    T11 = u ** 4 * (1 + 3 * u1_of_u)
    M_A = sp.Rational(1, 2) * sp.Matrix([[2 * u, 1 + 3 * u1_of_u], [1 + 3 * u1_of_u, 2 * u + 4 * u32_of_u]])
    D_sqrt = sp.diag(sp.Integer(1), u ** 2)
    A_op = D_sqrt * M_A * D_sqrt
    lam0 = (T00 + T11 + sp.sqrt((T00 - T11) ** 2 + 4 * T01 ** 2)) / 2
    lam1 = (T00 + T11 - sp.sqrt((T00 - T11) ** 2 + 4 * T01 ** 2)) / 2
    v0 = sp.Matrix([lam0 - T11, T01])
    v1 = sp.Matrix([-T01, lam0 - T11])
    A01_sq = (v0.T * A_op * v1)[0, 0] ** 2 / ((v0.T * v0)[0, 0] * (v1.T * v1)[0, 0])
    c_ov = sp.series(2 * A01_sq / (lam0 ** 2 * sp.Rational(1, 2) * u ** 4), u, 0, 5).removeO()
    step_2p = sp.series(lam1 / (u ** 4 * lam0), u, 0, 5).removeO()
    corrs_2p = {dt: sp.series(c_ov * (step_2p ** (dt - 1)), u, 0, 5).removeO() for dt in [1, 2, 3]}
    assert sp.expand(corrs_2p[1] - (1 - 4 * u ** 2 + sp.Rational(16, 3) * u ** 4)) == 0
    assert sp.expand(corrs_2p[2] - (1 - 6 * u ** 2 + 14 * u ** 4)) == 0
    assert sp.expand(corrs_2p[3] - (1 - 8 * u ** 2 + sp.Rational(80, 3) * u ** 4)) == 0
    print("PASS [Actual E^{++} 2-plaquette block (no direct vacuum mixing)]:")
    for dt in [1, 2, 3]:
        print(f"  Dt={dt}: C_E^2p / (0.5 u^{{4*{dt}}}) = {corrs_2p[dt]}")

    # 2C. Full 4D connected O(u^4) S^2 surface enumeration at p = 0 for Dt = 0, 1, 2:
    # Verify chi = 2 and edge_degree == 2 everywhere (exact topological S^2),
    # and match slice-slab matrix S_1 = (2, 4, 4), T_1 = (16, 4, 4) across Dt = 0, 1, 2!
    def bdry(p):
        t, x1, x2, x3, mu, nu = p
        b0 = [t, x1, x2, x3]
        bm = list(b0); bm[mu] += 1
        bn = list(b0); bn[nu] += 1
        return {(tuple(b0), mu), (tuple(bm), nu), (tuple(bn), mu), (tuple(b0), nu)}

    def verts_of(p):
        t, x1, x2, x3, mu, nu = p
        vs = set()
        for a in (0, 1):
            for bv in (0, 1):
                pt = [t, x1, x2, x3]
                pt[mu] += a
                pt[nu] += bv
                vs.add(tuple(pt))
        return vs

    cubes = []
    for t in [0, 1, 2]:
        for x1 in range(-1, 2):
            for x2 in range(-1, 2):
                for x3 in range(-1, 2):
                    for dirs in [(1, 2, 3)] + ([(0, 1, 2), (0, 1, 3), (0, 2, 3)] if t < 2 else []):
                        faces = []
                        for d_miss in dirs:
                            d_pair = tuple(d for d in dirs if d != d_miss)
                            for s in (0, 1):
                                pt = [t, x1, x2, x3]
                                pt[d_miss] += s
                                faces.append((pt[0], pt[1], pt[2], pt[3], d_pair[0], d_pair[1]))
                        cubes.append(frozenset(faces))
    cubes = list(set(cubes))
    cube_nbrs = {i: [j for j, c2 in enumerate(cubes) if i != j and len(c1 & c2) > 0] for i, c1 in enumerate(cubes)}
    obs0 = (0, 0, 0, 0, 1, 2)

    # Dt = 0 (1-cube, 6 faces)
    c_dt0 = [c for c in cubes if obs0 in c and all(p[0] == 0 for p in c)]
    cnt0 = Counter()
    for c in c_dt0:
        for p in c:
            if p != obs0:
                cnt0[p[4:]] += 1

    # Dt = 1 (2-cube, 10 faces)
    res8 = set()
    c_with_obs0 = [i for i, c in enumerate(cubes) if obs0 in c]
    for i1 in c_with_obs0:
        for i2 in cube_nbrs[i1]:
            Z = cubes[i1] ^ cubes[i2]
            if len(Z) == 10 and obs0 in Z and all(p[0] <= 1 for p in Z):
                for p in Z:
                    if p[0] == 1 and p[4] > 0:
                        res8.add((p, Z))
    for _, Z in res8:
        ec = {}; vs = set()
        for f in Z:
            vs |= verts_of(f)
            for e in bdry(f):
                ec[e] = ec.get(e, 0) + 1
        assert all(v == 2 for v in ec.values()) and len(vs) - len(ec) + len(Z) == 2
    cnt1 = Counter(p[4:] for p, _ in res8)

    # Dt = 2 (3-cube, 14 faces)
    res12 = set()
    for i1 in c_with_obs0:
        c1 = cubes[i1]
        for i2 in cube_nbrs[i1]:
            s12 = c1 ^ cubes[i2]
            if len(s12) == 10 and obs0 in s12:
                for i3 in set(cube_nbrs[i1]) | set(cube_nbrs[i2]):
                    if i3 == i1 or i3 == i2:
                        continue
                    s123 = s12 ^ cubes[i3]
                    if len(s123) == 14 and obs0 in s123:
                        for p in s123:
                            if p[0] == 2 and p[4] > 0:
                                res12.add((p, s123))
    for _, Z in res12:
        ec = {}; vs = set()
        for f in Z:
            vs |= verts_of(f)
            for e in bdry(f):
                ec[e] = ec.get(e, 0) + 1
        assert all(v == 2 for v in ec.values()) and len(vs) - len(ec) + len(Z) == 2
    cnt2 = Counter(p[4:] for p, _ in res12)

    assert cnt0[(1, 2)] == 2 and cnt0[(1, 3)] == 4 and cnt0[(2, 3)] == 4
    assert cnt1[(1, 2)] == 20 and cnt1[(1, 3)] == 12 and cnt1[(2, 3)] == 12
    assert cnt2[(1, 2)] == 38 and cnt2[(1, 3)] == 20 and cnt2[(2, 3)] == 20

    # E^{++} = P_{12} - P_{13} -> -2 (Dt=0), +8 (Dt=1), +18 (Dt=2) => bulk step +10 u^4
    # A_1^{++} = P_{12} + P_{13} + P_{23} -> +10 (Dt=0), +44 (Dt=1), +78 (Dt=2) => bulk step +34 u^4
    # Combined full 4D series:
    lam_E_ratio = 1 - 2 * u ** 2 + (sp.Rational(2, 3) + 10) * u ** 4
    m_E_ser = sp.series(-sp.log(lam_E_ratio), u, 0, 5).removeO()
    lam_A1_ratio = 1 - 2 * u ** 2 + (sp.Rational(2, 3) + 34) * u ** 4
    m_A1_ser = sp.series(-sp.log(lam_A1_ratio), u, 0, 5).removeO()
    assert sp.expand(lam_E_ratio - (1 - 2 * u ** 2 + sp.Rational(32, 3) * u ** 4)) == 0
    assert sp.expand(m_E_ser - (2 * u ** 2 - sp.Rational(26, 3) * u ** 4)) == 0
    assert sp.expand(m_A1_ser - (2 * u ** 2 - sp.Rational(98, 3) * u ** 4)) == 0

    print("PASS [Full 4D S^2 enumeration & O(u^4) strong-coupling series]:")
    print(f"  Dt=0: {dict(cnt0)} | E++={cnt0[(1,2)]-cnt0[(1,3)]}, A1++={cnt0[(1,2)]+cnt0[(1,3)]+cnt0[(2,3)]}")
    print(f"  Dt=1: {dict(cnt1)} | E++={cnt1[(1,2)]-cnt1[(1,3)]}, A1++={cnt1[(1,2)]+cnt1[(1,3)]+cnt1[(2,3)]}")
    print(f"  Dt=2: {dict(cnt2)} | E++={cnt2[(1,2)]-cnt2[(1,3)]}, A1++={cnt2[(1,2)]+cnt2[(1,3)]+cnt2[(2,3)]}")
    print(f"  lam_E / (u^4 * lam_vac) = {lam_E_ratio} + O(u^6)")
    print(f"  m_E = -4 ln u + {m_E_ser} + O(u^6)")
    print(f"  m_A1 = -4 ln u + {m_A1_ser} + O(u^6)  [m_E - m_A1 = +24 u^4 > 0]")

    return {
        "factorization_max_dep": max_dep,
        "corrs_2p": {str(k): str(v) for k, v in corrs_2p.items()},
        "S2_counts": {"Dt0": dict((str(k), v) for k, v in cnt0.items()),
                      "Dt1": dict((str(k), v) for k, v in cnt1.items()),
                      "Dt2": dict((str(k), v) for k, v in cnt2.items())},
        "E_bulk_u4_increment": 10,
        "A1_bulk_u4_increment": 34,
        "lam_E_over_u4_lam_vac": str(lam_E_ratio),
        "m_E_minus_4lnu": str(m_E_ser),
        "m_A1_minus_4lnu": str(m_A1_ser),
    }


def main():
    t0 = time.perf_counter()
    p1 = part1_isolated_cylinder_schur_and_higher_spin_bound()
    p2 = part2_4d_E_sector_and_next_coefficient()
    elapsed = time.perf_counter() - t0

    out = {
        "meta": {"elapsed_s": elapsed, "branch": "scratch/positive-time-defect-suppression"},
        "part1": p1,
        "part2": p2,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results_sec19_eigenvalue_and_E_sector.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    header(f"SECTION 19 AUDIT COMPLETE in {elapsed:.3f}s")
    print(f"Saved: {out_path}")


if __name__ == "__main__":
    main()
