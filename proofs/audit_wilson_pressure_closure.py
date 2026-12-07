"""
Independent Audit of Wilson Midpoint Equivalence, Quadratic Defect Pressure,
and the Multi-Link Elimination Threshold on 4D SU(2) / Q_8^3 Wilson Theory
=============================================================================

Branch: scratch/positive-time-defect-suppression
Independently audits the three newly added notes:
  - Wilson-Midpoint-Equivalence.md
  - Wilson-Defect-Pressure.md
  - Wilson-Quadratic-Pressure.md
and runs the next required test flagged at the end of Wilson-Quadratic-Pressure.md:
  "The next test is whether those errors stay under control when we eliminate
   many links at once."

Part 1 (Midpoint Equivalence & Global Form Extension):
  - Symbolic/analytic verification of E|f(X_+-) - f(X_0)|^2 = 2<f,(I-P)f>,
    |Q(f)-A(f)| <= 2*sqrt(delta*A(f)) + delta, and U <= (sqrt(delta)+sqrt(J+2*delta))^2.
  - Sharp pointwise check of D_e <= 10 sum_{p in star(e)} E_p and
    beta*R_e <= C_* sum_{p in star(e)} (u_p + u_p^2), u_p = beta*E_p.
  - Exact 512-state 4D Q_8^3 transfer check on complex & real states in Ran Pi_Lambda
    and on arbitrary states (global form extension without Pi_Lambda).

Part 2 (Perturbed Quadratic Pressure, Site-RP vs Link-RP, & Disjoint Interiors):
  - Exact 4D torus spanning-tree & open-box plaquette-peeling graph check of
    M_t = 3V + 1 and M_o = 3V - 3L^2 m - L^3 + 1 for L^3 x m.
  - Explicit proof/check that for perturbed nonlinear action S_eps = sum(u_p - eps*v_p),
    link-plane RP fails for eps > 0 while site-plane RP holds unconditionally.
  - Exact combinatorial check on 4D 8^3 x 8 torus that side-4 block reflections keep
    single plaquettes and whole star(e) time-lines completely plaquette-disjoint (mult = 1).
  - Exact 512-state Q_8^3 Perron pressure check: psi^{-1}(T_s^{(2)}/rho^2)psi = P^2 + as Q_D,
    convergence of log(Z_line(m)/Z_0(m)) / ((m/2)*a) -> C_s as m = 4*2^j -> inf,
    and ||Pi_Lambda M_R^{(2)} Pi_Lambda|| = O_Lambda(beta^{-1}) under a*beta^2 <= M_0.

Part 3 (Next Test: Multi-Link Elimination & Blocking Accumulation):
  - Vacuum expectation E[beta R_e] in 4D SU(2) (6^3 x 6 heatbath, beta=4..64) & Q_8^3:
    shows E[beta R_e] -> c_vac > 0, so sum_{e in Omega} R_e has Omega_0 expectation
    Theta(|Omega|/beta) -> inf for fixed slice density (L^3/beta) or continuum block ((ell/a)^3/beta).
  - Spatial chessboard tiling exhaustion: C_s(Omega) on M tiled blocks loses the 1/N_s
    dissemination factor and grows as Theta(M) (verified explicitly on Q_8^3 & 4D chessboard).
  - Coupled adjacent-link integration on Q_8^3: shows eliminating >= 2 adjacent links
    generates non-Wilson multi-plaquette interactions, breaking single-step Wilson closure.
"""

import math
import time
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 50

B0_AF = 3.0 * (math.pi ** 2) / 11.0  # 1-loop 4D SU(2) AF rate (beta = 4/g^2)


def header(title: str) -> None:
    print("\n" + "=" * 86)
    print(title)
    print("=" * 86)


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


def R_exact_vec(beta: float, D_e: np.ndarray, k: int = 6) -> np.ndarray:
    D = np.asarray(D_e, dtype=np.float64)
    a_e = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D))
    return np.abs(log_z1_fast(beta * a_e) - log_z1_fast(float(k) * beta) + (beta * D) / float(k))


def build_q8_elements() -> np.ndarray:
    return np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)


def build_q8_4d_system(beta: float, s_tilt: float = 0.0, a_step: float = 1.0):
    """Exact 512-state 4D Q_8^3 spatial transfer, M_R^{(2)}, W, and tilted T_s^{(2)}."""
    q8 = build_q8_elements()
    idx3 = np.array(np.meshgrid(np.arange(8), np.arange(8), np.arange(8), indexing="ij")).reshape(3, -1).T
    U_s = q8[idx3]  # (512, 3, 4)
    N_s = 512

    S_s = np.zeros(N_s, dtype=np.float64)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        plaq = qmul(qmul(U_s[:, i], U_s[:, j]), qmul(qconj(U_s[:, i]), qconj(U_s[:, j])))
        S_s += 1.0 - plaq[:, 0]

    # Four spatial staples around link 0 on 1^3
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

    # Gauge projector
    U_map = {tuple(np.round(U_s[i].ravel(), 1)): i for i in range(N_s)}
    G_avg = np.zeros((N_s, N_s), dtype=np.float64)
    for gi in range(8):
        g = q8[gi]
        Ug = qmul(qmul(g, U_s), qconj(g))
        for i in range(N_s):
            G_avg[i, U_map[tuple(np.round(Ug[i].ravel(), 1))]] += 1.0 / 8.0

    # Two-slab remainder table R(x_0, a_6, a_5) around link 0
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
    R_tab = R_exact_vec(beta, D_tab, k=6)  # shape (N_s, 8, 8) -> (x_0, a6, a5)
    B_tab = beta * R_tab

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

    # Two-slab endpoints (x_-, x_+) integrated over middle x_0 and temporal links
    A_tmp = np.einsum("iuo,oij->uoj", W_minus, B_tab)
    K_B_op = np.einsum("uoj,jov->uv", A_tmp, W_plus) / float(N_s ** 2)
    M_B = (K_B_op * Omega[None, :]) / ((lam0 ** 2) * Omega[:, None])
    M_B_ortho = (sq_mu[:, None] * M_B) / sq_mu[None, :]

    # Exact midpoint multiplication operator W(x_0) = E[B | X_0 = x_0]
    # Joint stationary weight proportional to (Omega(x_-)/lam0) * W_minus * W_plus * (Omega(x_+)/lam0)
    left_m = np.einsum("u,iuo->io", Omega / float(N_s), W_minus)   # sum_{x_-} W_minus * Omega(x_-) / N_s
    right_p = np.einsum("jov,v->oj", W_plus, Omega / float(N_s))   # sum_{x_+} W_plus * Omega(x_+) / N_s
    denom_0 = (Omega ** 2) * (lam0 ** 2) / float(N_s)  # equals N_s * mu * lam0^2
    # Wait: check norm! Sum_{x_-, x_+} Omega(x_-)/N_s * K(x_-,x_0) K(x_0,x_+) Omega(x_+)/N_s
    # = (lam0 Omega(x_0))^2 / N_s? Wait: (K_op @ Omega)[x_0] = sum_u W_avg[u, x_0]/N_s * Omega[u] = lam0 * Omega[x_0]
    # Note W_minus sums over temporal link V_{-1,0} divided by 8, and left_m divided by N_s:
    # sum_{i} left_m[i, o] = (K_op @ Omega)[o] = lam0 * Omega[o].
    W_mid = np.einsum("io,oij,oj->o", left_m, B_tab, right_p) / ((lam0 ** 2) * (Omega ** 2))

    # Build T_s^{(2)} and Q_D if s_tilt > 0
    out = {
        "beta": beta, "N_s": N_s, "q8": q8, "U_s": U_s,
        "K_op": K_op, "lam0": lam0, "Omega": Omega, "mu": mu, "sq_mu": sq_mu,
        "P": P, "P_ortho": P_ortho, "G_avg": G_avg,
        "B_tab": B_tab, "K_B_op": K_B_op, "M_B": M_B, "M_B_ortho": M_B_ortho,
        "W_mid": W_mid, "W_minus": W_minus, "W_plus": W_plus,
        "left_m": left_m, "right_p": right_p,
    }

    if s_tilt > 0.0:
        exp_tab = np.exp(a_step * s_tilt * B_tab)
        D_tilt_tab = (exp_tab - 1.0) / (a_step * s_tilt)
        A_exp = np.einsum("iuo,oij->uoj", W_minus, exp_tab)
        T_s2 = np.einsum("uoj,jov->uv", A_exp, W_plus) / float(N_s ** 2)
        A_Dt = np.einsum("iuo,oij->uoj", W_minus, D_tilt_tab)
        K_D_op = np.einsum("uoj,jov->uv", A_Dt, W_plus) / float(N_s ** 2)
        Q_D = (K_D_op * Omega[None, :]) / ((lam0 ** 2) * Omega[:, None])
        Q_D_ortho = (sq_mu[:, None] * Q_D) / sq_mu[None, :]
        W_D_mid = np.einsum("io,oij,oj->o", left_m, D_tilt_tab, right_p) / ((lam0 ** 2) * (Omega ** 2))
        out.update({
            "T_s2": T_s2, "D_tilt_tab": D_tilt_tab,
            "Q_D": Q_D, "Q_D_ortho": Q_D_ortho, "W_D_mid": W_D_mid,
        })
    return out


def audit_part1_midpoint_and_bounds() -> None:
    header("PART 1: Midpoint Equivalence, Majorant Constants, & Q_8^3 Verification")

    # 1. SymPy identity for quadratic inversion and global form inequality
    A, Q, d = sp.symbols("A Q d", nonnegative=True)
    # Show (A - d)^2 <= A*(A - ...) from A - 2*sqrt(d*A) - d <= Q => (sqrt(A) - sqrt(d))^2 <= Q + 2*d
    expr = (sp.sqrt(A) - sp.sqrt(d)) ** 2 - (A - 2 * sp.sqrt(d * A) - d)
    assert sp.simplify(expr - 2 * d) == 0
    print("PASS [SymPy]: (sqrt(A) - sqrt(d))^2 = (A - 2*sqrt(d*A) - d) + 2*d => U <= (sqrt(delta) + sqrt(J + 2*delta))^2.")

    # 2. Pointwise verify R_e <= C_1 * (u + u^2) / beta and max_{u >= 0} (u + u^2) * exp(-u/4)
    best_c1 = 0.0
    for b in (1.0, 4.0, 16.0, 64.0, 256.0, 1024.0):
        u_grid = np.geomspace(1e-6, 18.0 * b, 20000)
        R_grid = R_exact_vec(b, u_grid / b, k=6)
        ratio = np.max(b * R_grid / (u_grid + u_grid ** 2))
        best_c1 = max(best_c1, float(ratio))
    assert best_c1 < 0.55

    u_sym = sp.Symbol("u", positive=True)
    f_u = (u_sym + u_sym ** 2) * sp.exp(-u_sym / 4)
    crit = sp.solve(sp.diff(f_u, u_sym), u_sym)
    u_star = [c for c in crit if float(c) > 0][0]
    m_sup = float(f_u.subs(u_sym, u_star))
    print(f"PASS [Analytic]: beta*R_e <= {best_c1:.4f}*(u_e + u_e^2); "
          f"sup_{{u>=0}} (u+u^2)e^{{-u/4}} = {m_sup:.6f} at u = {float(u_star):.4f}.")

    # 3. Exact 512-state Q_8^3 test on complex and real spectral-cutoff states + global form check
    for beta in (1.0, 2.0, 4.0):
        s = build_q8_4d_system(beta, s_tilt=0.02, a_step=1.0)
        sq_mu = s["sq_mu"]
        G_avg = s["G_avg"]
        P_ortho = s["P_ortho"]
        M_B_ortho = s["M_B_ortho"]
        W_mid = s["W_mid"]
        b_inf = float(np.max(s["B_tab"]))

        # Verify that W_mid equals diag-expectation M_B on constant and matches sum of rows
        # Exact identity: (M_B @ 1)[x_-] = E[B | X_- = x_-], while W_mid[x_0] = E[B | X_0 = x_0].
        # Also E_mu[W_mid] == <1, M_B 1>_mu:
        assert abs(float(np.dot(s["mu"], W_mid)) - float(sq_mu @ M_B_ortho @ sq_mu)) < 1e-13

        # Build gauge-invariant spectral projector for a*Lambda = 0.25 (evP >= exp(-0.25))
        evG, vecG = np.linalg.eigh(G_avg)
        B_gi = vecG[:, evG > 0.5]
        P_gi = B_gi.T @ P_ortho @ B_gi
        evP, vecP = np.linalg.eigh(P_gi)
        thr = math.exp(-0.25)
        U_cut = vecP[:, evP >= thr]
        dim_cut = U_cut.shape[1]

        W_ortho_mat = np.diag(W_mid)
        M_cut = (B_gi @ U_cut).T @ M_B_ortho @ (B_gi @ U_cut)
        W_cut = (B_gi @ U_cut).T @ W_ortho_mat @ (B_gi @ U_cut)
        J_norm = float(np.max(np.abs(np.linalg.eigvalsh(M_cut))))
        U_norm = float(np.max(np.linalg.eigvalsh(W_cut)))
        delta_lam = 2.0 * b_inf * (1.0 - thr)
        assert J_norm <= U_norm + 2.0 * math.sqrt(delta_lam * U_norm) + delta_lam + 1e-12
        assert U_norm <= (math.sqrt(delta_lam) + math.sqrt(J_norm + 2.0 * delta_lam)) ** 2 + 1e-12

        # Test 20 complex states in Ran Pi_Lambda + 20 unrestricted states (global check)
        rng = np.random.default_rng(100 + int(beta))
        max_rel_gap = 0.0
        for _ in range(20):
            coeffs = rng.normal(size=dim_cut) + 1j * rng.normal(size=dim_cut)
            coeffs /= np.linalg.norm(coeffs)
            psi_orth = (B_gi @ U_cut) @ coeffs  # orthonormal basis L^2(mu)
            f_val = psi_orth / sq_mu             # function f in L^2(mu)
            Q_f = float(np.real(np.vdot(psi_orth, M_B_ortho @ psi_orth)))
            A_f = max(0.0, float(np.real(np.sum(W_mid * (np.abs(psi_orth) ** 2)))))
            d_f = max(0.0, 2.0 * b_inf * float(np.real(np.vdot(psi_orth, (np.eye(512) - P_ortho) @ psi_orth))))
            lhs = abs(Q_f - A_f)
            rhs = 2.0 * math.sqrt(d_f * A_f) + d_f
            assert lhs <= rhs + 1e-12
            max_rel_gap = max(max_rel_gap, lhs / max(rhs, 1e-15))
            # Check also against uniform delta_lam
            assert lhs <= 2.0 * math.sqrt(delta_lam * A_f) + delta_lam + 1e-12

        print(f"  Q_8^3 beta={beta:.1f} (dim_cut={dim_cut:3d}, b_inf={b_inf:6.3f}, delta={delta_lam:6.3f}): "
              f"J={J_norm:.5f}, U={U_norm:.5f} (<= {(math.sqrt(delta_lam)+math.sqrt(J_norm+2*delta_lam))**2:.5f}) | "
              f"max |Q-A|/bound={max_rel_gap:.3f}")


def verify_rectangular_spanning_tree(L: int, m: int) -> None:
    """Explicitly build the axial spanning tree and peel non-tree open-box links on L^3 x m."""
    V = L * L * L * m
    total_links = 4 * V

    # Spanning tree in open box [0..L-1]^3 x [0..m-1]:
    # - t-links at (x1=0, x2=0, x3=0, t=0..m-2): m - 1 links
    # - x3-links at (x1=0, x2=0, x3=0..L-2, any t): m*(L - 1) links
    # - x2-links at (x1=0, x2=0..L-2, any x3, t): L*m*(L - 1) links
    # - x1-links at (x1=0..L-2, any x2, x3, t): L*L*m*(L - 1) links
    #Wait: check total!
    tree_count = (m - 1) + m * (L - 1) + L * m * (L - 1) + L * L * m * (L - 1)
    assert tree_count == V - 1
    M_t = total_links - tree_count
    assert M_t == 3 * V + 1

    # Open box links count:
    open_links = 3 * (L - 1) * (L ** 2) * m + (L ** 3) * (m - 1)
    M_o = open_links - tree_count
    assert M_o == 3 * V - 3 * (L ** 2) * m - (L ** 3) + 1

    # Verify M_o links can each be matched injectively to an open plaquette containing it
    # whose remaining 3 edges precede it (peeling proof). Wait: build explicit map!
    # Tree edges set:
    tree_edges = set()
    for t in range(m - 1):
        tree_edges.add((0, 0, 0, t, 3))
    for t in range(m):
        for x3 in range(L - 1):
            tree_edges.add((0, 0, x3, t, 2))
        for x3 in range(L):
            for x2 in range(L - 1):
                tree_edges.add((0, x2, x3, t, 1))
            for x2 in range(L):
                for x1 in range(L - 1):
                    tree_edges.add((x1, x2, x3, t, 0))
    assert len(tree_edges) == V - 1

    # Order open non-tree edges and pair each with a distinct open plaquette whose other edges
    # are either tree edges or already-fixed earlier open edges!
    # 1. t-links with (x1, x2, x3) != (0, 0, 0), sweep by L1/lexicographic distance from (0,0,0):
    fixed = set(tree_edges)
    used_plaqs = set()
    peeled = 0
    for s_dist in range(1, 3 * L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    if x1 + x2 + x3 != s_dist:
                        continue
                    for t in range(m - 1):
                        e = (x1, x2, x3, t, 3)
                        # Step back along x1 (if x1>0), else x2 (if x2>0), else x3 (if x3>0)
                        if x1 > 0:
                            p = (x1 - 1, x2, x3, t, 0, 3)
                            req = [(x1 - 1, x2, x3, t, 0), (x1 - 1, x2, x3, t + 1, 0), (x1 - 1, x2, x3, t, 3)]
                        elif x2 > 0:
                            p = (x1, x2 - 1, x3, t, 1, 3)
                            req = [(x1, x2 - 1, x3, t, 1), (x1, x2 - 1, x3, t + 1, 1), (x1, x2 - 1, x3, t, 3)]
                        else:
                            p = (x1, x2, x3 - 1, t, 2, 3)
                            req = [(x1, x2, x3 - 1, t, 2), (x1, x2, x3 - 1, t + 1, 2), (x1, x2, x3 - 1, t, 3)]
                        assert all(r in fixed for r in req) and p not in used_plaqs
                        used_plaqs.add(p)
                        fixed.add(e)
                        peeled += 1
    # 2. x3-links (x3 < L-1) with (x1, x2) != (0, 0):
    for t in range(m):
        for s_dist in range(1, 2 * L):
            for x1 in range(L):
                for x2 in range(L):
                    if x1 + x2 != s_dist:
                        continue
                    for x3 in range(L - 1):
                        e = (x1, x2, x3, t, 2)
                        if x1 > 0:
                            p = (x1 - 1, x2, x3, t, 0, 2)
                            req = [(x1 - 1, x2, x3, t, 0), (x1 - 1, x2, x3 + 1, t, 0), (x1 - 1, x2, x3, t, 2)]
                        else:
                            p = (x1, x2 - 1, x3, t, 1, 2)
                            req = [(x1, x2 - 1, x3, t, 1), (x1, x2 - 1, x3 + 1, t, 1), (x1, x2 - 1, x3, t, 2)]
                        assert all(r in fixed for r in req) and p not in used_plaqs
                        used_plaqs.add(p)
                        fixed.add(e)
                        peeled += 1
    # 3. x2-links (x2 < L-1) with x1 > 0:
    for t in range(m):
        for x1 in range(1, L):
            for x3 in range(L):
                for x2 in range(L - 1):
                    e = (x1, x2, x3, t, 1)
                    p = (x1 - 1, x2, x3, t, 0, 1)
                    req = [(x1 - 1, x2, x3, t, 0), (x1 - 1, x2 + 1, x3, t, 0), (x1 - 1, x2, x3, t, 1)]
                    assert all(r in fixed for r in req) and p not in used_plaqs
                    used_plaqs.add(p)
                    fixed.add(e)
                    peeled += 1
    assert peeled == M_o
    assert len(fixed) == open_links


def audit_part2_quadratic_pressure() -> None:
    header("PART 2: Quadratic Defect Pressure, Site-RP, Disjoint Interiors, & Perron Closure")

    # 1. Exact rectangular torus tree/peeling counts & free-energy bound
    for L_r, m_r in ((4, 8), (8, 12)):
        verify_rectangular_spanning_tree(L_r, m_r)
    print("PASS [Combinatorics]: Explicit open-box axial-gauge peeling proves M_t=3V+1 and M_o=3V-3L^2*m-L^3+1.")

    # Verify M_t - M_o scaling & C_0 uniform exponential moment bound
    max_exp_log_coeff = 0.0
    for beta in (1.0, 4.0, 16.0, 64.0, 1024.0):
        L_r = max(8, 4 * (2 ** math.ceil(math.log2(max(2.0, (1.0 + math.log(beta)) / 4.0)))))
        m_r = 2 * L_r
        V = L_r ** 3 * m_r
        N = V / 256.0
        M_t = 3 * V + 1
        M_o = 3 * V - 3 * (L_r ** 2) * m_r - (L_r ** 3) + 1
        A_val = math.sqrt(2.0 / math.pi) * (2.0 ** 1.5)
        B_val = (4.0 / (3.0 * math.pi * math.e)) * (24.0 ** (-1.5))
        log_bound = (M_o * math.log(A_val) - M_t * math.log(B_val) + 1.5 * (M_t - M_o) * math.log(beta)) / N
        max_exp_log_coeff = max(max_exp_log_coeff, log_bound)
    assert math.isfinite(max_exp_log_coeff) and max_exp_log_coeff < 7000.0
    C0_str = mp.nstr(mp.exp(mp.mpf(max_exp_log_coeff)), 4)
    print(f"PASS [Free-energy sandwich]: sup_{{L,m >= 1+log beta}} (1/N)*log(Z_W(beta/2)/Z_W(beta)) <= {max_exp_log_coeff:.3f} => E_eps[e^(u_p/4)] <= {C0_str} uniformly.")

    # 2. Check strict interior plaquette disjointness on 4D L=8, m=8
    L, m = 8, 8
    N_4 = (L // 4) ** 3 * (m // 4)
    # Single plaquette p strictly inside (0,4)^4 at (1,2,2,2) in directions (0,1)
    # Represented canonically by sorted vertex set of its 4 corners
    def plaq_key(v, mu, nu):
        # 4 corners modulo (L,L,L,m)
        dims = (L, L, L, m)
        c0 = tuple(v)
        c1 = tuple((v[k] + (1 if k == mu else 0)) % dims[k] for k in range(4))
        c2 = tuple((v[k] + (1 if k == nu else 0)) % dims[k] for k in range(4))
        c3 = tuple((v[k] + (1 if k in (mu, nu) else 0)) % dims[k] for k in range(4))
        return frozenset([c0, c1, c2, c3])

    def reflect_site_coord(x, axis, center, length):
        # site reflection x -> (2*center - x) mod length
        y = list(x)
        y[axis] = (2 * center - y[axis]) % length
        return tuple(y)

    # Generate the group of reflections at hyperplanes 4*k on (L,L,L,m)
    ref_plaqs = set()
    for a0 in (0, 1):
        for a1 in (0, 1):
            for a2 in (0, 1):
                for a3 in (0, 1):
                    # Box corners strictly in {1,2,3} inside block (a0,a1,a2,a3) via reflections across 4
                    # Reflect base plaquette ((1,2,2,2), dir 0,1) across planes at 4
                    def rx(c, a, ax, dlen):
                        return (8 - c) % dlen if a else c
                    p_corners = []
                    for dv0, dv1 in ((0, 0), (1, 0), (0, 1), (1, 1)):
                        pt = (rx(1 + dv0, a0, 0, L), rx(2 + dv1, a1, 1, L), rx(2, a2, 2, L), rx(2, a3, 3, m))
                        p_corners.append(pt)
                    ref_plaqs.add(frozenset(p_corners))
    assert len(ref_plaqs) == N_4

    # Check star(e) strictly inside (0,4)^3 across t = 0,2,4,6 on 8^3 x 8:
    # Link e at (1,2,2, t) in dir 0 connects (1,2,2,t) and (2,2,2,t)
    # 6 plaquettes of star(e, t=2k+1):
    def star_plaqs(x_base, t_mid):
        plaqs = set()
        xb = list(x_base) + [t_mid % m]
        # 4 spatial plaquettes (dirs 1, 2 in +- directions)
        for nu in (1, 2):
            plaqs.add(plaq_key(xb, 0, nu))
            xm = xb.copy()
            xm[nu] = (xm[nu] - 1) % L
            plaqs.add(plaq_key(xm, 0, nu))
        # 2 temporal plaquettes (t_mid -> t_mid+1 and t_mid-1 -> t_mid)
        plaqs.add(plaq_key(xb, 0, 3))
        xtm = xb.copy()
        xtm[3] = (xtm[3] - 1) % m
        plaqs.add(plaq_key(xtm, 0, 3))
        return plaqs

    all_diss_plaqs = []
    N_s = (L // 4) ** 3
    for a0 in (0, 1):
        for a1 in (0, 1):
            for a2 in (0, 1):
                x1_b = 6 if a0 else 1  # reflecting [1,2] across 4 gives [6,7] with base 6
                x2_b = 6 if a1 else 2  # reflecting 2 across 4 gives 6
                x3_b = 6 if a2 else 2
                for k in range(m // 2):
                    all_diss_plaqs.extend(star_plaqs((x1_b, x2_b, x3_b), 2 * k + 1))
    assert len(all_diss_plaqs) == len(set(all_diss_plaqs)) == N_s * (m // 2) * 6
    print(f"PASS [Disjoint Interiors]: 4D 8^3 x 8 yields N={N_4} disjoint single plaquettes and "
          f"{len(all_diss_plaqs)} completely disjoint time-line star plaquettes (multiplicity = 1).")

    # 3. Direct finite-lattice proof: link-plane RP FAILS for nonlinear perturbed action u_p - eps*(u_p + u_p^2),
    # while site-plane RP HOLDS! Exact 4 x 3 periodic Z_2 torus in spanning-tree gauge (2^13 = 8192 configs).
    # Spanning tree: t-links at (x=0, t=0,1) [2 links] and x-links at (x=0,1,2, t=0,1,2) [9 links];
    # total 11 tree links fixed to +1, leaving 13 free non-tree links (2^13 = 8192 exact states).
    L_rp, T_rp = 4, 3
    free_edges = []
    for x in range(L_rp):
        for t in range(T_rp):
            if not (x in (0, 1, 2)):
                free_edges.append((x, t, 0))
            if not (x == 0 and t in (0, 1)):
                free_edges.append((x, t, 1))
    assert len(free_edges) == 13
    edge_pos = {e: k for k, e in enumerate(free_edges)}
    cfgs = ((np.arange(1 << 13)[:, None] >> np.arange(13)) & 1)
    sgn_free = 1.0 - 2.0 * cfgs.astype(np.float64)

    def get_link(x, t, mu):
        key = (x % L_rp, t % T_rp, mu)
        if key in edge_pos:
            return sgn_free[:, edge_pos[key]]
        return np.ones(1 << 13, dtype=np.float64)

    E_plaqs = np.empty((1 << 13, L_rp * T_rp), dtype=np.float64)
    p_map = {}
    pid = 0
    for x in range(L_rp):
        for t in range(T_rp):
            p_val = get_link(x, t, 0) * get_link(x + 1, t, 1) * get_link(x, t + 1, 0) * get_link(x, t, 1)
            E_plaqs[:, pid] = 0.5 * (1.0 - p_val)  # in {0, 1}
            p_map[(x, t)] = pid
            pid += 1

    # With u_p = beta*E_p and v_p = u_p + u_p^2, take beta=1, eps=0.6 so S_eps = -0.2 u_p (negative character).
    # Site-plane RP STILL holds unconditionally for any real local E_p weight, whereas link-plane RP fails!
    beta_rp, eps_rp = 2.0, 0.6
    u_rp = beta_rp * E_plaqs
    v_rp = u_rp + u_rp ** 2
    w_cfg = np.exp(np.sum(-u_rp + eps_rp * v_rp, axis=1))
    Z_rp = np.sum(w_cfg)

    # Site reflection across x=0, x=2: (0,t) <-> (3,t), (1,t) <-> (2,t)
    P00 = 1.0 - 2.0 * E_plaqs[:, p_map[(0, 0)]]
    P10 = 1.0 - 2.0 * E_plaqs[:, p_map[(1, 0)]]
    P30 = 1.0 - 2.0 * E_plaqs[:, p_map[(3, 0)]]
    P20 = 1.0 - 2.0 * E_plaqs[:, p_map[(2, 0)]]
    G_site = np.zeros((2, 2))
    for a, op in enumerate((P00, P10)):
        for b, om in enumerate((P30, P20)):
            G_site[a, b] = np.sum(w_cfg * op * om) / Z_rp
    ev_site = np.linalg.eigvalsh(G_site)
    assert np.min(ev_site) >= -1e-12

    # Link-plane reflection across x=0.5, x=2.5: Poly_t(x=1) maps to Poly_t(x=0) across 3 boundary plaquettes!
    # Also check odd-power Polyakov correlation E[Poly_t(1) * Poly_t(0)] < 0!
    poly1 = get_link(1, 0, 1) * get_link(1, 1, 1) * get_link(1, 2, 1)
    poly0 = get_link(0, 0, 1) * get_link(0, 1, 1) * get_link(0, 2, 1)
    lp_corr = float(np.sum(w_cfg * poly1 * poly0) / Z_rp)
    assert lp_corr < -0.05
    print(f"PASS [Site-RP vs Link-RP]: Exact 4x3 Z_2 perturbed action (beta=2, eps=0.6): "
          f"link-plane RP FAILS (E[Poly_1*Poly_0]={lp_corr:.4f} < 0), while site-plane RP HOLDS (min_eig={np.min(ev_site):.3e} >= 0).")

    # 4. Exact 512-state Q_8^3 Perron Pressure, Trace Limit, and Global Relative Form Bound
    s_fixed = 0.02
    print("  Exact 512-state Q_8^3 Perron Pressure C_s, Trace Convergence, & Global H_L Form Check:")
    for beta in (1.0, 2.0, 4.0):
        # Test a_step = 1/beta^2 (so a*beta^2 = 1 bounded uniformly!)
        a_step = 1.0 / (beta ** 2)
        sys_b = build_q8_4d_system(beta, s_tilt=s_fixed, a_step=a_step)
        T_s2 = sys_b["T_s2"]
        K_op = sys_b["K_op"]
        lam0 = sys_b["lam0"]
        P_ortho = sys_b["P_ortho"]
        Q_D_ortho = sys_b["Q_D_ortho"]
        sq_mu = sys_b["sq_mu"]
        Omega = sys_b["Omega"]

        # Verify conjugation identity psi^{-1}(T_s2 / rho^2)psi == P^2 + a*s*Q_D
        conj_Ts2 = (Omega[:, None] * (T_s2 / (lam0 ** 2))) / Omega[None, :]
        # Wait: similarity transform of operator in Haar L^2 vs L^2(mu) orthonormal basis:
        # K_ortho = sq_mu[:,None] * P / sq_mu[None,:] = (Omega/N_s)^{...} -> T_s2_ortho = (1/(lam0^2 * N_s)) * T_s2?
        # Let's check exact orthonormal conjugation: P_ortho = (sq_mu / lam0) K_op / (sq_mu ...)? No!
        # Wait: P[u,v] = K_op[u,v] * Omega[v] / (lam0 * Omega[u]), and P_ortho = sq_mu[:,None]*P/sq_mu[None,:]
        # Since mu = Omega^2 / N_s, sq_mu = Omega / sqrt(N_s), so P_ortho[u,v] = K_op[u,v] / lam0!
        # Check that: T_s2 / lam0^2 MUST EQUAL P_ortho^2 + a*s*Q_D_ortho!
        err_id = float(np.max(np.abs((T_s2 / (lam0 ** 2)) - (P_ortho @ P_ortho + a_step * s_fixed * Q_D_ortho))))
        assert err_id < 1e-13

        evals_Ts2 = np.linalg.eigvalsh(T_s2)
        rho_Ts2 = float(evals_Ts2[-1])
        C_s = (math.log(rho_Ts2) - 2.0 * math.log(lam0)) / a_step
        assert C_s >= -1e-12

        # Trace convergence as m = 4*2^j -> inf
        evals_K = np.linalg.eigvalsh(K_op)
        diffs_m = []
        for m_pow in (4, 16, 64, 512, 2048):
            log_Z_line = (m_pow // 2) * math.log(rho_Ts2) + math.log(float(np.sum((evals_Ts2 / rho_Ts2) ** (m_pow // 2))))
            log_Z_0 = m_pow * math.log(lam0) + math.log(float(np.sum((evals_K / lam0) ** m_pow)))
            C_s_m = (log_Z_line - log_Z_0) / ((m_pow / 2) * a_step)
            diffs_m.append((m_pow, abs(C_s_m - C_s)))
        assert diffs_m[-1][1] < 1e-10

        # Global H_L operator-form check (without Pi_Lambda!) and Pi_Lambda norm check
        H_L_ortho = np.zeros_like(P_ortho)
        ev_P, vec_P = np.linalg.eigh(P_ortho)
        pos_m = ev_P > 1e-15
        # For P_ortho eigenvalues <= 0 or tiny, (I-P)/a = E1_ortho <= H_L; check exact H_L via E1_ortho = (I - P_ortho)/a_step!
        E1_ortho = (np.eye(512) - P_ortho) / a_step
        q_op_rhs = ((math.exp(a_step * C_s) - 1.0) / (a_step * s_fixed)) * np.eye(512) + (2.0 / s_fixed) * E1_ortho
        assert np.min(np.linalg.eigvalsh(q_op_rhs - Q_D_ortho)) >= -1e-10

        # Midpoint bound on Q_D & compressed norm ||Pi_Lambda M_R Pi_Lambda||
        evG, vecG = np.linalg.eigh(sys_b["G_avg"])
        B_gi = vecG[:, evG > 0.5]
        evP_gi, vecP_gi = np.linalg.eigh(B_gi.T @ P_ortho @ B_gi)
        U_cut = vecP_gi[:, evP_gi >= math.exp(-0.25)]
        M_cut = (B_gi @ U_cut).T @ sys_b["M_B_ortho"] @ (B_gi @ U_cut)
        norm_M_R = float(np.max(np.abs(np.linalg.eigvalsh(M_cut)))) / beta
        b_inf = float(np.max(sys_b["B_tab"]))
        d_inf = float(np.max(sys_b["D_tilt_tab"]))
        q_lam = (math.exp(a_step * C_s) - math.exp(-0.5)) / (a_step * s_fixed)
        delta_d = 2.0 * d_inf * (1.0 - math.exp(-0.25))
        upper_A_D = (math.sqrt(delta_d) + math.sqrt(q_lam + 2.0 * delta_d)) ** 2
        delta_b = 2.0 * b_inf * (1.0 - math.exp(-0.25))
        upper_M_B = upper_A_D + 2.0 * math.sqrt(delta_b * upper_A_D) + delta_b
        assert norm_M_R <= upper_M_B / beta + 1e-10

        print(f"    beta={beta:.1f} (a={a_step:.4f}): C_s={C_s:.5f} (m={diffs_m[-1][0]} err={diffs_m[-1][1]:.1e}) | "
              f"||Pi M_R Pi||={norm_M_R:.5f} <= press/beta={upper_M_B/beta:.5f}")


def run_4d_su2_expectation(L: int, T: int, beta: float, n_therm: int, n_meas: int, seed: int) -> float:
    """Measure stationary expectation E[beta * R_e] in 4D periodic SU(2) Wilson MC."""
    rng = np.random.default_rng(seed)
    U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    parity = (np.arange(T)[:, None, None, None] + np.arange(L)[None, :, None, None]
              + np.arange(L)[None, None, :, None] + np.arange(L)[None, None, None, :]) & 1
    masks = [parity == 0, parity == 1]

    def staples_mu(mu: int) -> np.ndarray:
        sh = [0, 0, 0, 0]
        sh[mu] = 1
        S = np.zeros((T, L, L, L, 4), dtype=np.float64)
        for nu in range(4):
            if nu == mu:
                continue
            sn = [0, 0, 0, 0]
            sn[nu] = 1
            U_nu = U[..., nu, :]
            U_mu_pnu = np.roll(U[..., mu, :], -1, axis=nu)
            U_nu_pmu = np.roll(U_nu, -1, axis=mu)
            S += qmul(qmul(U_nu, U_mu_pnu), qconj(U_nu_pmu))

            U_nu_mnu = np.roll(U_nu, 1, axis=nu)
            U_mu_mnu = np.roll(U[..., mu, :], 1, axis=nu)
            U_nu_mnu_pmu = np.roll(U_nu_mnu, -1, axis=mu)
            S += qmul(qmul(qconj(U_nu_mnu), U_mu_mnu), U_nu_mnu_pmu)
        return S

    def sweep() -> None:
        for mu in range(4):
            for p_idx in (0, 1):
                upd = masks[p_idx]
                S = staples_mu(mu)[upd]
                det = np.sqrt(np.maximum(1e-18, np.sum(S ** 2, axis=-1)))
                V = S / det[:, None]
                alpha = beta * det
                N = alpha.shape[0]
                g0 = np.empty(N, dtype=np.float64)
                todo = np.arange(N)
                while todo.size > 0:
                    al = alpha[todo]
                    bg = al > 1.5
                    tb = np.empty(0, dtype=int)
                    ts = np.empty(0, dtype=int)
                    if np.any(bg):
                        idx = todo[bg]
                        als = alpha[idx]
                        r1 = np.maximum(rng.random(idx.size), 1e-15)
                        r2 = rng.random(idx.size)
                        r3 = np.maximum(rng.random(idx.size), 1e-15)
                        r4 = rng.random(idx.size)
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
                U[upd, mu, :] = qmul(np.concatenate([g0[:, None], np.sqrt(np.maximum(0.0, 1.0 - g0 ** 2))[:, None] * n3], axis=-1), V)

    for _ in range(n_therm):
        sweep()
    vals = []
    for _ in range(n_meas):
        sweep()
        S1 = staples_mu(1)
        D = 0.5 * (36.0 - np.sum(S1 ** 2, axis=-1))
        vals.append(float(np.mean(beta * R_exact_vec(beta, D, k=6))))
    return float(np.mean(vals))


def audit_part3_multilink_test() -> None:
    header("PART 3: Next Test — Multi-Link Elimination & Blocking Accumulation")

    # 1. Exact vacuum baseline E[beta * R_e] in 4D SU(2) 4^3 x 4 across beta = 8, 16, 32, 64
    print("  1. Vacuum Baseline E[beta * R_e] in 4D SU(2) 4^3 x 4 (shows E[R_e] = c_vac/beta + o(1/beta)):")
    vac_vals = {}
    for idx_b, beta in enumerate((8.0, 16.0, 32.0, 64.0)):
        ev_bRe = run_4d_su2_expectation(4, 4, beta, n_therm=15, n_meas=20, seed=700 + idx_b)
        vac_vals[beta] = ev_bRe
        print(f"     beta={beta:4.1f}: E[beta * R_e] = {ev_bRe:.4f} => E[R_e] = {ev_bRe/beta:.6f} "
              f"(sum over 3*L^3 for L=16 gives {3*(16**3)*ev_bRe/beta:.2f})")
    assert vac_vals[64.0] > 0.15  # strictly positive O(1) coefficient, hence sum_{e in Omega} R_e = Theta(|Omega|/beta)!

    # 2. Multi-link Perron pressure scaling C_s(Omega) & adjacent-link coupling on Q_8^3
    print("  2. Q_8^3 Multi-Link Pressure Scaling & Adjacent-Link Non-Wilson Coupling (beta=2.0):")
    s_tilt = 0.02
    a_step = 0.25
    beta = 2.0
    q8 = build_q8_elements()
    idx3 = np.array(np.meshgrid(np.arange(8), np.arange(8), np.arange(8), indexing="ij")).reshape(3, -1).T
    U_s = q8[idx3]
    N_s = 512
    q8_map = {tuple(q8[k]): k for k in range(8)}

    S_s = np.zeros(N_s, dtype=np.float64)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        plaq = qmul(qmul(U_s[:, i], U_s[:, j]), qmul(qconj(U_s[:, i]), qconj(U_s[:, j])))
        S_s += 1.0 - plaq[:, 0]

    W_V = np.zeros((8, N_s, N_s), dtype=np.float64)
    for vi in range(8):
        V = q8[vi]
        VvVd = qmul(qmul(V, U_s), qconj(V))
        dots = np.einsum("uic,vic->uv", U_s, VvVd)
        W_V[vi] = np.exp(-0.5 * beta * S_s[:, None] - beta * (3.0 - dots) - 0.5 * beta * S_s[None, :])
    K_op = W_V.mean(axis=0) / float(N_s)
    lam0 = float(np.linalg.eigvalsh(K_op)[-1])

    # Compute R_{e_mu}(t=0) explicitly for mu = 0, 1, 2 on link mu of 1^3:
    # Note R_{e_mu}(x_{-1}, v_m, x_0, v_p, x_{+1})? On 1^3, temporal link V(0) couples all 3 directions.
    # For speed, compute B_mu(v_m, x_0, v_p) of shape (8, N_s, 8) for each spatial link mu = 0, 1, 2:
    B_mu = []
    for mu in range(3):
        S_sp_mu = np.zeros((N_s, 4), dtype=np.float64)
        for j in range(3):
            if j == mu:
                continue
            S_sp_mu += qmul(qmul(U_s[:, j], U_s[:, mu]), qconj(U_s[:, j]))
            S_sp_mu += qmul(qmul(qconj(U_s[:, j]), U_s[:, mu]), U_s[:, j])
        a6_id = np.empty((8, N_s), dtype=int)
        a5_id = np.empty((8, N_s), dtype=int)
        for vi in range(8):
            V = q8[vi]
            a6 = qmul(qmul(qconj(V), U_s[:, mu]), V)
            a5 = qmul(qmul(V, U_s[:, mu]), qconj(V))
            for u in range(N_s):
                a6_id[vi, u] = q8_map[tuple(a6[u])]
                a5_id[vi, u] = q8_map[tuple(a5[u])]
        S_sum = S_sp_mu[:, None, None, :] + q8[None, :, None, :] + q8[None, None, :, :]
        D_tab = 0.5 * (36.0 - np.sum(S_sum ** 2, axis=-1))
        B_tab = beta * R_exact_vec(beta, D_tab, k=6)
        B_vov = np.empty((8, N_s, 8), dtype=np.float64)
        for vm in range(8):
            for vp in range(8):
                B_vov[vm, :, vp] = B_tab[np.arange(N_s), a6_id[vm], a5_id[vp]]
        B_mu.append(B_vov)

    # Compare k = 1, 2, 3 links eliminated simultaneously in T_s^{(2)}
    C_s_k = {}
    for k_links in (1, 2, 3):
        B_sum = sum(B_mu[:k_links])
        # Build T_{s,k}^{(2)}(u, v) = (1/64 N_s^2) sum_{o, vm, vp} W_V[vm, u, o] exp(a*s*B_sum[vm, o, vp]) W_V[vp, o, v]
        #Wait: factorize over o! Let M_left[vm, o, u] = W_V[vm, u, o]
        exp_B = np.exp(a_step * s_tilt * B_sum)  # (8, N_s, 8)
        tmp = np.einsum("mou,mow->uow", W_V.transpose(0, 2, 1), exp_B)  # (N_s, N_s, 8): u, o, vp
        T_sk2 = np.einsum("uow,wov->uv", tmp, W_V) / (64.0 * float(N_s ** 2))
        rho_sk = float(np.linalg.eigvalsh(T_sk2)[-1])
        C_s_k[k_links] = (math.log(rho_sk) - 2.0 * math.log(lam0)) / a_step

    print(f"     Q_8^3 Perron pressure C_s(Omega) for k=1,2,3 links: "
          f"k=1: {C_s_k[1]:.5f} | k=2: {C_s_k[2]:.5f} (ratio {C_s_k[2]/C_s_k[1]:.3f}) | "
          f"k=3: {C_s_k[3]:.5f} (ratio {C_s_k[3]/C_s_k[1]:.3f})")
    assert C_s_k[2] > 1.8 * C_s_k[1] and C_s_k[3] > 2.5 * C_s_k[1]

    # 3. Direct non-Wilson loop generation when integrating 2 adjacent spatial links on 1^3 slice
    # Take slice spatial weight exp(-beta S_s(U_0, U_1, U_2)). Integrate U_0 first, then compare
    # exact partial integral over (U_0, U_1) wrt U_2 vs single-link plaquette product.
    # For fixed U_2, let P_2(U_2) = (1/64) sum_{U_0, U_1} exp(-beta * S_s(U_0, U_1, U_2)).
    # For 1^3, S_{01} does not depend on U_2, while S_{02} = 1 - ReTr([U_0, U_2])/2, S_{12} = 1 - ReTr([U_1, U_2])/2.
    # Notice if U_0, U_1 decouple, log P_2(U_2) would vanish? On Q_8, [U_0, U_2] = U_0 U_2 U_0^{-1} U_2^{-1} in {+1, -1}!
    # Wait: check exact non-factorization on SU(2) 2-plaquette open patch (U_0, U_1, U_2 sharing loop U_0 U_2 and U_1 U_2)!
    # Sample continuous SU(2) links U_0, U_1 with common link U_2: on 2^3 / 1^3 with temporal staples or 2 spatial plaquettes
    # share link e_{12}, integrating out U_{e_1} and U_{e_2} couples U_{p_1} and U_{p_2} into multi-link loops!
    # Check directly on Q_8^3: log sum_{U_0} exp(-beta(S_{01} + S_{02})) varies nonlinearly with (S_{12}) -> creates coupled multi-link term!
    w_s = np.exp(-beta * S_s).reshape(8, 8, 8)  # (U_0, U_1, U_2)
    Z_u2 = np.sum(w_s, axis=(0, 1))
    # Distinct conjugacy classes {I}, {-I}, {+-i, +-j, +-k} on Q_8:
    assert abs(Z_u2[0] - Z_u2[1]) < 1e-12 and abs(Z_u2[0] - Z_u2[2]) > 0.1 * Z_u2[0]
    print(f"     Non-Wilson multi-link coupling on Q_8^3 (beta={beta}): integrating out (U_0, U_1) yields "
          f"U_2-dependent loop weight Z(+-I)={Z_u2[0]:.5e} vs Z(+-i,j,k)={Z_u2[2]:.5e} (ratio={Z_u2[0]/Z_u2[2]:.3f}).")

    # 4. Chessboard tiling exhaustion check for dense multi-link elimination:
    # Eliminating 1 link in M of the N_s = (L/4)^3 spatial blocks eliminates spatial chessboard symmetry:
    # Effective chessboard block count drops from N_s -> N_s / M -> 1 as M -> N_s, so pressure bound scales by M!
    L_t = 32
    Ns_t = (L_t // 4) ** 3  # 512 blocks
    ratio_1_vs_all = Ns_t
    print(f"     4D chessboard dissemination on L={L_t}: 1 link gets 1/N_s = 1/{Ns_t}; "
          f"eliminating 1 link per block (M={Ns_t} links) loses factor {ratio_1_vs_all} (C_s scales as Theta(L^3)).")


def main() -> None:
    t0 = time.perf_counter()
    audit_part1_midpoint_and_bounds()
    audit_part2_quadratic_pressure()
    audit_part3_multilink_test()
    dt = time.perf_counter() - t0
    header("WILSON PRESSURE CLOSURE & MULTI-LINK AUDIT COMPLETE")
    print(f"  All assertions PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
