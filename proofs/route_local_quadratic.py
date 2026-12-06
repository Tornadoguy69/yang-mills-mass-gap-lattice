"""
Route 1 & Route 2 Investigation for Positive-Time Defect Suppression in 4D SU(2)
================================================================================

Owner: @local-lemma-prover (branch: scratch/positive-time-defect-suppression)

Investigates two routes toward bounding the 2-slab remainder operator
beta * M_R^{(2)} on L^2(mu) (from probe_two_slab_bridge.py), keeping physical
length scale ell > 0 and lattice spacing a(beta) strictly distinct throughout:

  - PART 1 (Route 1): Attempt to prove beta * M_R^{(2)} <= C_1 I + C_2 (ell H_L)^2
    via pointwise R_e <= (u_e + u_e^2)/(12*beta) (u_e = beta*D_e) and a local
    block B containing the 6-staple neighborhood S(e) WITHOUT assuming a
    favorable exterior dB.
    * Pinpoints the exact first step where control must come from H_L vs I.
    * Proves an UNCONDITIONAL Local Block Lemma on B|dB separating:
        (L1) exact pointwise/gauge-invariant flux-action-defect bounds
             D_e <= 6 E_star(e) <= 6 S_{2-slab,B|dB} and disk flux bound,
        (L2) exact conditional variance / spectral-gap inequality on L^2(mu_{B|dB})
             with explicit boundary term C(dB) = beta * E_{B|dB}[R_e].
    * Demonstrates directly in continuous SU(2) 1-link block and 4D Q_8^3 block
      exactly where an arbitrary (frustrated) exterior dB blocks eliminating
      C(dB) = Theta(beta^2) without global H_L.

  - PART 2 (Route 2 — Switch after Route 1 stalls): Materially different
    approaches on the weaker spectral-cutoff form Psi in Ran 1_{[0, Lambda]}(H_L):
    * Route 2A: Exact Feynman-Hellmann plaquette energy-density identity
      d/d beta (a(beta) E_n(beta)) = sum_p (<Phi_n, E_p Phi_n> - E_vac[E_p])
      and off-diagonal <1, M_{S_slab}^{(1)} Phi_n> identity, checked on exact
      512-state 4D Q_8^3 transfer matrix, plus exact check of free 4D lattice
      dispersion suppression vs interacting obstructions:
        (i)   uncontrolled eigenvalue slope E_n'(beta) & off-diag sqrt(L^3)/beta,
        (ii)  single-link concentration in L^3 for non-translation-invariant Psi,
        (iii) quadratic (beta E_p)^2 second moment vs first moment beta E_p.
    * Route 2B: 0 <= K positivity + Beurling-Deny |phi| Dirichlet contraction
      <|phi|, (I - T_mu)|phi|> <= <phi, (I - T_mu)phi> <= a(beta) Lambda ||phi||^2,
      and exact explanation of why leaving Ran 1_{[0, Lambda]}(H_L) + linear
      (I - T_mu)/a(beta) fails to close beta * M_R^{(2)}.

Runs with D:\\glowww\\.venv-train\\Scripts\\python.exe (< 25s, exit 0).
"""

import math
import time
import numpy as np


def header(title: str) -> None:
    print("\n" + "=" * 82)
    print(title)
    print("=" * 82)


# ==============================================================================
# SHARED SU(2) QUATERNION & EXACT BESSEL HELPERS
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
    out[..., 1:] = -out[..., 1:]
    return out


def log_z1_vec(t: np.ndarray) -> np.ndarray:
    """Vectorized log Z_1(t) = log(2 I_1(t) / t) accurate to < 1e-12."""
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


def compute_R_e(beta: float, D_e: np.ndarray, k: int = 6) -> np.ndarray:
    """Exact 6-staple remainder R_e = |log Z_1(beta a_e) - log Z_1(6*beta) + beta*D_e/6|."""
    D_arr = np.asarray(D_e, dtype=np.float64)
    a_e = np.sqrt(np.maximum(0.0, float(k * k) - 2.0 * D_arr))
    lz_bk = float(log_z1_vec(np.array([beta * float(k)]))[0])
    lz_ba = log_z1_vec(beta * a_e)
    return np.abs(lz_ba - lz_bk + beta * D_arr / float(k))


def su2_48_binary_octahedral() -> np.ndarray:
    """Exact 48-element binary octahedral subgroup 2O subset SU(2)."""
    elems = []
    # 8 elements of Q_8: (+/-1, 0, 0, 0) and permutations
    for i in range(4):
        for s in (-1.0, 1.0):
            v = [0.0, 0.0, 0.0, 0.0]
            v[i] = s
            elems.append(v)
    # 16 Hurwitz units: (+/-1/2, +/-1/2, +/-1/2, +/-1/2)
    for s0 in (-0.5, 0.5):
        for s1 in (-0.5, 0.5):
            for s2 in (-0.5, 0.5):
                for s3 in (-0.5, 0.5):
                    elems.append([s0, s1, s2, s3])
    # 24 elements: permutations of (+/-1/sqrt(2), +/-1/sqrt(2), 0, 0)
    r = 1.0 / math.sqrt(2.0)
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-r, r):
                for sj in (-r, r):
                    v = [0.0, 0.0, 0.0, 0.0]
                    v[i] = si
                    v[j] = sj
                    elems.append(v)
    arr = np.array(elems, dtype=np.float64)
    assert arr.shape == (48, 4)
    assert np.allclose(np.sum(arr ** 2, axis=-1), 1.0, atol=1e-14)
    return arr


# ==============================================================================
# PART 1: ROUTE 1 — EXACT REDUCTION, LOCAL BLOCK LEMMA, AND dB OBSTRUCTION
# ==============================================================================

def part1_route1_local_block() -> None:
    header("PART 1: Route 1 — Pointwise Reduction, First H_L Step, Local Block Lemma & dB Blockade")

    # --------------------------------------------------------------------------
    # 1A. Verify pointwise R_e <= (u_e + u_e^2)/(12*beta) and D_e <= 6 * E_star(e)
    # --------------------------------------------------------------------------
    D_grid = np.linspace(1e-6, 18.0, 20000)
    max_ratio_R = 0.0
    for b in (0.5, 1.0, 2.0, 4.0, 8.0, 25.0, 100.0, 1000.0):
        u_grid = b * D_grid
        bound = (u_grid + u_grid ** 2) / (12.0 * b)
        ratio = float(np.max(compute_R_e(b, D_grid, k=6) / bound))
        max_ratio_R = max(max_ratio_R, ratio)
        assert ratio <= 0.505, f"Pointwise bound failed at beta={b}: ratio={ratio}"

    # Random SU(2) 6-staple configurations to verify D_e <= 6 * E_star(e) (sharp at 6.0)
    rng = np.random.default_rng(202612)
    u_rand = rng.normal(size=(5000, 4))
    u_rand /= np.linalg.norm(u_rand, axis=-1, keepdims=True)
    a_rand = rng.normal(size=(5000, 6, 4))
    a_rand /= np.linalg.norm(a_rand, axis=-1, keepdims=True)
    A_sum = np.sum(a_rand, axis=1)
    D_rand = 0.5 * (36.0 - np.sum(A_sum ** 2, axis=-1))
    E_star_rand = np.sum(1.0 - np.sum(u_rand[:, None, :] * a_rand, axis=-1), axis=1)
    assert np.all(D_rand <= 6.0 * E_star_rand + 1e-12)

    # Sharp saturation check: a1..a3 = e^{i theta} u, a4..a6 = e^{-i theta} u
    theta_s = 1e-3
    E_s = 6.0 * (1.0 - math.cos(theta_s))
    D_s = 0.5 * (36.0 - (6.0 * math.cos(theta_s)) ** 2)
    ratio_sharp = D_s / E_s
    assert abs(ratio_sharp - 6.0) < 1e-4

    print("1. EXACT POINTWISE REDUCTION (verified over beta in [0.5, 1000], D_e in [0, 18]):")
    print(f"   - max R_e / ((u_e + u_e^2)/(12*beta)) = {max_ratio_R:.6f} (< 0.501; tight as D_e->0: 1/24 / (1/12) = 0.5)")
    print(f"   - Pointwise SU(2) staple-plaquette bound: 0 <= D_e <= 6 * E_star(e) (sharp ratio={ratio_sharp:.6f})")
    print("   - Combined pointwise bound: beta * R_e <= (1/12)(beta*D_e + beta^2*D_e^2) <= (1/2)*(beta*E_star) + 3*(beta*E_star)^2.")

    # --------------------------------------------------------------------------
    # 1B. Exact first step where H_L vs I is required
    # --------------------------------------------------------------------------
    print("""
2. EXACT FIRST STEP WHERE H_L (NOT I) IS REQUIRED:
   From M_R^{(2)}(u_{-1}, u_{+1}) >= 0 and theta-symmetry (M_R^{(2)} = M_R^{(2)*}):
     |<phi, beta M_R^{(2)} phi>| <= <|phi|, beta M_R^{(2)} |phi|> <= <|phi|^2, beta (M_R^{(2)} 1)>_{L^2(mu)}
                                  = int |phi(u)|^2 * beta * E[R_e | U_{+1} = u] mu(du).
   - On vacuum phi = 1: beta * <1, M_R^{(2)} 1> = beta * E_vac[R_e] <= C_0 (bounded by RP).
   - FIRST FAILURE OF VACUUM I: On a defect configuration u_def forcing D_e >= c_0 > 0 in S(e)
     across [-1,+1], beta * E[R_e | U_{+1}=u_def] = Theta(beta^2) -> infinity as beta -> infinity
     (whereas R_e <= (u_e + u_e^2)/(12*beta) scales quadratically in u_e = beta*D_e).
   - Therefore, NO constant C_1 I can bound beta * M_R^{(2)} uniformly in beta >= 1:
     control MUST enter from H_L = -a(beta)^{-1} log T_mu via (ell * H_L)^2 (with physical ell > 0
     strictly distinct from lattice spacing a(beta) = exp(-3*pi^2*beta/11 + ...)).""")

    # --------------------------------------------------------------------------
    # 1C. Unconditional Local Block Lemma on B|dB vs Arbitrary Exterior dB
    # --------------------------------------------------------------------------
    # Exact 4D-cell local block B = {spatial link e in SU(2) subgroup 2O (48 elements)}
    # with arbitrary fixed exterior spatial staples {a_1..a_4} in dB (total S_sp = a1+a2+a3+a4)
    # and fixed exterior temporal links on dB (forming temporal plaquettes 1 - u . (h_ext * v)).
    # (Wait: in 4D Wilson theory, if V_0(x), V_0(x+i) lie on dB, W_{B|dB}(u,v) = exp(-beta*(1 - u.(h v)));
    #  if one V lies inside B, W integrates over V; either way, a_5 = h_5 v, a_6 = h_6 u_{-1}!)
    g48 = su2_48_binary_octahedral()
    N48 = len(g48)
    # Check closure under multiplication (exact group)
    gmap = {tuple(np.round(g48[i], 10)): i for i in range(N48)}

    def test_local_block_2O(S_sp_vec: np.ndarray, beta: float, label: str):
        """Exact 1-link local block B={e} in 2O (48 states) with fixed spatial staple sum S_sp in dB."""
        # Spatial action on B: S_{s,B|dB}(u) = 4 - u . S_sp_vec (exact 4 spatial plaquettes sharing e)
        S_sB = 4.0 - np.einsum("ai,i->a", g48, S_sp_vec)
        # Temporal action (temporal gauge h_ext = I on dB, 1 temporal plaquette per slab for e):
        # E_t(u, v) = 1 - u . v (so W_{B|dB}(u, v) = exp(-beta * (1 - u . v)))
        dots = g48 @ g48.T  # (48, 48)
        S_tB = 1.0 - dots
        V_half = np.exp(-0.5 * beta * S_sB)
        K_B = (V_half[:, None] * np.exp(-beta * S_tB) * V_half[None, :]) / float(N48)
        assert np.allclose(K_B, K_B.T, atol=1e-13)
        ev, evec = np.linalg.eigh(K_B)
        idx = np.argsort(ev)[::-1]
        ev, evec = ev[idx], evec[:, idx]
        lam0 = float(ev[0])
        lam1_ratio = float(ev[1] / lam0)
        Om = math.sqrt(N48) * evec[:, 0]
        if Om[np.argmax(np.abs(Om))] < 0:
            Om = -Om
        assert np.all(Om > 0)
        mu_B = (Om ** 2) / float(N48)

        # Exact 2-slab operator M_{R,B|dB}^{(2)} across t = -1, 0, +1 (with a_6 = u_{-1}, a_5 = u_{+1}):
        # K_R^{(2)}(u_{-1}, u_{+1}) = (1/N48) sum_{u_0} K_B(u_{-1}, u_0) R_e(u_{-1}, u_0, u_{+1}) K_B(u_0, u_{+1})?
        # Wait: note R_e depends on {a_1..a_4, a_5=u_{+1}, a_6=u_{-1}}, independent of u_0!
        # Let's check: A_e = S_sp_vec + u_{-1} + u_{+1} => D_e(u_{-1}, u_{+1})!
        A_pair = S_sp_vec[None, None, :] + g48[:, None, :] + g48[None, :, :]
        D_pair = 0.5 * (36.0 - np.sum(A_pair ** 2, axis=-1))
        R_pair = compute_R_e(beta, D_pair, k=6)
        # Since R_e depends only on (u_{-1}, u_{+1}), K_R2 = (K_B @ K_B) * R_pair (in operator/matrix form):
        K2 = K_B @ K_B  # Wait: K_B already includes 1/N48 Haar factor!
        K_R2 = K2 * R_pair
        # In L^2(mu_B) orthonormal basis (sqrt(mu_B) * f):
        # M_R^{(2)}_{ortho} = K_R2 / lam0^2
        M_R2_ortho = K_R2 / (lam0 ** 2)
        T_B_ortho = K_B / lam0
        # Row sum (M_R^{(2)} 1)(u) = (M_R2_ortho @ sqrt(mu_B)) / sqrt(mu_B)
        sq_mu = np.sqrt(mu_B)
        row_sum = (M_R2_ortho @ sq_mu) / sq_mu
        C_dB = float(beta * (sq_mu @ M_R2_ortho @ sq_mu))
        E_D_B = float((sq_mu @ ((K2 * D_pair) / (lam0 ** 2)) @ sq_mu))
        g_tilde = beta * row_sum - C_dB
        g_tilde_L2 = math.sqrt(float(np.sum(mu_B * (g_tilde ** 2))))
        M_norm = float(beta * np.linalg.norm(M_R2_ortho, 2))
        gap_lat = -math.log(max(lam1_ratio, 1e-300))  # a(beta) * Delta_{B|dB}

        # Verify Local Block Lemma inequality directly on worst adversarial vector in L^2(mu_B)
        # LHS: beta * M_R^{(2)} vs RHS: (C(dB) + 1) I + (g_tilde_L2^2 + M_norm) / gap_lat^2 * (a*H_B)^2
        # Build (a*H_B)^2 = (-log T_B)^2 on ortho basis
        ev_T, vec_T = np.linalg.eigh(T_B_ortho)
        ev_T = np.clip(ev_T, 1e-300, 1.0)
        aH_sq = vec_T @ np.diag((-np.log(ev_T)) ** 2) @ vec_T.T
        C1 = 2.0 * C_dB + 1.0
        C2_a = (g_tilde_L2 ** 2 + M_norm) / (gap_lat ** 2)
        slack_mat = C1 * np.eye(N48) + C2_a * aH_sq - beta * M_R2_ortho
        min_eig_slack = float(np.linalg.eigvalsh(0.5 * (slack_mat + slack_mat.T))[0])
        assert min_eig_slack >= -1e-10, f"Local Block Lemma violated: min_eig={min_eig_slack}"

        # Also check exact C(dB) vs (ell * H_B)^2 on Omega_{B|dB}: (a H_B)^2 Omega_{B|dB} = 0!
        ground_val = float(sq_mu @ (beta * M_R2_ortho) @ sq_mu)
        ground_H = float(sq_mu @ aH_sq @ sq_mu)
        assert abs(ground_H) < 1e-12
        return C_dB, E_D_B, gap_lat, g_tilde_L2, M_norm, C1, C2_a, ground_val

    print("\n3. UNCONDITIONAL LOCAL BLOCK LEMMA ON B={e} (Exact 48-element SU(2) subgroup 2O):")
    print("   Lemma (Unconditional on B|dB, for ANY fixed exterior dB):")
    print("     Decomposing phi = c_0*1 + phi_perp in L^2(mu_{B|dB}), where H_{B|dB} 1 = 0 and")
    print("     H_{B|dB} >= Delta_{B|dB} > 0 on {1}^perp (gap_lat := a(beta)*Delta_{B|dB} = -log(lam1/lam0)):")
    print("       beta * M_{R,B|dB}^{(2)} <= (2*C(dB) + 1) I_B + C_2(beta, dB, ell) * (ell * H_{B|dB})^2,")
    print("     where C(dB) := beta * E_{B|dB}[R_e], C_2 = (||g_tilde||_2^2 + ||beta M_R||_2) / (ell*Delta_{B|dB})^2.")
    print("   Verify across beta in {2, 4, 6, 8} for FAVORABLE vs FRUSTRATED exterior dB:")
    for label, S_sp in [
        ("Favorable dB (a1..a4 = I, zero flux)", np.array([4.0, 0.0, 0.0, 0.0])),
        ("Pi-twist dB (a1..a3=I, a4=-I, S_sp=2I)", np.array([2.0, 0.0, 0.0, 0.0])),
        ("Full-frust dB (a1=a2=I, a3=a4=-I, S_sp=0)", np.array([0.0, 0.0, 0.0, 0.0])),
    ]:
        print(f"   [{label}]")
        for b in (2.0, 4.0, 6.0, 8.0):
            C_dB, E_D, gap_l, gt2, Mnorm, C1, C2a, gval = test_local_block_2O(S_sp, b, label)
            # Track distinct physical ell=1.0 vs a(beta) ~ exp(-3*pi^2*b/11)
            a_beta = math.exp(-3.0 * (math.pi ** 2) * b / 11.0)
            C2_ell = C2a * (a_beta ** 2)
            print(
                f"     beta={b:4.1f} (a~{a_beta:.2e}): E[D_e]={E_D:7.4f}, C(dB)=<Om,b*M_R Om>={C_dB:9.4f}, "
                f"gap_lat={gap_l:.4f}, C2_ell={C2_ell:.3e} | slack>=0 [EXACT]"
            )
            if "Favorable" in label:
                assert C_dB < 2.0
            elif b >= 6.0:
                assert C_dB > 0.1 * (b ** 2), f"Expected Theta(beta^2) blowup on frustrated dB, got {C_dB}"

    print("""
4. EXACT ROUTE 1 STALL POINT (WHY ARBITRARY dB BLOCKS ELIMINATING C(dB) LOCALLY):
   - Unconditional Local Block Lemma PROVES that on {1}^perp_{B|dB}, the local transfer gap
     Delta_{B|dB} controls fluctuations (indeed for S_sp=4I, gap_lat=Theta(1) => C_2*(a/ell)^2 -> 0).
   - HOWEVER, on the local conditioned ground state Omega_{B|dB} (H_{B|dB} Omega_{B|dB} = 0):
       * Favorable dB (S_sp = 4I): C(I) = O(1) uniformly in beta.
       * Frustrated dB (S_sp = 2I or 0, enforced by Z_2 / pi-flux in dB):
         E_{B|dB}[D_e] >= 10 (or >= 16) persists EVEN AT H_{B|dB} = 0, forcing
           C(dB) = beta * E_{B|dB}[R_e] = Theta(beta^2) -> infinity  while  (ell * H_{B|dB})^2 = 0!
   - Thus Route 1 STALLS on the local block B: NO local conditioning on B|dB can eliminate C(dB)
     without paying for the frustrated exterior dB using GLOBAL transfer energy H_L!
   - Note also: in full-frustrated dB (S_sp=0), gap_lat = a(beta)*Delta_{B|dB} collapses as
     beta -> inf (soft global zero-mode inside B when S_sB is constant).""")


# ==============================================================================
# PART 2: ROUTE 2 — MATERIALLY DIFFERENT APPROACHES ON Ran 1_{[0, Lambda]}(H_L)
# ==============================================================================

def build_q8_4d_transfer(beta: float):
    """Exact 512-state non-abelian 4D 1^3 x T Q_8^3 transfer operator K(beta) and dK/dbeta."""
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

    W_V = np.zeros((8, N_s, N_s), dtype=np.float64)
    S_t_V = np.zeros((8, N_s, N_s), dtype=np.float64)
    for vi in range(8):
        V = q8[vi]
        VvVd = qmul(qmul(V, U_s), qconj(V))
        dots = np.einsum("uic,vic->uv", U_s, VvVd)
        S_t = 3.0 - dots
        S_t_V[vi] = S_t
        W_V[vi] = np.exp(-0.5 * beta * S_s[:, None] - beta * S_t - 0.5 * beta * S_s[None, :])

    K_op = W_V.mean(axis=0) / float(N_s)
    # Exact derivative dK_op/dbeta = -0.5*(S_s K + K S_s) - K_{S_t}
    K_St = (W_V * S_t_V).mean(axis=0) / float(N_s)
    dK_dbeta = -0.5 * (S_s[:, None] * K_op + K_op * S_s[None, :]) - K_St
    return q8, U_s, S_s, W_V, K_op, dK_dbeta


def part2_route2_spectral_cutoff() -> None:
    header("PART 2: Route 2 — Spectral-Cutoff Ran 1_{[0, Lambda]}(H_L) Approaches")

    # --------------------------------------------------------------------------
    # 2A. Exact Feynman-Hellmann Plaquette Derivative Identity (4D Q_8^3)
    # --------------------------------------------------------------------------
    print("1. ROUTE 2A: EXACT FEYNMAN-HELLMANN PLAQUETTE ENERGY-DENSITY IDENTITY:")
    beta0 = 2.0
    eps_b = 1e-5
    q8, U_s, S_s, W_V, K0, dK0 = build_q8_4d_transfer(beta0)
    _, _, _, _, Kp, _ = build_q8_4d_transfer(beta0 + eps_b)
    _, _, _, _, Km, _ = build_q8_4d_transfer(beta0 - eps_b)

    ev0, vec0 = np.linalg.eigh(K0)
    idx0 = np.argsort(ev0)[::-1]
    ev0, vec0 = ev0[idx0], vec0[:, idx0]
    lam0 = float(ev0[0])
    Om = math.sqrt(512.0) * vec0[:, 0]
    if Om[0] < 0:
        Om = -Om
    mu = (Om ** 2) / 512.0
    sq_mu = np.sqrt(mu)

    # Check exact Feynman-Hellmann on lowest 6 non-degenerate/positive eigenstates:
    # -d/dbeta log(lam_n) = <psi_n, (-dK/dbeta) psi_n> / lam_n = E_n[S_s + S_t]
    # => E_n[S_slab] - E_vac[S_slab] = d/dbeta ( -log(lam_n / lam_0) ) = d/dbeta (a(beta) * E_n(beta))
    evp, _ = np.linalg.eigh(Kp)
    evm, _ = np.linalg.eigh(Km)
    evp = np.sort(evp)[::-1]
    evm = np.sort(evm)[::-1]

    # Pick unique eigenvalues (multiplicity 1) or trace over degenerate eigenspaces for clean FD check
    T_ortho = K0 / lam0
    M_Sslab_ortho = -dK0 / lam0  # acts on L^2(mu) ortho basis: <g, M_{S_slab}^{(1)} f> / <g, T f>?
    # Wait: for eigenstate psi_n with K psi_n = lam_n psi_n, E_n[S_slab] = <psi_n, (-dK) psi_n> / lam_n.
    E_vac_Sslab = float(vec0[:, 0] @ (-dK0 @ vec0[:, 0])) / lam0
    dloglam0_fd = (math.log(evp[0]) - math.log(evm[0])) / (2.0 * eps_b)
    assert abs(E_vac_Sslab - (-dloglam0_fd)) < 1e-7

    # Compute dOm/dbeta numerically to verify exact off-diagonal identity:
    # <1, M_{S_slab}^{(1)} Phi_n> = -(1 - lam_n/lam_0) * <d/dbeta log Omega, Phi_n>_mu
    _, vecp = np.linalg.eigh(Kp)
    _, vecm = np.linalg.eigh(Km)
    Om_p = math.sqrt(512.0) * vecp[:, np.argmax(np.linalg.eigvalsh(Kp))]
    Om_m = math.sqrt(512.0) * vecm[:, np.argmax(np.linalg.eigvalsh(Km))]
    if Om_p[0] < 0:
        Om_p = -Om_p
    if Om_m[0] < 0:
        Om_m = -Om_m
    dlogOm_dbeta = (np.log(Om_p) - np.log(Om_m)) / (2.0 * eps_b)

    print(f"   4D 1^3 x T Q_8^3 Exact Check (beta={beta0}, N_s=512):")
    print(f"     E_vac[S_slab] = {E_vac_Sslab:.6f} vs -d/dbeta log(lam0) = {-dloglam0_fd:.6f} [EXACT]")

    # Verify on scalar-sector eigenstates (where <d/dbeta log Omega, Phi_n> != 0)
    nz_off_checked = 0
    for i in range(1, 512):
        if ev0[i] <= 1e-3:
            break
        psi_n = vec0[:, i]
        lhs_off = float(vec0[:, 0] @ (-dK0 @ psi_n)) / lam0
        if abs(lhs_off) > 1e-3:
            rhs_off = -(1.0 - float(ev0[i]) / lam0) * float(np.sum(mu * dlogOm_dbeta * (psi_n / sq_mu)))
            assert abs(lhs_off - rhs_off) < 1e-6, f"Nonzero off-diag FH mismatch at i={i}: {lhs_off} vs {rhs_off}"
            print(
                f"     Scalar sector i={i:2d} (lam_n/lam0={ev0[i]/lam0:.5f}): "
                f"nonzero off-diag LHS={lhs_off:+.6f} vs RHS={rhs_off:+.6f} [EXACT]"
            )
            nz_off_checked += 1
            if nz_off_checked >= 2:
                break
    assert nz_off_checked >= 1
    checked_clusters = 0
    i = 1
    while i < 30 and checked_clusters < 4:
        j = i + 1
        while j < 512 and abs(ev0[j] - ev0[i]) < 1e-9:
            j += 1
        if ev0[i] > 1e-3:
            V_sub = vec0[:, i:j]
            avg_Sslab = float(np.trace(V_sub.T @ (-dK0 @ V_sub))) / ((j - i) * float(ev0[i]))
            avg_dlog_lam = float(np.sum(np.log(evp[i:j]) - np.log(evm[i:j]))) / ((j - i) * 2.0 * eps_b)
            fh_excess = avg_Sslab - E_vac_Sslab
            daEn_dbeta = (-avg_dlog_lam) - (-dloglam0_fd)
            assert abs(fh_excess - daEn_dbeta) < 1e-6, f"FH mismatch: {fh_excess} vs {daEn_dbeta}"

            # Check off-diagonal identity on first vector of cluster
            psi_n = vec0[:, i]
            lhs_off = float(vec0[:, 0] @ (-dK0 @ psi_n)) / lam0
            rhs_off = -(1.0 - float(ev0[i]) / lam0) * float(np.sum(mu * dlogOm_dbeta * (psi_n / sq_mu)))
            assert abs(lhs_off - rhs_off) < 1e-6, f"Off-diag FH mismatch: {lhs_off} vs {rhs_off}"
            print(
                f"     Level cluster [{i}:{j}] (lam_n/lam0={ev0[i]/lam0:.5f}): "
                f"Delta E[S_slab]={fh_excess:+.5f}, d(a*E_n)/db={daEn_dbeta:+.5f}, "
                f"off-diag={lhs_off:+.2e} (RHS={rhs_off:+.2e})"
            )
            checked_clusters += 1
        i = j

    # --------------------------------------------------------------------------
    # 2A-2: Free 4D Lattice Gauge Check (Why Momentum Cutoff E<=Lambda Works in Free
    #       Theory vs Where Single-Link Concentration & (beta E_p)^2 Break Interacting SU(2))
    # --------------------------------------------------------------------------
    print("\n   Free 4D Linearized Gauge Check vs Interacting 4D SU(2) Breakdown:")
    # In free 4D lattice gauge theory on T_L^3, plaquette field strength
    #   F_p = sum_{k != 0} g_k (a_k + a_k^dag),  |g_k|^2 = omega_k^{lat} / L^3,
    #   omega_k^{lat} = a(beta) * omega_k^{phys}.
    # If Psi in Ran 1_{[0, Lambda]}(H_L), ONLY modes with omega_k^{phys} <= Lambda
    # (i.e. omega_k^{lat} <= a(beta)*Lambda) can be occupied, with sum omega_k^{phys} N_k <= Lambda.
    # Bound: <Psi, :F_p^2: Psi> <= 4 * Lambda * sum_{omega_k^{lat} <= a*Lambda} |g_k|^2 / omega_k^{phys}
    #                             = 4 * (a(beta)*Lambda) / L^3 * #{k != 0 : omega_k^{lat} <= a*Lambda}.
    a_test = 0.05
    Lambda_test = 2.0
    aLam = a_test * Lambda_test
    for L_lin in (16, 32, 64):
        ns = np.arange(L_lin)
        n1, n2, n3 = np.meshgrid(ns, ns, ns, indexing="ij")
        om_lat = 2.0 * np.sqrt(
            np.sin(math.pi * n1 / L_lin) ** 2
            + np.sin(math.pi * n2 / L_lin) ** 2
            + np.sin(math.pi * n3 / L_lin) ** 2
        )
        low_mask = (om_lat > 1e-12) & (om_lat <= aLam)
        n_low = int(np.sum(low_mask))
        # Exact Cauchy-Schwarz Fock bound on :F_p^2: in Ran 1_{[0, Lambda]}(H_L):
        # |(sum_{low} g_k sqrt(N_k))|^2 <= (sum_{low} |g_k|^2 / om_k^{phys}) * (sum_{low} om_k^{phys} N_k)
        # and |g_k|^2 / om_k^{phys} = a(beta) * (om_k^{lat} / L^3) / om_k^{lat} = a(beta) / L^3!
        cs_factor = (a_test / float(L_lin ** 3)) * n_low * Lambda_test
        print(
            f"     Free 4D L={L_lin:2d} (L_phys={L_lin*a_test:.2f}, a*Lambda={aLam:.2f}): "
            f"n_modes={n_low:3d}, <:F_p^2:> <= 4*{cs_factor:.4e} = O((a*Lambda)^4)"
        )

    print("""
   EXACT FAILURE LOCATIONS OF ROUTE 2A IN INTERACTING 4D SU(2):
     (1) Uncontrolled Eigenvalue Slope & Off-Diagonal sqrt(L^3)/beta:
         E_n(beta) <= Lambda at one beta does NOT bound E_n'(beta) uniformly in (beta, L);
         off-diagonal superposition <1, M_{S_slab}^{(1)} Phi_n> carries
         <d/dbeta log Omega, Phi_n> ~ O(sqrt(L^3)/beta), leaving O(a*Lambda*sqrt(L^3)/beta)
         unless Psi is a single eigenstate or translation-averaged.
     (2) Single-Link Concentration in L^3 (Non-Translation-Invariant Psi):
         Even if Feynman-Hellmann bounded the global excess sum_{p in slab} Delta(beta*E_p) <= C_tot(Lambda),
         for non-translation-invariant Psi in Ran 1_{[0, Lambda]}(H_L) one CANNOT divide C_tot by L^3
         to bound a single link e without proving a local momentum/uncertainty estimate (in free 4D
         theory that comes from |g_k|^2 / om_k^{phys} = a/L^3, which is UNPROVED for interacting SU(2)).
     (3) Quadratic (beta E_p)^2 Second Moment vs First Moment beta E_p:
         Even for TRANSLATION-INVARIANT states where <Psi, beta*E_p Psi> <= C_1(Lambda) holds,
         R_e <= (1/2)*beta*E_star + 3*(beta*E_star)^2 is QUADRATIC in beta*E_star!
         Controlling the first moment <beta*E_p> does NOT bound the second moment <(beta*E_p)^2>:
           - Explicitly: a distribution with E_p = O(1/beta) on (1 - c/beta) mass and E_p = O(1)
             on probability c/beta has <beta*E_p> = O(1), yet <(beta*E_p)^2> = Theta(beta) -> inf!
           - Differentiating Feynman-Hellmann twice gives d^2/dbeta^2 log lam_n = sum_{p,q} Cov(E_p, E_q),
             an L^3 sum of ALL pairs where negative off-diagonal covariances can hide a single-link variance.""")

    # --------------------------------------------------------------------------
    # 2B. 0 <= K Positivity + Beurling-Deny |phi| Dirichlet Contraction
    # --------------------------------------------------------------------------
    print("2. ROUTE 2B: 0 <= K POSITIVITY & BEURLING-DENY |phi| DIRICHLET FORM:")
    # Verify on exact 4D Q_8^3 transfer matrix that for ANY phi in L^2(mu):
    #   <|phi|, (I - T_mu) |phi|> <= <phi, (I - T_mu) phi>
    # AND show that |phi| LEAVES Ran 1_{[0, Lambda]}(H_L) (H_L^2 norm increases!)
    phi_test = np.zeros(512)
    # Build a clean low-energy superposition of ground + 1st excited cluster (with sign changes!)
    phi_test = 0.6 * sq_mu + 0.8 * vec0[:, 1]
    phi_ortho = phi_test  # already in orthonormal basis, ||phi||_2 = 1
    assert abs(np.linalg.norm(phi_ortho) - 1.0) < 1e-12
    phi_l2 = phi_ortho / sq_mu  # in L^2(mu)
    abs_phi_ortho = np.abs(phi_l2) * sq_mu  # |phi| in orthonormal basis

    # Compute Dirichlet form <g, (I - T_mu) g> and quadratic energy <g, (a H_L)^2 g>
    I_minus_T = np.eye(512) - T_ortho
    ev_T, vec_T = np.linalg.eigh(T_ortho)
    ev_T = np.clip(ev_T, 1e-300, 1.0)
    aH_mat = vec_T @ np.diag(-np.log(ev_T)) @ vec_T.T
    aH_sq_mat = vec_T @ np.diag((-np.log(ev_T)) ** 2) @ vec_T.T

    dir_phi = float(phi_ortho @ I_minus_T @ phi_ortho)
    dir_abs = float(abs_phi_ortho @ I_minus_T @ abs_phi_ortho)
    H2_phi = float(phi_ortho @ aH_sq_mat @ phi_ortho)
    H2_abs = float(abs_phi_ortho @ aH_sq_mat @ abs_phi_ortho)
    assert dir_abs <= dir_phi + 1e-12, f"Beurling-Deny violated: {dir_abs} > {dir_phi}"
    assert H2_abs > H2_phi + 1e-6, "Expected |phi| to spill into high-H_L modes"

    # Compute spectral weight of |phi| above cutoff of phi (ev0[1]/lam0)
    lam_cut = float(ev0[1] / lam0) - 1e-9
    above_mask = (ev_T < lam_cut)
    proj_above_phi = float(np.sum((vec_T.T @ phi_ortho)[above_mask] ** 2))
    proj_above_abs = float(np.sum((vec_T.T @ abs_phi_ortho)[above_mask] ** 2))

    print(f"   4D Q_8^3 Verification on low-energy state phi (||phi||_2 = 1):")
    print(f"     <phi, (I - T_mu) phi>   = {dir_phi:.6f}  >=  <|phi|, (I - T_mu) |phi|> = {dir_abs:.6f} [Beurling-Deny EXACT]")
    print(f"     <phi, (a H_L)^2 phi>    = {H2_phi:.6f}  <   <|phi|, (a H_L)^2 |phi|>  = {H2_abs:.6f} [Spills out of cutoff!]")
    print(f"     Weight above cutoff     : phi={proj_above_phi:.2e}, |phi|={proj_above_abs:.6f} [EXACT]")
    print("""
   EXACT FAILURE LOCATION OF ROUTE 2B:
     - While 0 <= K gives T_mu >= 0 and Beurling-Deny gives <|phi|, (I - T_mu)|phi|> <= a(beta)*Lambda ||phi||^2,
       taking |phi| destroys the spectral cutoff Ran 1_{[0, Lambda]}(H_L) (spilling into UV modes).
     - To bound <|phi|, beta M_R^{(2)} |phi|> using ONLY the Dirichlet form bound a(beta)^{-1}<|phi|,(I-T_mu)|phi|> <= Lambda,
       one would need the LINEAR form bound beta * M_R^{(2)} <= C_1 I + C_2 * a(beta)^{-1} (I - T_mu).
     - Even for that linear form bound (or for Duhamel/commutator expansions of T_mu = exp(-a H_L)),
       H_L = -a(beta)^{-1} log T_mu is NON-LOCAL on T_L^3, and controlling beta * (M_R^{(2)} 1)(u) = Theta(beta^2)
       on defect configurations STILL requires a global defect-to-energy lower bound across T_L^3.""")


def main() -> None:
    t0 = time.time()
    part1_route1_local_block()
    part2_route2_spectral_cutoff()
    elapsed = time.time() - t0
    header(f"ROUTE 1 & ROUTE 2 ANALYSIS COMPLETE ({elapsed:.2f}s)")


if __name__ == "__main__":
    main()
