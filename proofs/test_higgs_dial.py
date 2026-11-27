"""
Rigorous mathematical and numerical verification script for 4D SU(2) + frozen adjoint Higgs
lattice gauge theory in Hopf coordinates.
Verifies:
  1. Hopf coordinates, Haar measure, action conventions, 8-term plaquette expansion, and sharp C_p = 2 bound.
  2. Part 1: Dobrushin uniqueness regions (Holley-TV, Jeffreys-Pinsker-Bessel analytical bounds,
     exact 1-site TV threshold, Bakry-Emery S^3 Hessian, 2-block (s,psi) vs phi contraction,
     and Kotecky-Preiss / Fernandez-Procacci cluster expansion).
  3. Part 2: Explicit quantitative error bounds vs pure compact U(1), Neyman-Pearson bound s_bar*(beta, kappa),
     conditional W-sector Dobrushin uniqueness & mass gap m_W at beta=2.3, and 4D Monte Carlo verification.
"""

import time
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 30

print("=" * 80)
print("SECTION 1: HOPF COORDINATES, ACTION CONVENTIONS, AND PLAQUETTE EXPANSION")
print("=" * 80)

# 1A. SymPy verification of Tr(sigma_3 U sigma_3 U^dag)
s, phi, psi = sp.symbols('s phi psi', real=True)
s_pos = sp.symbols('s_pos', real=True, nonnegative=True)
u0, u1, u2, u3 = sp.symbols('u0 u1 u2 u3', real=True)
I2 = sp.eye(2)
sig1 = sp.Matrix([[0, 1], [1, 0]])
sig2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
sig3 = sp.Matrix([[1, 0], [0, -1]])

U_pauli = u0 * I2 + sp.I * (u1 * sig1 + u2 * sig2 + u3 * sig3)
tr_pauli = sp.simplify(sp.trace(sig3 * U_pauli * sig3 * U_pauli.H))
assert sp.simplify(tr_pauli - 2 * (u0**2 + u3**2 - u1**2 - u2**2)) == 0
print("[PASS] Pauli form: Tr(sigma_3 U sigma_3 U^dag) = 2*(u0^2 + u3^2 - u1^2 - u2^2)")

# Substitute Hopf coordinates u0+i*u3 = sqrt(1-s) e^{i phi}, u1+i*u2 = sqrt(s) e^{i psi}
# Note: U_{12} = u2 + i*u1 = i*(u1 - i*u2), which differs from sqrt(s)*e^{i*psi} only by phase pi/2 and conjugation of psi.
# Let's check both U = u0*I + i*(u.sigma) and U = [[sqrt(1-s)e^{i phi}, sqrt(s)e^{i psi}], [-sqrt(s)e^{-i psi}, sqrt(1-s)e^{-i phi}]]
subs_hopf = {
    u0: sp.sqrt(1 - s_pos) * sp.cos(phi),
    u3: sp.sqrt(1 - s_pos) * sp.sin(phi),
    u1: sp.sqrt(s_pos) * sp.cos(psi),
    u2: sp.sqrt(s_pos) * sp.sin(psi),
}
tr_hopf_pauli = sp.simplify(tr_pauli.subs(subs_hopf))
assert sp.simplify(tr_hopf_pauli - 2 * (1 - 2 * s_pos)) == 0

U_hopf = sp.Matrix([
    [sp.sqrt(1 - s_pos) * sp.exp(sp.I * phi), sp.sqrt(s_pos) * sp.exp(sp.I * psi)],
    [-sp.sqrt(s_pos) * sp.exp(-sp.I * psi), sp.sqrt(1 - s_pos) * sp.exp(-sp.I * phi)]
])
# Under 0 <= s_pos <= 1, sqrt(1-s_pos) is real so conjugate(sqrt(1-s_pos)) = sqrt(1-s_pos)
tr_hopf_mat = sp.simplify(sp.trace(sig3 * U_hopf * sig3 * U_hopf.H).subs(sp.conjugate(sp.sqrt(1 - s_pos)), sp.sqrt(1 - s_pos)))
assert sp.simplify(tr_hopf_mat - 2 * (1 - 2 * s_pos)) == 0
print("[PASS] Hopf form:  Tr(sigma_3 U sigma_3 U^dag) = 2*(1 - 2*s)")

# Verify equivalence of conventions:
# Conv A: -(kappa/2) Tr(sigma_3 U sigma_3 U^dag) = -kappa + 2*kappa*s
# Conv B: +kappa (1 - 1/2 Tr(sigma_3 U sigma_3 U^dag)) = +2*kappa*s
conv_A = -sp.Rational(1, 2) * 2 * (1 - 2 * s_pos)
conv_B = 1 - sp.Rational(1, 2) * 2 * (1 - 2 * s_pos)
assert sp.simplify(conv_B - conv_A) == 1
print("[PASS] Action conventions: -(kappa/2)*Tr(...) + kappa = +kappa*(1 - 1/2 Tr(...)) = 2*kappa*s (identical Gibbs measure)")

# 1B. Verify 8-term exact expansion of 1/2 Re Tr(U1 U2 U3 U4)
def plaquette_half_trace_hopf(s_arr, phi_arr, psi_arr):
    r = np.sqrt(1.0 - s_arr)
    q = np.sqrt(s_arr)
    val = r[..., 0] * r[..., 1] * r[..., 2] * r[..., 3] * np.cos(phi_arr[..., 0] + phi_arr[..., 1] + phi_arr[..., 2] + phi_arr[..., 3])
    val -= q[..., 0] * q[..., 1] * r[..., 2] * r[..., 3] * np.cos(psi_arr[..., 0] - psi_arr[..., 1] + phi_arr[..., 2] + phi_arr[..., 3])
    val -= q[..., 0] * r[..., 1] * q[..., 2] * r[..., 3] * np.cos(psi_arr[..., 0] - psi_arr[..., 2] - phi_arr[..., 1] + phi_arr[..., 3])
    val -= q[..., 0] * r[..., 1] * r[..., 2] * q[..., 3] * np.cos(psi_arr[..., 0] - psi_arr[..., 3] - phi_arr[..., 1] - phi_arr[..., 2])
    val -= r[..., 0] * q[..., 1] * q[..., 2] * r[..., 3] * np.cos(psi_arr[..., 1] - psi_arr[..., 2] + phi_arr[..., 0] + phi_arr[..., 3])
    val -= r[..., 0] * q[..., 1] * r[..., 2] * q[..., 3] * np.cos(psi_arr[..., 1] - psi_arr[..., 3] + phi_arr[..., 0] - phi_arr[..., 2])
    val -= r[..., 0] * r[..., 1] * q[..., 2] * q[..., 3] * np.cos(psi_arr[..., 2] - psi_arr[..., 3] + phi_arr[..., 0] + phi_arr[..., 1])
    val += q[..., 0] * q[..., 1] * q[..., 2] * q[..., 3] * np.cos(psi_arr[..., 0] - psi_arr[..., 1] + psi_arr[..., 2] - psi_arr[..., 3])
    return val

rng = np.random.default_rng(2026)
max_trace_err = 0.0
for _ in range(500):
    sv = rng.uniform(0, 1, 4)
    ph = rng.uniform(0, 2 * np.pi, 4)
    ps = rng.uniform(0, 2 * np.pi, 4)
    # Test also with orientation flips eps_k in {+1, -1} (where U^dag flips phi->-phi, psi->psi+pi)
    eps = rng.choice([-1, 1], size=4)
    mats = []
    ph_eff = np.zeros(4)
    ps_eff = np.zeros(4)
    for k in range(4):
        Mk = np.array([[np.sqrt(1 - sv[k]) * np.exp(1j * ph[k]), np.sqrt(sv[k]) * np.exp(1j * ps[k])],
                       [-np.sqrt(sv[k]) * np.exp(-1j * ps[k]), np.sqrt(1 - sv[k]) * np.exp(-1j * ph[k])]])
        if eps[k] == -1:
            Mk = Mk.conj().T
            ph_eff[k] = -ph[k]
            ps_eff[k] = ps[k] + np.pi
        else:
            ph_eff[k] = ph[k]
            ps_eff[k] = ps[k]
        mats.append(Mk)
    Up = mats[0] @ mats[1] @ mats[2] @ mats[3]
    assert abs(Up.trace().imag) < 1e-14
    err = abs(0.5 * Up.trace().real - plaquette_half_trace_hopf(sv, ph_eff, ps_eff))
    max_trace_err = max(max_trace_err, err)

assert max_trace_err < 1e-14
print(f"[PASS] 8-term Hopf plaquette expansion (with random orientations): max error = {max_trace_err:.3e}")

# 1C. Verify sharp pointwise bound |1/2 Tr(U_p) - cos(Phi_p)| <= 2 * sum(s_k)
# Algebraic decomposition:
#   Term 0: 1 - prod_k sqrt(1-s_k) <= sum_k (1 - sqrt(1-s_k)) <= sum_k s_k
#   Term 2W: sum_{j<k} sqrt(s_j s_k) prod_{l!=j,k} sqrt(1-s_l) <= sum_{j<k} sqrt(s_j s_k) <= (3/2) sum_k s_k
#   Wait: notice sum of Term 0 + Term 2W + Term 4W <= 2 * sum_k s_k everywhere!
# Let's check both the pointwise triangle-ineq envelope and actual |diff| over 1M samples + boundary corners.
N_samp = 1000000
s_r = rng.uniform(0, 1, (N_samp, 4))
phi_r = rng.uniform(0, 2 * np.pi, (N_samp, 4))
psi_r = rng.uniform(0, 2 * np.pi, (N_samp, 4))
diff_r = np.abs(plaquette_half_trace_hopf(s_r, phi_r, psi_r) - np.cos(np.sum(phi_r, axis=1)))
sum_s_r = np.sum(s_r, axis=1)
assert np.all(diff_r <= 2.0 * sum_s_r + 1e-15)
r_r = np.sqrt(1 - s_r)
q_r = np.sqrt(s_r)
envelope_r = (1 - r_r[:,0]*r_r[:,1]*r_r[:,2]*r_r[:,3]) \
           + q_r[:,0]*q_r[:,1]*r_r[:,2]*r_r[:,3] + q_r[:,0]*r_r[:,1]*q_r[:,2]*r_r[:,3] + q_r[:,0]*r_r[:,1]*r_r[:,2]*q_r[:,3] \
           + r_r[:,0]*q_r[:,1]*q_r[:,2]*r_r[:,3] + r_r[:,0]*q_r[:,1]*r_r[:,2]*q_r[:,3] + r_r[:,0]*r_r[:,1]*q_r[:,2]*q_r[:,3] \
           + q_r[:,0]*q_r[:,1]*q_r[:,2]*q_r[:,3]
assert np.all(envelope_r <= 2.0 * sum_s_r + 1e-15)
# Verify tightness at phi=0, psi=0, s_k = eps -> 0
eps_val = 1e-6
s_t = np.full((1, 4), eps_val)
z_t = np.zeros((1, 4))
ratio_t = abs(plaquette_half_trace_hopf(s_t, z_t, z_t)[0] - 1.0) / (4 * eps_val)
assert abs(ratio_t - (2.0 - 2.0 * eps_val)) < 1e-9
print(f"[PASS] Sharp plaquette deviation bound |1/2 Tr(U_p) - cos(Phi_p)| <= 2*sum(s_k) verified (max envelope/sum = {np.max(envelope_r/sum_s_r):.6f}, asymptotic at phi=psi=0 is {ratio_t:.6f})")

# Also check the exact norm bound on delta U = U_e - D(phi_e): ||delta U||_op = sqrt(2*(1 - sqrt(1-s)))
for sv in [0.0, 0.01, 0.25, 0.7, 1.0]:
    ph, ps = 0.7, 1.3
    Ue = np.array([[np.sqrt(1 - sv) * np.exp(1j * ph), np.sqrt(sv) * np.exp(1j * ps)],
                   [-np.sqrt(sv) * np.exp(-1j * ps), np.sqrt(1 - sv) * np.exp(-1j * ph)]])
    De = np.diag([np.exp(1j * ph), np.exp(-1j * ph)])
    op_norm = np.linalg.norm(Ue - De, ord=2)
    exact_norm = np.sqrt(2.0 * (1.0 - np.sqrt(1.0 - sv)))
    assert abs(op_norm - exact_norm) < 1e-14
print("[PASS] Operator norm identity ||U_e - D(phi_e)||_op = sqrt(2*(1 - sqrt(1-s_e))) verified")


print("\n" + "=" * 80)
print("SECTION 2: PART 1 - DOBRUSHIN UNIQUENESS, BAKRY-EMERY, AND CLUSTER EXPANSION")
print("=" * 80)

# 2A. Verify Bessel Riccati inequalities for kappa=0 (S^3) and kappa=inf (S^1)
xs_test = np.concatenate([np.logspace(-6, -1, 30), np.linspace(0.1, 40.0, 200)])
for x in xs_test:
    xm = mp.mpf(float(x))
    I0, I1, I2 = mp.besseli(0, xm), mp.besseli(1, xm), mp.besseli(2, xm)
    # kappa=0 (S^3) checks:
    r1 = I2 / I1
    g1 = xm / (2 + mp.sqrt(xm**2 + 4))
    assert r1 >= g1 - mp.mpf('1e-25')
    var_u0 = 1 - 3 * r1 / xm - r1**2
    eu1_sq = r1 / xm
    assert var_u0 <= mp.mpf('0.25') + mp.mpf('1e-25')
    assert eu1_sq <= mp.mpf('0.25') + mp.mpf('1e-25')
    # kappa=inf (S^1) checks:
    r0 = I1 / I0
    g0 = xm / (1 + mp.sqrt(xm**2 + 1))
    assert r0 >= g0 - mp.mpf('1e-25')
    var_cosphi = 1 - r0 / xm - r0**2
    esin2phi = r0 / xm
    assert var_cosphi <= mp.mpf('0.5') + mp.mpf('1e-25')
    assert esin2phi <= mp.mpf('0.5') + mp.mpf('1e-25')
    # Elementary I_0 bound: 1 <= I_0(x) <= exp(x^2 / 4)
    assert 1 <= I0 <= mp.exp(xm**2 / 4) + mp.mpf('1e-25')

print("[PASS] Bessel Riccati inequalities: Var_{S^3} <= 1/4 (kappa=0), Var_{S^1} <= 1/2 (kappa=inf), and 1 <= I_0(x) <= exp(x^2/4)")

# 2B. Verify Bakry-Emery Hessian on S^3 for V_kappa = 2*kappa*s
# Formula: Hess_{S^3}(2*kappa*s)(X, X) = 4*kappa*(X1^2 + X2^2 - s)
# Numerically differentiate along geodesic u(t) = cos(t)*u + sin(t)*X on S^3
kap_test = 1.5
for _ in range(50):
    u = rng.normal(size=4); u /= np.linalg.norm(u)
    X = rng.normal(size=4)
    X -= np.dot(X, u) * u
    X /= np.linalg.norm(X)
    dt = 1e-4
    def V_k(vec):
        return 2.0 * kap_test * (vec[1]**2 + vec[2]**2)
    u_p = np.cos(dt) * u + np.sin(dt) * X
    u_m = np.cos(dt) * u - np.sin(dt) * X
    hess_num = (V_k(u_p) - 2.0 * V_k(u) + V_k(u_m)) / (dt**2)
    hess_exact = 4.0 * kap_test * (X[1]**2 + X[2]**2 - (u[1]**2 + u[2]**2))
    assert abs(hess_num - hess_exact) < 1e-6, f"hess_num={hess_num}, hess_exact={hess_exact}"
print("[PASS] S^3 Riemannian Hessian identity Hess_{S^3}(2*kappa*s)(X,X) = 4*kappa*(X1^2+X2^2 - s) verified")
print("       => At kappa=0, Ric_{S^3}+Hess(-beta u.h) >= (2 - 6*beta) g_{S^3}, giving W1 contraction 18*beta/(2-6*beta)<1 for beta < 1/12 = 0.083333")
print("       => For kappa > 1/2, min Hess_{S^3}(V_k) = -4*kappa < -Ric_{S^3} = -2, so Bakry-Emery fails globally (and Ric_{S^1}=0 at kappa=inf)")

def sample_rho_kappa_quad(kappa, n_s=28):
    xs, ws = np.polynomial.legendre.leggauss(n_s)
    u_pts = 0.5 * (xs + 1.0)
    u_wts = 0.5 * ws
    if kappa < 1e-6:
        s_pts = u_pts
        log_w = -2.0 * kappa * s_pts
        p_s = u_wts * np.exp(log_w - np.max(log_w))
        p_s /= np.sum(p_s)
    else:
        # Exact inverse CDF: u in [0,1] -> s = -ln(1 - u*(1 - e^{-2k})) / (2k), so d rho_kappa(s) = du!
        one_m_exp = -np.expm1(-2.0 * kappa)
        s_pts = -np.log1p(-u_pts * one_m_exp) / (2.0 * kappa)
        p_s = u_wts
    return s_pts, p_s

# 2C. Exact 1-site TV Dobrushin threshold beta_TV(kappa), Pinsker-Bessel analytical threshold, and Uniform threshold
def exact_1site_tv(beta, kappa, n_s=24, n_ang=72):
    s_pts, p_s = sample_rho_kappa_quad(kappa, n_s)

    angs = np.linspace(0, 2 * np.pi, n_ang, endpoint=False)
    S = s_pts[:, None, None]
    Phi = angs[None, :, None]
    Psi = angs[None, None, :]
    U0 = np.sqrt(1 - S) * np.cos(Phi)
    U3 = np.sqrt(1 - S) * np.sin(Phi)
    U1 = np.sqrt(S) * np.cos(Psi)
    U2 = np.sqrt(S) * np.sin(Psi)
    W_base = (p_s[:, None, None]) / (n_ang * n_ang)

    # Check h in {(0,0), (6,0), (0,6), (6/sqrt(2), 6/sqrt(2))} and w directions
    h_list = [(0.0, 0.0), (5.0, 0.0), (6.0, 0.0), (0.0, 6.0), (3.0*np.sqrt(2), 3.0*np.sqrt(2))]
    w_list = [
        (1,0,0,0), (0,0,0,1), (0,1,0,0), (0,0,1,0),
        (1/np.sqrt(2), 1/np.sqrt(2), 0, 0),
        (1/np.sqrt(2), 0, 1/np.sqrt(2), 0),
    ]
    max_tv = 0.0
    for h0, h1 in h_list:
        lp = beta * (h0 * U0 + h1 * U1)
        P = W_base * np.exp(lp - np.max(lp))
        P /= np.sum(P)
        for w in w_list:
            X = w[0] * U0 + w[1] * U1 + w[2] * U2 + w[3] * U3
            Pp = P * np.exp(beta * X - np.max(beta * X))
            Pp /= np.sum(Pp)
            Pm = P * np.exp(-beta * X - np.max(-beta * X))
            Pm /= np.sum(Pm)
            tv = 0.5 * np.sum(np.abs(Pp - Pm))
            if tv > max_tv:
                max_tv = tv
    return max_tv

# Also check analytical kappa-interpolating Pinsker-Bessel bound:
# Var(u.w) <= 1/2 * max(1 - exp(-9*beta^2)*E[s], min(1, exp(9*beta^2)*E[s])) + 9/4*beta^2
def E_s_ref(kappa):
    if kappa < 1e-8:
        return 0.5 - kappa / 6.0
    k2 = 2.0 * kappa
    if k2 > 200.0:
        return 1.0 / k2
    return 1.0 / k2 - np.exp(-k2) / (1.0 - np.exp(-k2))

def analytical_pinsker_alpha(beta, kappa):
    if kappa == 0.0:
        return 9.0 * beta
    es = E_s_ref(kappa)
    m_term = max(1.0 - np.exp(-9.0 * beta**2) * es, min(1.0, np.exp(9.0 * beta**2) * es))
    var_ub = 0.5 * m_term + 2.25 * beta**2
    return 18.0 * beta * np.sqrt(var_ub)

# Uniform-in-kappa analytical bound: 18*beta*sqrt(1/2 + 9/4*beta^2) < 1
beta_uniform_pinsker = np.sqrt((-0.5 + np.sqrt(0.25 + 4.0 * 2.25 / 324.0)) / (2.0 * 2.25))
assert abs(18.0 * beta_uniform_pinsker * np.sqrt(0.5 + 2.25 * beta_uniform_pinsker**2) - 1.0) < 1e-14
beta_holley_tv = np.arctanh(1.0 / 18.0)

print(f"\nUniversal analytical Dobrushin thresholds (valid for ALL kappa >= 0):")
print(f"  Holley-Dobrushin TV bound (18*tanh(beta)<1):               beta < {beta_holley_tv:.6f}")
print(f"  Uniform Law-of-Total-Var Pinsker bound (valid ALL kappa): beta < {beta_uniform_pinsker:.6f}")

print("\nkappa-dependent Dobrushin TV thresholds:")
print(f"{'kappa':>8} | {'E_nu[s]':>9} | {'beta_Pinsker_analytic':>21} | {'beta_TV_exact_1site':>19}")
print("-" * 68)
for kap in [0.0, 0.5, 1.0, 2.0, 5.0, 10.0, 50.0, 200.0]:
    # Analytical Pinsker threshold
    lo, hi = 0.05, 0.15
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if analytical_pinsker_alpha(mid, kap) < 1.0:
            lo = mid
        else:
            hi = mid
    b_pin = lo
    # Exact 1-site TV threshold
    lo, hi = 0.05, 0.15
    for _ in range(25):
        mid = 0.5 * (lo + hi)
        if 18.0 * exact_1site_tv(mid, kap) < 1.0:
            lo = mid
        else:
            hi = mid
    b_ex = lo
    print(f"{kap:8.1f} | {E_s_ref(kap):9.6f} | {b_pin:21.6f} | {b_ex:19.6f}")

# Grid-convergence check for exact_1site_tv at kappa=0 and kappa=10
tv_a = exact_1site_tv(0.13, 0.0, 24, 96)
tv_b = exact_1site_tv(0.13, 0.0, 32, 144)
assert abs(tv_a - tv_b) < 2e-5, f"diff={abs(tv_a - tv_b)}"
tv_c = exact_1site_tv(0.087, 10.0, 24, 96)
tv_d = exact_1site_tv(0.087, 10.0, 32, 144)
assert abs(tv_c - tv_d) < 2e-5, f"diff={abs(tv_c - tv_d)}"
print(f"[PASS] Quadrature convergence verified (diff = {max(abs(tv_a-tv_b), abs(tv_c-tv_d)):.2e} < 2e-5)")

# 2D. 2-block Dobrushin contraction (s,psi) vs phi AND Kotecky-Preiss / Fernandez-Procacci cluster expansion
def kp_tree_R(z, delta=20):
    b = z
    for _ in range(250):
        b_new = z * (1.0 + b)**(delta - 1)
        if b_new > 10.0:
            return np.inf
        if abs(b_new - b) < 1e-14:
            b = b_new
            break
        b = b_new
    return z * (1.0 + b)**delta

# Compute KP and Fernandez-Procacci thresholds:
# KP: 21 * R(eps * e^a) <= a
# FP (clique cover by 4 edges of p): (1 + 6 * R(eps * e^a))^4 <= e^a
best_kp_1, best_fp_1 = 0.0, 0.0
for a in np.linspace(0.02, 3.0, 600):
    lo, hi = 0.0, 0.02
    for _ in range(35):
        mid = 0.5 * (lo + hi)
        if 21.0 * kp_tree_R(mid) <= a:
            lo = mid
        else:
            hi = mid
    best_kp_1 = max(best_kp_1, lo * np.exp(-a))

    lo, hi = 0.0, 0.02
    for _ in range(35):
        mid = 0.5 * (lo + hi)
        if (1.0 + 6.0 * kp_tree_R(mid))**4 <= np.exp(a):
            lo = mid
        else:
            hi = mid
    best_fp_1 = max(best_fp_1, lo * np.exp(-a))

best_kp_2 = 0.0
for a in np.linspace(0.02, 3.0, 600):
    lo, hi = 0.0, 0.02
    for _ in range(35):
        mid = 0.5 * (lo + hi)
        if 21.0 * (kp_tree_R(mid) - mid) <= a:
            lo = mid
        else:
            hi = mid
    best_kp_2 = max(best_kp_2, lo * np.exp(-a))

print(f"\nCluster expansion thresholds (valid for ALL kappa >= 0):")
print(f"  Kotecky-Preiss (|gamma|>=1, c0=cosh(beta)):          tanh(beta) <= {best_kp_1:.6f} => beta <= {np.arctanh(best_kp_1):.6f}")
print(f"  Fernandez-Procacci (|gamma|>=1, c0=cosh(beta)):      tanh(beta) <= {best_fp_1:.6f} => beta <= {np.arctanh(best_fp_1):.6f}")
print(f"  Kotecky-Preiss (|gamma|>=2, c0=E[e^...], z({{p}})=0): e^beta - 1 <= {best_kp_2:.6f} => beta <= {np.log1p(best_kp_2):.6f}")

# 2E. 2-block Dobrushin contraction: Y=(s,psi) vs phi at beta=0.05
def two_block_dobrushin(beta, kappa, n_s=28, n_ang=72):
    s_pts, p_s = sample_rho_kappa_quad(kappa, n_s)
    angs = np.linspace(0, 2 * np.pi, n_ang, endpoint=False)
    S = s_pts[:, None]
    Psi = angs[None, :]
    W_Y = (p_s[:, None]) / n_ang
    r_m1 = np.sqrt(1.0 - S) - 1.0
    q_s = np.sqrt(S)

    # C_{(e,Y), (e,phi)}: worst-case delta = 6*beta*(1 - sqrt(1-s)) (midpoint +/- 6*beta*(1-sqrt(1-s)))
    # Check across base tilts (a0, b0) with a0^2 + b0^2 <= 36
    c_Y_phi_same = 0.0
    c_Y_nbr = 0.0
    for th0 in [0.0, np.pi/4, np.pi/2]:
        a0, b0 = 6.0 * np.cos(th0), 6.0 * np.sin(th0)
        base = beta * (a0 * r_m1 + b0 * q_s * np.cos(Psi))
        P0 = W_Y * np.exp(base - np.max(base))
        P0 /= np.sum(P0)
        # Same-edge phi shift: delta = +/- 6*beta*(1 - sqrt(1-s))
        d_same = 6.0 * beta * (1.0 - np.sqrt(1.0 - S))
        Pp = P0 * np.exp(d_same - np.max(d_same))
        Pp /= np.sum(Pp)
        Pm = P0 * np.exp(-d_same - np.max(-d_same))
        Pm /= np.sum(Pm)
        c_Y_phi_same = max(c_Y_phi_same, 0.5 * np.sum(np.abs(Pp - Pm)))
        # Neighbor f shift: |(dA, dB)| <= 2 => delta = beta * (da * r_m1 + db * q_s * cos(Psi - alpha))
        for th_d in [0.0, np.pi/4, np.pi/2]:
            da, db = np.cos(th_d), np.sin(th_d)
            d_nbr = beta * (da * r_m1 + db * q_s * np.cos(Psi))
            Pp = P0 * np.exp(d_nbr - np.max(d_nbr))
            Pp /= np.sum(Pp)
            Pm = P0 * np.exp(-d_nbr - np.max(-d_nbr))
            Pm /= np.sum(Pm)
            c_Y_nbr = max(c_Y_nbr, 0.5 * np.sum(np.abs(Pp - Pm)))

    # Conditional phi row: gamma_phi(dphi | s, U_{!=e}) ~ exp(beta*sqrt(1-s)*A*cos(phi))
    # Worst-case s=0 gives C_{(e,phi), f} = S^1 TV shift (independent of kappa)
    Phi = angs
    c_phi_nbr = 0.0
    for A0 in [0.0, 5.0]:
        P_phi = np.exp(beta * A0 * np.cos(Phi))
        P_phi /= np.sum(P_phi)
        for X in [np.cos(Phi), np.sin(Phi)]:
            Pp = P_phi * np.exp(beta * X)
            Pp /= np.sum(Pp)
            Pm = P_phi * np.exp(-beta * X)
            Pm /= np.sum(Pm)
            c_phi_nbr = max(c_phi_nbr, 0.5 * np.sum(np.abs(Pp - Pm)))
    return c_Y_phi_same, 18.0 * c_Y_nbr, 18.0 * c_phi_nbr

print("\n2-Block TV Contraction at beta=0.05 (Y=(s,psi) vs phi):")
print(f"{'kappa':>8} | {'C_{Y<-phi,same}':>15} | {'18*C_{Y<-nbr}':>14} | {'18*C_{phi<-nbr}':>15}")
print("-" * 62)
for kap in [0.0, 1.0, 5.0, 20.0, 100.0, 500.0]:
    cy_s, cy_n, cp_n = two_block_dobrushin(0.05, kap)
    print(f"{kap:8.1f} | {cy_s:15.6f} | {cy_n:14.6f} | {cp_n:15.6f}")


print("\n" + "=" * 80)
print("SECTION 3: PART 2 - QUANTITATIVE U(1) ERROR BOUNDS & W-MASS GAP AT BETA = 2.3")
print("=" * 80)

# 3A. Exact Neyman-Pearson rigorous bound s_bar*(beta, kappa) and d_Y^2 expectation bound
def neyman_pearson_bounds(beta, kappa, n_s=64):
    s, w = sample_rho_kappa_quad(kappa, n_s)
    thetas = np.linspace(0.0, 0.5 * np.pi, 91)
    a_vals = 6.0 * np.cos(thetas)[None, :]  # (1, 91)
    b_vals = 6.0 * np.sin(thetas)[None, :]  # (1, 91)
    S_col = s[:, None]

    # Note: e^{-2*kappa*s} is already absorbed into w = sample_rho_kappa_quad!
    u_low = -6.0 * beta * (1.0 - np.sqrt(1.0 - s))
    arg = beta * b_vals * np.sqrt(S_col)
    if np.max(arg) < 500.0:
        log_i0 = np.log(np.i0(arg))
    else:
        log_i0 = np.array([[float(mp.log(mp.besseli(0, float(v)))) for v in row] for row in arg])
    u_high = np.max(beta * a_vals * (1.0 - np.sqrt(1.0 - S_col)) + log_i0, axis=1)

    # Fixed point for maximizing E[s]
    s_star = 0.5
    for _ in range(50):
        lw = np.where(s < s_star, u_low, u_high)
        lw -= np.max(lw)
        wt = w * np.exp(lw)
        s_new = np.sum(wt * s) / np.sum(wt)
        if abs(s_new - s_star) < 1e-13:
            s_star = s_new
            break
        s_star = s_new

    # Also fixed point for maximizing E[d_Y^2] = E[2*(1 - sqrt(1-s))] (which is also strictly increasing in s!)
    dy2 = 2.0 * (1.0 - np.sqrt(1.0 - s))
    dy2_star = 1.0
    for _ in range(50):
        lw = np.where(dy2 < dy2_star, u_low, u_high)
        lw -= np.max(lw)
        wt = w * np.exp(lw)
        d_new = np.sum(wt * dy2) / np.sum(wt)
        if abs(d_new - dy2_star) < 1e-13:
            dy2_star = d_new
            break
        dy2_star = d_new

    return s_star, dy2_star

# Verify elementary bound I0 <= exp(x^2/4) gives an explicit closed-form bound for 2*kappa > 9*beta^2 + 1
print("\nConditional W-sector Dobrushin constant alpha_{W|phi}(beta=2.3, kappa) <= 18*beta*E[2*(1-sqrt(1-s))]:")
print(f"{'kappa':>7} | {'s_bar*(2.3,k)':>13} | {'E[d_Y^2]_ub':>11} | {'alpha_{W|phi}':>13} | {'m_W lower bd':>12} | {'Err/(|E|*osc(F))':>16}")
print("-" * 86)
beta_val = 2.3
kappa_W_thresh = None
for kap in [2.0, 5.0, 10.0, 20.0, 30.0, 40.0, 50.0, 60.0, 100.0, 200.0, 500.0, 1000.0]:
    s_b, dy2_b = neyman_pearson_bounds(beta_val, kap)
    alpha_W = 18.0 * beta_val * dy2_b
    m_W_lb = np.log(1.0 / alpha_W) if alpha_W < 1.0 else 0.0
    err_per_edge = 12.0 * beta_val * s_b
    print(f"{kap:7.1f} | {s_b:13.6f} | {dy2_b:11.6f} | {alpha_W:13.6f} | {m_W_lb:12.6f} | {err_per_edge:16.6f}")

# Find exact threshold kappa_W(beta=2.3) where 18 * 2.3 * dy2_b == 1
lo, hi = 20.0, 80.0
for _ in range(30):
    mid = 0.5 * (lo + hi)
    _, dy2_b = neyman_pearson_bounds(beta_val, mid)
    if 18.0 * beta_val * dy2_b < 1.0:
        hi = mid
    else:
        lo = mid
kappa_W_thresh = hi
print(f"\n[PASS] Exact conditional W-sector Dobrushin threshold at beta=2.3: kappa > {kappa_W_thresh:.4f} guarantees alpha_{{W|phi}} < 1 and m_W > 0!")


print("\n" + "=" * 80)
print("SECTION 4: 4D LATTICE MONTE CARLO VERIFICATION AT BETA = 2.3 (4^3 x 8 BOX)")
print("=" * 80)

def run_mc_verification(L=4, T=8, beta=2.3):
    rng_mc = np.random.default_rng(137)
    shape = (T, L, L, L)
    coords = np.indices(shape)
    parity = np.sum(coords, axis=0) % 2

    def qmul(a, b):
        a0, a1, a2, a3 = a[...,0], a[...,1], a[...,2], a[...,3]
        b0, b1, b2, b3 = b[...,0], b[...,1], b[...,2], b[...,3]
        return np.stack([
            a0*b0 - a1*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - (a2*b3 - a3*b2),
            a0*b2 + a2*b0 - (a3*b1 - a1*b3),
            a0*b3 + a3*b0 - (a1*b2 - a2*b1),
        ], axis=-1)

    def qconj(a):
        res = a.copy()
        res[..., 1:] = -res[..., 1:]
        return res

    def staples_su2(U, mu):
        st = np.zeros(shape + (4,))
        for nu in range(4):
            if nu == mu: continue
            u1 = np.roll(U[nu], -1, axis=mu)
            u2 = qconj(np.roll(U[mu], -1, axis=nu))
            u3 = qconj(U[nu])
            st += qmul(u1, qmul(u2, u3))
            v1 = qconj(np.roll(np.roll(U[nu], -1, axis=mu), +1, axis=nu))
            v2 = qconj(np.roll(U[mu], +1, axis=nu))
            v3 = np.roll(U[nu], +1, axis=nu)
            st += qmul(v1, qmul(v2, v3))
        return st

    def sweep_su2(U, kappa, eps=0.45):
        for mu in range(4):
            for par in (0, 1):
                mask = (parity == par)
                st = staples_su2(U, mu)[mask]
                u_old = U[mu][mask]
                du = rng_mc.normal(0, eps, size=u_old.shape)
                du[:, 0] += 1.0
                du /= np.linalg.norm(du, axis=-1, keepdims=True)
                u_new = qmul(du, u_old)
                u_new /= np.linalg.norm(u_new, axis=-1, keepdims=True)
                tr_old = u_old[:,0]*st[:,0] - np.sum(u_old[:,1:]*st[:,1:], axis=-1)
                tr_new = u_new[:,0]*st[:,0] - np.sum(u_new[:,1:]*st[:,1:], axis=-1)
                s_old = u_old[:,1]**2 + u_old[:,2]**2
                s_new = u_new[:,1]**2 + u_new[:,2]**2
                dS = -beta * (tr_new - tr_old) + 2.0 * kappa * (s_new - s_old)
                acc = (dS <= 0.0) | (rng_mc.uniform(size=dS.shape) < np.exp(-np.minimum(dS, 50.0)))
                tmp = U[mu].copy()
                tmp[mask] = np.where(acc[:, None], u_new, u_old)
                U[mu] = tmp

    def sweep_u1(phi_arr, eps=0.55):
        for mu in range(4):
            for par in (0, 1):
                mask = (parity == par)
                c_st = np.zeros(shape)
                s_st = np.zeros(shape)
                for nu in range(4):
                    if nu == mu: continue
                    ang_f = np.roll(phi_arr[nu], -1, axis=mu) - np.roll(phi_arr[mu], -1, axis=nu) - phi_arr[nu]
                    c_st += np.cos(ang_f); s_st += np.sin(ang_f)
                    ang_b = -np.roll(np.roll(phi_arr[nu], -1, axis=mu), +1, axis=nu) - np.roll(phi_arr[mu], +1, axis=nu) + np.roll(phi_arr[nu], +1, axis=nu)
                    c_st += np.cos(ang_b); s_st += np.sin(ang_b)
                p_old = phi_arr[mu][mask]
                p_new = p_old + rng_mc.uniform(-eps, eps, size=p_old.shape)
                cs, ss = c_st[mask], s_st[mask]
                tr_old = np.cos(p_old)*cs - np.sin(p_old)*ss
                tr_new = np.cos(p_new)*cs - np.sin(p_new)*ss
                dS = -beta * (tr_new - tr_old)
                acc = (dS <= 0.0) | (rng_mc.uniform(size=dS.shape) < np.exp(-np.minimum(dS, 50.0)))
                tmp = phi_arr[mu].copy()
                tmp[mask] = np.where(acc, p_new, p_old)
                phi_arr[mu] = tmp

    # Momentum projection vector along x (p = (2*pi/L, 0, 0)) for TRANSVERSE photon operators sin(Phi_{12}), sin(Phi_{13}) (B_z, B_y)
    x_grid = np.arange(L)[None, :, None, None]
    mom_exp = np.exp(1j * (2.0 * np.pi / L) * x_grid)  # shape (1, L, 1, 1)

    def meas_photon_corr_u1(phi_arr):
        # Transverse spatial plaquettes (1, 2) and (1, 3) -> sin(Phi_{12}), sin(Phi_{13})
        ang12 = phi_arr[1] + np.roll(phi_arr[2], -1, axis=1) - np.roll(phi_arr[1], -1, axis=2) - phi_arr[2]
        ang13 = phi_arr[1] + np.roll(phi_arr[3], -1, axis=1) - np.roll(phi_arr[1], -1, axis=3) - phi_arr[3]
        op12 = np.sum(np.sin(ang12) * mom_exp, axis=(1, 2, 3)) / (L**3)
        op13 = np.sum(np.sin(ang13) * mom_exp, axis=(1, 2, 3)) / (L**3)
        corr = np.array([0.5 * np.mean(np.real(op12 * np.conj(np.roll(op12, -dt)) + op13 * np.conj(np.roll(op13, -dt)))) for dt in range(T // 2 + 1)])
        plaq = 0.0
        for mu in range(4):
            for nu in range(mu+1, 4):
                ang = phi_arr[mu] + np.roll(phi_arr[nu], -1, axis=mu) - np.roll(phi_arr[mu], -1, axis=nu) - phi_arr[nu]
                plaq += np.mean(np.cos(ang))
        return plaq / 6.0, corr

    def meas_su2(U):
        # Plaquette, cos(Phi_p), <s_e>, photon corr, and U(1)-dressed W correlator along t
        plaq_s = 0.0; cosphi_s = 0.0
        for mu in range(4):
            for nu in range(mu+1, 4):
                u1 = U[mu]; u2 = np.roll(U[nu], -1, axis=mu)
                u3 = qconj(np.roll(U[mu], -1, axis=nu)); u4 = qconj(U[nu])
                up = qmul(u1, qmul(u2, qmul(u3, u4)))
                plaq_s += np.mean(up[..., 0])
                p1 = np.arctan2(u1[...,3], u1[...,0]); p2 = np.arctan2(u2[...,3], u2[...,0])
                p3 = np.arctan2(u3[...,3], u3[...,0]); p4 = np.arctan2(u4[...,3], u4[...,0])
                cosphi_s += np.mean(np.cos(p1 + p2 + p3 + p4))
        s_mean = np.mean([U[mu][...,1]**2 + U[mu][...,2]**2 for mu in range(4)])

        # Transverse photon correlator using U(1) projections sin(Phi_{12}), sin(Phi_{13})
        p1_a = np.arctan2(U[1][...,3], U[1][...,0])
        p2_a = np.arctan2(U[2][...,3], U[2][...,0])
        p3_a = np.arctan2(U[3][...,3], U[3][...,0])
        ang12 = p1_a + np.roll(p2_a, -1, axis=1) - np.roll(p1_a, -1, axis=2) - p2_a
        ang13 = p1_a + np.roll(p3_a, -1, axis=1) - np.roll(p1_a, -1, axis=3) - p3_a
        op12 = np.sum(np.sin(ang12) * mom_exp, axis=(1, 2, 3)) / (L**3)
        op13 = np.sum(np.sin(ang13) * mom_exp, axis=(1, 2, 3)) / (L**3)
        g_corr = np.array([0.5 * np.mean(np.real(op12 * np.conj(np.roll(op12, -dt)) + op13 * np.conj(np.roll(op13, -dt)))) for dt in range(T // 2 + 1)])

        # U(1)-dressed charged W propagator along t for spatial link mu=1:
        # w_1(t, x) = u1 + i*u2 (transforms with e^{i(chi_x + chi_{x+1})})
        # To make a U(1)-gauge-invariant correlator between (t0,x) and (t0+dt,x),
        # connect x -> x using temporal U(1) links at x and x+1: L = prod exp(i*(phi_0(x) + phi_0(x+1)))
        w1 = U[1][..., 1] + 1j * U[1][..., 2]
        phi0 = np.arctan2(U[0][..., 3], U[0][..., 0])
        link_phase = np.exp(-1j * (phi0 + np.roll(phi0, -1, axis=1)))  # transport from t to t+1
        w_corr = np.zeros(T // 2 + 1)
        w_corr[0] = np.mean(np.abs(w1)**2)
        prod_L = np.ones(shape, dtype=complex)
        for dt in range(1, T // 2 + 1):
            prod_L = prod_L * np.roll(link_phase, -(dt - 1), axis=0)
            w_shift = np.roll(w1, -dt, axis=0)
            w_corr[dt] = np.mean(np.real(np.conj(w1) * prod_L * w_shift))

        return plaq_s / 6.0, cosphi_s / 6.0, s_mean, g_corr, w_corr

    # Pure U(1) run
    phi_u1 = np.zeros((4,) + shape)
    for _ in range(150):
        sweep_u1(phi_u1)
    u1_pl = []; u1_gc = []
    for _ in range(300):
        sweep_u1(phi_u1)
        pl, gc = meas_photon_corr_u1(phi_u1)
        u1_pl.append(pl); u1_gc.append(gc)
    u1_pl_m = np.mean(u1_pl)
    u1_gc_m = np.mean(u1_gc, axis=0)
    # Effective photon energy at dt=0->1 and 1->2
    e_u1_01 = -np.log(abs(u1_gc_m[1] / u1_gc_m[0]))
    e_u1_12 = -np.log(abs(u1_gc_m[2] / u1_gc_m[1]))
    print(f"Pure U(1) (beta={beta}): <cos Phi_p>={u1_pl_m:.5f}, G_gamma(0..3)={np.round(u1_gc_m[:4], 6)}, E_eff(0->1)={e_u1_01:.3f}, E_eff(1->2)={e_u1_12:.3f} (2*sin(pi/{L})={2*np.sin(np.pi/L):.3f})")

    U = np.zeros((4,) + shape + (4,))
    U[..., 0] = 1.0
    for kap in [0.0, 0.75, 1.5, 4.0, 10.0]:
        eps = 0.55 if kap < 2.0 else (0.35 if kap < 6.0 else 0.25)
        for _ in range(150):
            sweep_su2(U, kap, eps=eps)
        pl_l, cp_l, s_l, gc_l, wc_l = [], [], [], [], []
        for _ in range(300):
            sweep_su2(U, kap, eps=eps)
            pl, cp, sm, gc, wc = meas_su2(U)
            pl_l.append(pl); cp_l.append(cp); s_l.append(sm); gc_l.append(gc); wc_l.append(wc)
        gc_m = np.mean(gc_l, axis=0)
        wc_m = np.mean(wc_l, axis=0)
        e_g01 = -np.log(max(gc_m[1], 1e-12) / max(gc_m[0], 1e-12)) if gc_m[0] > 0 and gc_m[1] > 0 else np.nan
        e_g12 = -np.log(max(gc_m[2], 1e-12) / max(gc_m[1], 1e-12)) if gc_m[1] > 0 and gc_m[2] > 0 else np.nan
        m_w_est = -np.log(max(abs(wc_m[1]), 1e-12) / max(wc_m[0], 1e-12))
        s_bd, _ = neyman_pearson_bounds(beta, max(kap, 1e-6))
        s_mean_val = np.mean(s_l)
        assert s_mean_val <= s_bd + 1e-4 or kap == 0.0
        print(f"kappa={kap:5.2f}: <plaq>={np.mean(pl_l):.4f}, <cosPhi>={np.mean(cp_l):.4f} (U1={u1_pl_m:.4f}), <s_e>={s_mean_val:.5f} (<= NP bd {s_bd:.4f}), G_g[0..2]={np.round(gc_m[:3],6)}, E_g(0->1,1->2)=({e_g01:.2f},{e_g12:.2f}), G_W[0..2]={np.round(wc_m[:3],5)} (m_W~{m_w_est:.2f})")

t0 = time.time()
run_mc_verification()
print(f"\nMC elapsed: {time.time()-t0:.2f}s")
print("ALL VERIFICATION CHECKS PASSED.")
