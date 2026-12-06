from itertools import product
from math import log, sqrt
from scipy.special import ive

# Site-reflected blocks, with each plaquette in the strict interior.
for L in (8, 16, 32):
    B = L // 4
    for i,j in ((0,1),(0,3),(1,2)):
        ref = {(1,1,1,1)}
        for mu in (i,j):
            ref |= {tuple(v[d]+(d==mu) for d in range(4)) for v in list(ref)}
        copies = set()
        for b in product(range(B), repeat=4):
            vertices = frozenset(tuple(4*b[d]+(4-v[d] if b[d]%2 else v[d])
                                       for d in range(4)) for v in ref)
            assert len(vertices)==4
            assert all(all(v[d]//4==b[d] and v[d]%4 != 0 for d in range(4)) for v in vertices)
            copies.add(vertices)
        assert len(copies) == (L//4)**4
    assert (3*L**4+1)-(3*L**4-4*L**3+1)==4*L**3

def log_z1(t):
    return 0.0 if t==0 else t+log(2*ive(1,t)/t)

# Stable Bessel eval across the full admissible D range.
for beta in (1,2,10,100,1000,10000):
    for j in range(1,2001):
        k=6
        D=(k*k/2)*j/2000
        u=beta*D
        R=abs(log_z1(beta*sqrt(k*k-2*D))-log_z1(beta*k)+u/k)
        assert R <= u/k + 1e-9, (beta,D,R)
        assert R <= (u+u*u)/beta + 1e-9, (beta,D,R)
print("PASS: dissemination counts at three torus sizes; 12,000 local-error checks")
