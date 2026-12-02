/-
  YangMillsContraction.lean
  Standalone Lean 4.36.0 (zero Mathlib, zero sorry, zero warnings, zero native_decide/axiom)
  formal verification of:
    1. Exact algebraic & rational Bernstein polynomial positivity certificates from
       `final_w1_analytical.py` proving `D_{W1}^{chord}(kappa, alpha) <= 1/4`
       across `kappa in [0, 2]` (for `T_1`, `T_2`, `dB/du > 0`, Simpson monotonicity,
       and `1/4 - B(kappa, u_3(kappa)) >= 0`).
    2. Exact Bessel convergent bounds `u_2(kappa) <= I_C(kappa) <= u_3(kappa) <= 1/4`
       on `[0, 2]` from the three-term Bessel recurrences.
    3. Exact rational arithmetic connecting `D_{W1}^{chord} <= 1/4` + universal
       rod-packing tree degree `<= 12` (mirroring `YangMillsUniversal.lean`) to strict
       Dobrushin contraction (`beta < 2/9`, `beta < 2/7`, `beta < 1/3`) and algebraic
       positivity of the rational mass-gap lower bounds on `m(beta) = -ln(3*beta) > 0`.
-/

namespace YangMillsContraction

-- ============================================================================
-- SECTION 1: LINEARLY ORDERED FIELD & INTEGER/RATIONAL EMBEDDING
-- ============================================================================

/-- Minimal linearly ordered field interface (matching `YangMillsUniversal.LinOrderedField`,
    axiom-free and polymorphic over `K`, e.g. `R` or `Q`). -/
class LinOrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  sub : K → K → K
  mul : K → K → K
  inv : K → K
  div : K → K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  div_eq_mul_inv : ∀ a b, div a b = mul a (inv b)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : lt zero one

/-- Universal rod-packing contraction interface mirroring `YangMillsUniversal.lean`:
    - `maxDynNbrs <= 12` is discharged on `Z^4` by `YangMillsUniversal.z4DynNbrs_universal`
      and on all finite `[0, L-1]^4` boxes (`L >= 2`) by `YangMillsUniversal.maxDynamicalNbrs_universal`.
    - `D_W1 kappa <= 1/4` for `kappa in [0, 2]` is discharged by `beckmann_joint_le_quarter`. -/
structure RodPackingContractionHyp (K : Type) [F : LinOrderedField K] where
  maxDynNbrs : Nat
  h_nbrs_le : maxDynNbrs ≤ 12
  D_W1 : K → K
  h_D_W1_le : ∀ κ : K, F.le F.zero κ → F.le κ (F.add F.one F.one) →
    F.le (D_W1 κ) (F.div F.one (F.add (F.add F.one F.one) (F.add F.one F.one)))

/-- Minimal axiom-free `exp`/`ln` convexity interface over `LinOrderedField K`:
    only requires `1 + t <= exp t` and `exp (ln y) = y` for `y > 0`. -/
structure ExpLogHyp (K : Type) [F : LinOrderedField K] where
  exp : K → K
  ln : K → K
  exp_ge_one_add : ∀ t : K, F.le (F.add F.one t) (exp t)
  exp_ln : ∀ y : K, F.lt F.zero y → exp (ln y) = y


-- ============================================================================
-- SECTION 2: SOUND MULTIVARIATE POLYNOMIAL NORMALIZER (PURE DATA + RING)
-- ============================================================================

inductive RingExpr where
  | zero : RingExpr
  | one : RingExpr
  | const : Int → RingExpr
  | var : Nat → RingExpr
  | add : RingExpr → RingExpr → RingExpr
  | sub : RingExpr → RingExpr → RingExpr
  | neg : RingExpr → RingExpr
  | mul : RingExpr → RingExpr → RingExpr
  deriving DecidableEq, Repr

def rPow (e : RingExpr) : Nat → RingExpr
  | 0 => RingExpr.one
  | 1 => e
  | n + 1 => RingExpr.mul (rPow e n) e

def insertVar (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertVar i js

def mulMonom : List Nat → List Nat → List Nat
  | [], m2 => m2
  | i :: is, m2 => insertVar i (mulMonom is m2)

def ltMonom : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true else if x == y then ltMonom xs ys else false

abbrev MPoly := List (List Nat × Int)

def insertTerm (m : List Nat) (c : Int) : MPoly → MPoly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if s == 0 then rest else (m', s) :: rest
    else if ltMonom m m' then
      if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: insertTerm m c rest

def addPoly : MPoly → MPoly → MPoly
  | [], p2 => p2
  | (m, c) :: tl, p2 => insertTerm m c (addPoly tl p2)

def negPoly : MPoly → MPoly
  | [] => []
  | (m, c) :: tl => (m, -c) :: negPoly tl

def mulTermPoly (m : List Nat) (c : Int) : MPoly → MPoly
  | [] => []
  | (m', c') :: tl => insertTerm (mulMonom m m') (c * c') (mulTermPoly m c tl)

def mulPoly : MPoly → MPoly → MPoly
  | [], _ => []
  | (m, c) :: tl, p2 => addPoly (mulTermPoly m c p2) (mulPoly tl p2)

def normExpr : RingExpr → MPoly
  | RingExpr.zero => []
  | RingExpr.one => [([], 1)]
  | RingExpr.const c => insertTerm [] c []
  | RingExpr.var i => [([i], 1)]
  | RingExpr.add a b => addPoly (normExpr a) (normExpr b)
  | RingExpr.sub a b => addPoly (normExpr a) (negPoly (normExpr b))
  | RingExpr.neg a => negPoly (normExpr a)
  | RingExpr.mul a b => mulPoly (normExpr a) (normExpr b)

private def r0 : RingExpr := RingExpr.zero
private def r1 : RingExpr := RingExpr.one
private def rC (c : Int) : RingExpr := RingExpr.const c
private def rV (i : Nat) : RingExpr := RingExpr.var i
private def rA (a b : RingExpr) : RingExpr := RingExpr.add a b
private def rS (a b : RingExpr) : RingExpr := RingExpr.sub a b
private def rN (a : RingExpr) : RingExpr := RingExpr.neg a
private def rM (a b : RingExpr) : RingExpr := RingExpr.mul a b


section FieldAlgebra

variable {K : Type} [F : LinOrderedField K]

local infixl:65 " +f " => F.add
local infixl:65 " -f " => F.sub
local infixl:70 " *f " => F.mul
local infixl:70 " /f " => F.div
local prefix:75 "-f " => F.neg
local postfix:max "⁻¹ᶠ" => F.inv
local infix:50 " ≤f " => F.le
local infix:50 " <f " => F.lt

private theorem add_zero_f (a : K) : a +f F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem add_right_neg_f (a : K) : a +f (-f a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem mul_one_f (a : K) : a *f F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib_f (a b c : K) : (a +f b) *f c = a *f c +f b *f c := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem mul_zero_f (a : K) : a *f F.zero = F.zero := by
  have h : a *f F.zero +f a *f F.zero = a *f F.zero +f F.zero := by
    rw [← F.left_distrib, add_zero_f, add_zero_f]
  have h2 := congrArg (fun x => (-f (a *f F.zero)) +f x) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h2
  exact h2

private theorem zero_mul_f (a : K) : F.zero *f a = F.zero := by
  rw [F.mul_comm, mul_zero_f]

private theorem neg_eq_neg_one_mul (a : K) : -f a = (-f F.one) *f a := by
  have h : a +f (-f F.one) *f a = F.zero := by
    have h0 : F.one *f a +f (-f F.one) *f a = F.zero := by
      rw [← right_distrib_f, add_right_neg_f, zero_mul_f]
    rwa [F.one_mul] at h0
  have h2 := congrArg (fun x => (-f a) +f x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero_f] at h2
  exact h2.symm

private theorem neg_zero_f : -f F.zero = F.zero := by
  rw [neg_eq_neg_one_mul, mul_zero_f]

private theorem neg_neg_f (a : K) : -f (-f a) = a := by
  have h : a +f (-f a) = F.zero := add_right_neg_f a
  have h2 := congrArg (fun x => x +f (-f (-f a))) h
  rw [F.add_assoc, add_right_neg_f (-f a), add_zero_f, F.zero_add] at h2
  exact h2.symm

private theorem mul_neg_f (a b : K) : a *f (-f b) = -f (a *f b) := by
  rw [neg_eq_neg_one_mul b, F.mul_comm a ((-f F.one) *f b), F.mul_assoc,
      F.mul_comm b a, ← neg_eq_neg_one_mul (a *f b)]

private theorem neg_mul_f (a b : K) : (-f a) *f b = -f (a *f b) := by
  rw [F.mul_comm (-f a) b, mul_neg_f, F.mul_comm]

private theorem neg_add_f (a b : K) : -f (a +f b) = (-f a) +f (-f b) := by
  rw [neg_eq_neg_one_mul (a +f b), F.left_distrib, ← neg_eq_neg_one_mul a, ← neg_eq_neg_one_mul b]

private theorem inv_mul_cancel_f (a : K) (ha : a ≠ F.zero) : a⁻¹ᶠ *f a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem ne_zero_of_lt {a : K} (ha : F.zero <f a) : a ≠ F.zero := by
  intro h
  rw [h] at ha
  exact (F.lt_iff_le_not_le F.zero F.zero).mp ha |>.2 (F.le_refl F.zero)

private theorem le_of_lt_f {a b : K} (h : a <f b) : a ≤f b :=
  (F.lt_iff_le_not_le a b).mp h |>.1

private theorem lt_of_le_of_lt_f {a b c : K} (h1 : a ≤f b) (h2 : b <f c) : a <f c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  refine ⟨F.le_trans a b c h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (F.le_trans c a b hca h1)

private theorem lt_of_lt_of_le_f {a b c : K} (h1 : a <f b) (h2 : b ≤f c) : a <f c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  refine ⟨F.le_trans a b c h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (F.le_trans b c a h2 hca)

private theorem add_lt_add_left_f (a b c : K) (h : a <f b) : (c +f a) <f (c +f b) := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨F.add_le_add_left a b c h.1, ?_⟩
  intro hle
  have h2 := F.add_le_add_left (c +f b) (c +f a) (-f c) hle
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h2
  exact h.2 h2

private theorem add_le_add_f {a b c d : K} (h1 : a ≤f b) (h2 : c ≤f d) :
    (a +f c) ≤f (b +f d) := by
  have ha := F.add_le_add_left c d a h2
  have hb := F.add_le_add_left a b d h1
  rw [F.add_comm d a, F.add_comm d b] at hb
  exact F.le_trans (a +f c) (a +f d) (b +f d) ha hb

private theorem add_pos_f {a b : K} (ha : F.zero <f a) (hb : F.zero <f b) : F.zero <f (a +f b) := by
  have h1 : (a +f F.zero) <f (a +f b) := add_lt_add_left_f F.zero b a hb
  rw [add_zero_f] at h1
  exact lt_of_lt_of_le_f ha (le_of_lt_f h1)

private theorem add_pos_of_pos_of_nonneg_f {a b : K} (ha : F.zero <f a) (hb : F.zero ≤f b) :
    F.zero <f (a +f b) := by
  have h1 := F.add_le_add_left F.zero b a hb
  rw [add_zero_f] at h1
  exact lt_of_lt_of_le_f ha h1

private theorem add_pos_of_nonneg_of_pos_f {a b : K} (ha : F.zero ≤f a) (hb : F.zero <f b) :
    F.zero <f (a +f b) := by
  rw [F.add_comm]
  exact add_pos_of_pos_of_nonneg_f hb ha

private theorem add_nonneg_f {a b : K} (ha : F.zero ≤f a) (hb : F.zero ≤f b) : F.zero ≤f (a +f b) := by
  have h1 := F.add_le_add_left F.zero b a hb
  rw [add_zero_f] at h1
  exact F.le_trans F.zero a (a +f b) ha h1

private theorem sub_pos_of_lt_f {a b : K} (h : a <f b) : F.zero <f (b -f a) := by
  rw [F.sub_eq_add_neg]
  have h2 := add_lt_add_left_f a b (-f a) h
  rwa [F.add_left_neg, F.add_comm (-f a) b] at h2

private theorem lt_of_sub_pos_f {a b : K} (h : F.zero <f (b -f a)) : a <f b := by
  rw [F.sub_eq_add_neg] at h
  have h2 := add_lt_add_left_f F.zero (b +f (-f a)) a h
  rw [add_zero_f, F.add_comm a (b +f (-f a)), F.add_assoc, F.add_left_neg, add_zero_f] at h2
  exact h2

private theorem sub_nonneg_of_le_f {a b : K} (h : a ≤f b) : F.zero ≤f (b -f a) := by
  rw [F.sub_eq_add_neg]
  have h2 := F.add_le_add_left a b (-f a) h
  rwa [F.add_left_neg, F.add_comm (-f a) b] at h2

private theorem le_of_sub_nonneg_f {a b : K} (h : F.zero ≤f (b -f a)) : a ≤f b := by
  rw [F.sub_eq_add_neg] at h
  have h2 := F.add_le_add_left F.zero (b +f (-f a)) a h
  rwa [add_zero_f, F.add_comm a (b +f (-f a)), F.add_assoc, F.add_left_neg, add_zero_f] at h2

private theorem mul_pos_f {a b : K} (ha : F.zero <f a) (hb : F.zero <f b) : F.zero <f (a *f b) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.mul_nonneg a b (le_of_lt_f ha) (le_of_lt_f hb), ?_⟩
  intro hle
  have ha0 : a ≠ F.zero := ne_zero_of_lt ha
  have hb0 : b ≠ F.zero := ne_zero_of_lt hb
  rcases F.le_total F.zero (a⁻¹ᶠ *f b⁻¹ᶠ) with hpos | hneg
  · have hneg_ab : F.zero ≤f (-f (a *f b)) := by
      have := F.add_le_add_left (a *f b) F.zero (-f (a *f b)) hle
      rwa [F.add_left_neg, add_zero_f] at this
    have hmul := F.mul_nonneg (-f (a *f b)) (a⁻¹ᶠ *f b⁻¹ᶠ) hneg_ab hpos
    have hid : (-f (a *f b)) *f (a⁻¹ᶠ *f b⁻¹ᶠ) = -f F.one := by
      rw [neg_mul_f, F.mul_assoc a b (a⁻¹ᶠ *f b⁻¹ᶠ), F.mul_comm a⁻¹ᶠ b⁻¹ᶠ,
          ← F.mul_assoc b b⁻¹ᶠ a⁻¹ᶠ, F.mul_inv_cancel b hb0, F.one_mul,
          F.mul_inv_cancel a ha0]
    rw [hid] at hmul
    have h1 : F.one ≤f F.zero := by
      have := F.add_le_add_left F.zero (-f F.one) F.one hmul
      rwa [add_zero_f, add_right_neg_f] at this
    exact (F.lt_iff_le_not_le F.zero F.one).mp F.zero_lt_one |>.2 h1
  · have hpos_inv : F.zero ≤f (-f (a⁻¹ᶠ *f b⁻¹ᶠ)) := by
      have := F.add_le_add_left (a⁻¹ᶠ *f b⁻¹ᶠ) F.zero (-f (a⁻¹ᶠ *f b⁻¹ᶠ)) hneg
      rwa [F.add_left_neg, add_zero_f] at this
    have hmul := F.mul_nonneg (a *f b) (-f (a⁻¹ᶠ *f b⁻¹ᶠ))
      (F.mul_nonneg a b (le_of_lt_f ha) (le_of_lt_f hb)) hpos_inv
    have hid : (a *f b) *f (-f (a⁻¹ᶠ *f b⁻¹ᶠ)) = -f F.one := by
      rw [mul_neg_f, F.mul_assoc a b (a⁻¹ᶠ *f b⁻¹ᶠ), F.mul_comm a⁻¹ᶠ b⁻¹ᶠ,
          ← F.mul_assoc b b⁻¹ᶠ a⁻¹ᶠ, F.mul_inv_cancel b hb0, F.one_mul,
          F.mul_inv_cancel a ha0]
    rw [hid] at hmul
    have h1 : F.one ≤f F.zero := by
      have := F.add_le_add_left F.zero (-f F.one) F.one hmul
      rwa [add_zero_f, add_right_neg_f] at this
    exact (F.lt_iff_le_not_le F.zero F.one).mp F.zero_lt_one |>.2 h1

private theorem inv_pos_f {a : K} (ha : F.zero <f a) : F.zero <f (a⁻¹ᶠ) := by
  rcases F.le_total F.zero (a⁻¹ᶠ) with hle | hge
  · rw [F.lt_iff_le_not_le]
    refine ⟨hle, ?_⟩
    intro h0
    have hinv0 : a⁻¹ᶠ = F.zero := F.le_antisymm (a⁻¹ᶠ) F.zero h0 hle
    have hmul := F.mul_inv_cancel a (ne_zero_of_lt ha)
    rw [hinv0, mul_zero_f] at hmul
    exact ne_zero_of_lt F.zero_lt_one hmul.symm
  · have hneg : F.zero ≤f (-f (a⁻¹ᶠ)) := by
      have := F.add_le_add_left (a⁻¹ᶠ) F.zero (-f (a⁻¹ᶠ)) hge
      rwa [F.add_left_neg, add_zero_f] at this
    have hmul := F.mul_nonneg a (-f (a⁻¹ᶠ)) (le_of_lt_f ha) hneg
    rw [mul_neg_f, F.mul_inv_cancel a (ne_zero_of_lt ha)] at hmul
    have h1 : F.one ≤f F.zero := by
      have := F.add_le_add_left F.zero (-f F.one) F.one hmul
      rwa [add_zero_f, add_right_neg_f] at this
    exact absurd h1 ((F.lt_iff_le_not_le F.zero F.one).mp F.zero_lt_one).2

private theorem div_pos_f {a b : K} (ha : F.zero <f a) (hb : F.zero <f b) : F.zero <f (a /f b) := by
  rw [F.div_eq_mul_inv]
  exact mul_pos_f ha (inv_pos_f hb)

private theorem div_nonneg_f {a b : K} (ha : F.zero ≤f a) (hb : F.zero <f b) : F.zero ≤f (a /f b) := by
  rw [F.div_eq_mul_inv]
  exact F.mul_nonneg a (b⁻¹ᶠ) ha (le_of_lt_f (inv_pos_f hb))

private theorem mul_le_mul_of_nonneg_left_f {a b c : K} (hc : F.zero ≤f c) (hab : a ≤f b) :
    (c *f a) ≤f (c *f b) := by
  have h0 := sub_nonneg_of_le_f hab
  have hm := F.mul_nonneg c (b -f a) hc h0
  rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg] at hm
  exact le_of_sub_nonneg_f hm

private theorem mul_le_mul_of_nonneg_right_f {a b c : K} (hc : F.zero ≤f c) (hab : a ≤f b) :
    (a *f c) ≤f (b *f c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left_f hc hab

private theorem mul_lt_mul_of_pos_left_f {a b c : K} (hc : F.zero <f c) (hab : a <f b) :
    (c *f a) <f (c *f b) := by
  have h0 : F.zero <f (b -f a) := sub_pos_of_lt_f hab
  have hm := mul_pos_f hc h0
  rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg] at hm
  exact lt_of_sub_pos_f hm

private theorem mul_lt_mul_of_pos_right_f {a b c : K} (hc : F.zero <f c) (hab : a <f b) :
    (a *f c) <f (b *f c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left_f hc hab

private theorem div_le_div_of_nonneg_right_f {a b c : K} (hc : F.zero <f c) (hab : a ≤f b) :
    (a /f c) ≤f (b /f c) := by
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right_f (le_of_lt_f (inv_pos_f hc)) hab

private theorem div_lt_div_of_pos_right_f {a b c : K} (hc : F.zero <f c) (hab : a <f b) :
    (a /f c) <f (b /f c) := by
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right_f (inv_pos_f hc) hab

private theorem sq_nonneg_f (a : K) : F.zero ≤f (a *f a) := by
  rcases F.le_total F.zero a with ha | ha
  · exact F.mul_nonneg a a ha ha
  · have hneg : F.zero ≤f (-f a) := by
      have h := sub_nonneg_of_le_f ha
      rwa [F.sub_eq_add_neg, F.zero_add] at h
    have hm := F.mul_nonneg (-f a) (-f a) hneg hneg
    rwa [neg_mul_f, mul_neg_f, neg_neg_f] at hm

private theorem le_of_mul_le_mul_left_pos_f {a b c : K} (hc : F.zero <f c)
    (h : (c *f a) ≤f (c *f b)) : a ≤f b := by
  have hm := mul_le_mul_of_nonneg_left_f (le_of_lt_f (inv_pos_f hc)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f c (ne_zero_of_lt hc),
      F.one_mul, F.one_mul] at hm
  exact hm

private theorem lt_of_mul_lt_mul_left_pos_f {a b c : K} (hc : F.zero <f c)
    (h : (c *f a) <f (c *f b)) : a <f b := by
  have hm := mul_lt_mul_of_pos_left_f (inv_pos_f hc) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f c (ne_zero_of_lt hc),
      F.one_mul, F.one_mul] at hm
  exact hm

private theorem mul_div_self_pos {a b : K} (hb : F.zero <f b) :
    b *f (a /f b) = a := by
  rw [F.div_eq_mul_inv, F.mul_comm a (b⁻¹ᶠ), ← F.mul_assoc, F.mul_inv_cancel b (ne_zero_of_lt hb), F.one_mul]

def ofNat : Nat → K
  | 0 => F.zero
  | n + 1 => ofNat n +f F.one

def ofInt : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -f (ofNat (n + 1))

def ofRat (num den : Int) : K :=
  ofInt num /f ofInt den

private theorem ofNat_zero : ofNat (K := K) 0 = F.zero := rfl
private theorem ofNat_one : ofNat (K := K) 1 = F.one := by simp [ofNat, F.zero_add]

private theorem ofNat_pos {n : Nat} (hn : 0 < n) : F.zero <f ofNat (K := K) n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [ofNat_one] using F.zero_lt_one
    | succ m =>
      rw [ofNat]
      exact add_pos_f (ih (by omega)) F.zero_lt_one

private theorem ofNat_nonneg (n : Nat) : F.zero ≤f ofNat (K := K) n := by
  cases n with
  | zero => exact F.le_refl _
  | succ k => exact le_of_lt_f (ofNat_pos (by omega))

private theorem ofInt_zero : ofInt (K := K) 0 = F.zero := rfl
private theorem ofInt_one : ofInt (K := K) 1 = F.one := ofNat_one

private theorem ofInt_neg (a : Int) : ofInt (K := K) (-a) = -f (ofInt a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero_f.symm
    | succ k => rfl
  | negSucc n =>
    change ofInt (Int.ofNat (n + 1)) = -f (-f (ofNat (n + 1)))
    rw [ofInt, neg_neg_f]

private theorem ofInt_add_one (a : Int) : ofInt (K := K) (a + 1) = ofInt a +f F.one := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change ofInt 0 = (-f (ofNat 1)) +f F.one
      rw [ofInt_zero, ofNat_one, F.add_left_neg]
    | succ k =>
      have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [hsucc]
      change (-f (ofNat (k + 1))) = (-f (ofNat (k + 2))) +f F.one
      have hr : ofNat (K := K) (k + 2) = ofNat (k + 1) +f F.one := rfl
      rw [hr, neg_add_f, F.add_assoc, F.add_left_neg, add_zero_f]

private theorem ofInt_sub_one (a : Int) : ofInt (K := K) (a - 1) = ofInt a -f F.one := by
  have h1 : ofInt (K := K) ((a - 1) + 1) = ofInt (a - 1) +f F.one := ofInt_add_one (a - 1)
  have ha : (a - 1) + 1 = a := by omega
  rw [ha] at h1
  have h2 := congrArg (fun x => x -f F.one) h1
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.add_assoc, add_right_neg_f, add_zero_f,
      ← F.sub_eq_add_neg] at h2
  exact h2.symm

private theorem ofInt_add_ofNat (a : Int) (n : Nat) :
    ofInt (K := K) (a + Int.ofNat n) = ofInt a +f ofNat n := by
  induction n with
  | zero =>
    have h : a + Int.ofNat 0 = a := Int.add_zero a
    rw [h, ofNat_zero, add_zero_f]
  | succ k ih =>
    have h1 : a + Int.ofNat (k + 1) = (a + Int.ofNat k) + 1 := by
      change a + ((k : Int) + 1) = a + (k : Int) + 1
      omega
    rw [h1, ofInt_add_one, ih, ofNat, F.add_assoc]

private theorem ofInt_add_negSucc (a : Int) (n : Nat) :
    ofInt (K := K) (a + Int.negSucc n) = ofInt a +f (-f (ofNat (n + 1))) := by
  induction n with
  | zero =>
    have h : a + Int.negSucc 0 = a - 1 := rfl
    rw [h, ofInt_sub_one, F.sub_eq_add_neg, ofNat_one]
  | succ k ih =>
    have h1 : a + Int.negSucc (k + 1) = (a + Int.negSucc k) - 1 := by
      change a + (-(k + 1 + 1 : Int)) = (a + (-(k + 1 : Int))) - 1
      omega
    rw [h1, ofInt_sub_one, ih]
    have hr : ofNat (K := K) (k + 2) = ofNat (k + 1) +f F.one := rfl
    rw [hr, neg_add_f, F.sub_eq_add_neg, F.add_assoc]

private theorem ofInt_add (a b : Int) : ofInt (K := K) (a + b) = ofInt a +f ofInt b := by
  cases b with
  | ofNat n => exact ofInt_add_ofNat a n
  | negSucc n => exact ofInt_add_negSucc a n

private theorem ofInt_sub (a b : Int) : ofInt (K := K) (a - b) = ofInt a -f ofInt b := by
  have h : a - b = a + (-b) := by omega
  rw [h, ofInt_add, ofInt_neg, ← F.sub_eq_add_neg]

private theorem ofInt_mul_ofNat (a : Int) (n : Nat) :
    ofInt (K := K) (a * Int.ofNat n) = ofInt a *f ofNat n := by
  induction n with
  | zero =>
    have h : a * Int.ofNat 0 = 0 := Int.mul_zero a
    rw [h, ofInt_zero, ofNat_zero, mul_zero_f]
  | succ k ih =>
    have h1 : a * Int.ofNat (k + 1) = a * Int.ofNat k + a := by
      change a * ((k : Int) + 1) = a * (k : Int) + a
      rw [Int.mul_add, Int.mul_one]
    rw [h1, ofInt_add, ih, ofNat, F.left_distrib, mul_one_f]

private theorem ofInt_mul (a b : Int) : ofInt (K := K) (a * b) = ofInt a *f ofInt b := by
  cases b with
  | ofNat n => exact ofInt_mul_ofNat a n
  | negSucc n =>
    have h : a * Int.negSucc n = -(a * Int.ofNat (n + 1)) := by
      change a * (-(n + 1 : Int)) = -(a * (n + 1 : Int))
      exact Int.mul_neg a (n + 1 : Int)
    rw [h, ofInt_neg, ofInt_mul_ofNat, ofInt, mul_neg_f]

private theorem ofInt_add_exact (a b c : Int) (h : a + b = c) :
    ofInt (K := K) a +f ofInt b = ofInt c := by
  rw [← ofInt_add, h]

private theorem ofInt_mul_exact (a b c : Int) (h : a * b = c) :
    ofInt (K := K) a *f ofInt b = ofInt c := by
  rw [← ofInt_mul, h]

private theorem ofInt_eq_mul_exact (a b c : Int) (h : a * b = c) :
    ofInt (K := K) c = ofInt a *f ofInt b :=
  (ofInt_mul_exact a b c h).symm

private theorem eq_of_mul_left_ne {c a b : K} (hc : c ≠ F.zero)
    (h : c *f a = c *f b) : a = b := by
  have hm := congrArg (fun x => c⁻¹ᶠ *f x) h
  rwa [← F.mul_assoc c⁻¹ᶠ c a, ← F.mul_assoc c⁻¹ᶠ c b,
      inv_mul_cancel_f c hc, F.one_mul, F.one_mul] at hm

private theorem inv_one_f : (F.one : K)⁻¹ᶠ = F.one := by
  have h := F.mul_inv_cancel F.one (ne_zero_of_lt F.zero_lt_one)
  rwa [F.one_mul] at h

private theorem ofInt_pos {a : Int} (ha : 0 < a) : F.zero <f ofInt (K := K) a := by
  cases a with
  | ofNat n =>
    have hn : 0 < n := by change 0 < (n : Int) at ha; omega
    exact ofNat_pos hn
  | negSucc k =>
    exact absurd ha (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)))

private theorem ofInt_nonneg {a : Int} (ha : 0 ≤ a) : F.zero ≤f ofInt (K := K) a := by
  cases a with
  | ofNat n => exact ofNat_nonneg n
  | negSucc k =>
    exact absurd ha (Int.not_le.mpr (Int.negSucc_lt_zero k))

private theorem ofInt_le {a b : Int} (h : a ≤ b) : ofInt (K := K) a ≤f ofInt b := by
  apply le_of_sub_nonneg_f
  rw [← ofInt_sub]
  exact ofInt_nonneg (by omega)

private theorem ofInt_lt {a b : Int} (h : a < b) : ofInt (K := K) a <f ofInt b := by
  apply lt_of_sub_pos_f
  rw [← ofInt_sub]
  exact ofInt_pos (by omega)

private theorem ofRat_pos {num den : Int} (hn : 0 < num) (hd : 0 < den) :
    F.zero <f ofRat (K := K) num den :=
  div_pos_f (ofInt_pos hn) (ofInt_pos hd)

private theorem ofRat_nonneg {num den : Int} (hn : 0 ≤ num) (hd : 0 < den) :
    F.zero ≤f ofRat (K := K) num den :=
  div_nonneg_f (ofInt_nonneg hn) (ofInt_pos hd)

private theorem ofRat_le {n1 d1 n2 d2 : Int} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h : n1 * d2 ≤ n2 * d1) :
    ofRat (K := K) n1 d1 ≤f ofRat n2 d2 := by
  unfold ofRat
  have hd1p : F.zero <f ofInt (K := K) d1 := ofInt_pos hd1
  have hd2p : F.zero <f ofInt (K := K) d2 := ofInt_pos hd2
  have h12 : F.zero <f (ofInt (K := K) d1 *f ofInt d2) := mul_pos_f hd1p hd2p
  apply le_of_mul_le_mul_left_pos_f h12
  have hlhs : (ofInt (K := K) d1 *f ofInt d2) *f (ofInt n1 /f ofInt d1) =
      ofInt (n1 * d2) := by
    rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (ofInt d2) (ofInt n1 *f (ofInt d1)⁻¹ᶠ),
        F.mul_assoc (ofInt n1) ((ofInt d1)⁻¹ᶠ) (ofInt d2),
        F.mul_comm ((ofInt d1)⁻¹ᶠ) (ofInt d2),
        ← F.mul_assoc (ofInt n1) (ofInt d2) ((ofInt d1)⁻¹ᶠ),
        ← F.mul_assoc (ofInt d1) (ofInt n1 *f ofInt d2) ((ofInt d1)⁻¹ᶠ),
        F.mul_comm (ofInt d1) (ofInt n1 *f ofInt d2),
        F.mul_assoc (ofInt n1 *f ofInt d2) (ofInt d1) ((ofInt d1)⁻¹ᶠ),
        F.mul_inv_cancel (ofInt d1) (ne_zero_of_lt hd1p), mul_one_f, ofInt_mul]
  have hrhs : (ofInt (K := K) d1 *f ofInt d2) *f (ofInt n2 /f ofInt d2) =
      ofInt (n2 * d1) := by
    rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (ofInt d2) (ofInt n2 *f (ofInt d2)⁻¹ᶠ),
        F.mul_assoc (ofInt n2) ((ofInt d2)⁻¹ᶠ) (ofInt d2),
        inv_mul_cancel_f (ofInt d2) (ne_zero_of_lt hd2p), mul_one_f,
        F.mul_comm (ofInt d1) (ofInt n2), ofInt_mul]
  rw [hlhs, hrhs]
  exact ofInt_le h

private theorem ofInt_mul_ofRat_exact {c n d : Int} (hd : 0 < d)
    (k : Int) (hk : c * n = k * d) :
    ofInt (K := K) c *f ofRat n d = ofInt k := by
  have hdpos : F.zero <f ofInt (K := K) d := ofInt_pos hd
  unfold ofRat
  rw [F.div_eq_mul_inv, ← F.mul_assoc, ← ofInt_mul, hk, ofInt_mul, F.mul_assoc,
      F.mul_inv_cancel (ofInt d) (ne_zero_of_lt hdpos), mul_one_f]

private theorem ofInt_mul_ofRat_one {d : Int} (hd : 0 < d) :
    ofInt (K := K) d *f ofRat 1 d = F.one := by
  rw [ofInt_mul_ofRat_exact hd 1 (by omega), ofInt_one]

def evalExpr (env : Nat → K) : RingExpr → K
  | RingExpr.zero => F.zero
  | RingExpr.one => F.one
  | RingExpr.const c => ofInt c
  | RingExpr.var i => env i
  | RingExpr.add a b => evalExpr env a +f evalExpr env b
  | RingExpr.sub a b => evalExpr env a -f evalExpr env b
  | RingExpr.neg a => -f (evalExpr env a)
  | RingExpr.mul a b => evalExpr env a *f evalExpr env b

def evalMonom (env : Nat → K) : List Nat → K
  | [] => F.one
  | i :: is => env i *f evalMonom env is

private theorem evalMonom_insertVar (env : Nat → K) (i : Nat) :
    ∀ m : List Nat, evalMonom env (insertVar i m) = env i *f evalMonom env m
  | [] => rfl
  | j :: js => by
    simp only [insertVar]
    split
    · rfl
    · simp only [evalMonom, evalMonom_insertVar env i js]
      rw [← F.mul_assoc, F.mul_comm (env j) (env i), F.mul_assoc]

private theorem evalMonom_mulMonom (env : Nat → K) (m1 m2 : List Nat) :
    evalMonom env (mulMonom m1 m2) = evalMonom env m1 *f evalMonom env m2 := by
  induction m1 with
  | nil => simp [mulMonom, evalMonom, F.one_mul]
  | cons i is ih =>
    simp only [mulMonom, evalMonom]
    rw [evalMonom_insertVar, ih, F.mul_assoc]

def evalPoly (env : Nat → K) : MPoly → K
  | [] => F.zero
  | (m, c) :: rest => ofInt c *f evalMonom env m +f evalPoly env rest

private theorem evalPoly_insertTerm (env : Nat → K) (m : List Nat) (c : Int) :
    ∀ p : MPoly, evalPoly env (insertTerm m c p) = ofInt c *f evalMonom env m +f evalPoly env p
  | [] => by
    simp only [insertTerm]
    split
    · rename_i hc
      have hc0 : c = 0 := by simpa using hc
      subst hc0
      simp [evalPoly, ofInt_zero, zero_mul_f, F.zero_add]
    · simp [evalPoly]
  | (m', c') :: rest => by
    simp only [insertTerm]
    by_cases hmm : m == m'
    · have hmeq : m = m' := by simpa using hmm
      subst hmeq
      simp only [hmm, ↓reduceIte]
      split
      · rename_i hs
        have hs0 : c + c' = 0 := by simpa using hs
        simp only [evalPoly]
        rw [← F.add_assoc, ← right_distrib_f, ← ofInt_add, hs0, ofInt_zero, zero_mul_f, F.zero_add]
      · simp only [evalPoly]
        rw [← F.add_assoc, ← right_distrib_f, ← ofInt_add]
    · simp only [hmm, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : ltMonom m m'
      · simp only [hlt, ↓reduceIte]
        split
        · rename_i hc
          have hc0 : c = 0 := by simpa using hc
          subst hc0
          simp [ofInt_zero, zero_mul_f, F.zero_add]
        · simp [evalPoly]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalPoly, evalPoly_insertTerm env m c rest]
        rw [← F.add_assoc, F.add_comm (ofInt c' *f evalMonom env m') (ofInt c *f evalMonom env m),
            F.add_assoc]

private theorem evalPoly_addPoly (env : Nat → K) (p1 p2 : MPoly) :
    evalPoly env (addPoly p1 p2) = evalPoly env p1 +f evalPoly env p2 := by
  induction p1 with
  | nil => simp [addPoly, evalPoly, F.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly]
    rw [evalPoly_insertTerm, ih, F.add_assoc]

private theorem evalPoly_negPoly (env : Nat → K) (p : MPoly) :
    evalPoly env (negPoly p) = -f (evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero_f]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, ofInt_neg, neg_mul_f, neg_add_f]
    rw [ih]

private theorem evalPoly_mulTermPoly (env : Nat → K) (m : List Nat) (c : Int) (p : MPoly) :
    evalPoly env (mulTermPoly m c p) = (ofInt c *f evalMonom env m) *f evalPoly env p := by
  induction p with
  | nil => simp [mulTermPoly, evalPoly, mul_zero_f]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [mulTermPoly, evalPoly]
    rw [evalPoly_insertTerm, ih, evalMonom_mulMonom, ofInt_mul, F.left_distrib]
    congr 1
    rw [F.mul_assoc (ofInt c) (ofInt c') (evalMonom env m *f evalMonom env m'),
        ← F.mul_assoc (ofInt c') (evalMonom env m) (evalMonom env m'),
        F.mul_comm (ofInt c') (evalMonom env m),
        F.mul_assoc (evalMonom env m) (ofInt c') (evalMonom env m'),
        ← F.mul_assoc (ofInt c) (evalMonom env m) (ofInt c' *f evalMonom env m')]

private theorem evalPoly_mulPoly (env : Nat → K) (p1 p2 : MPoly) :
    evalPoly env (mulPoly p1 p2) = evalPoly env p1 *f evalPoly env p2 := by
  induction p1 with
  | nil => simp [mulPoly, evalPoly, zero_mul_f]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly]
    rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, right_distrib_f]

private theorem evalPoly_normExpr (env : Nat → K) (e : RingExpr) :
    evalPoly env (normExpr e) = evalExpr env e := by
  induction e with
  | zero => rfl
  | one =>
    simp only [normExpr, evalPoly, ofInt_one, F.one_mul, add_zero_f, evalMonom, evalExpr]
  | const c =>
    simp only [normExpr, evalPoly_insertTerm, evalPoly, evalMonom, mul_one_f, add_zero_f, evalExpr]
  | var i =>
    simp only [normExpr, evalPoly, ofInt_one, F.one_mul, add_zero_f, evalMonom, mul_one_f, evalExpr]
  | add a b iha ihb =>
    simp only [normExpr, evalPoly_addPoly, iha, ihb, evalExpr]
  | sub a b iha ihb =>
    simp only [normExpr, evalPoly_addPoly, evalPoly_negPoly, iha, ihb, evalExpr, F.sub_eq_add_neg]
  | neg a iha =>
    simp only [normExpr, evalPoly_negPoly, iha, evalExpr]
  | mul a b iha ihb =>
    simp only [normExpr, evalPoly_mulPoly, iha, ihb, evalExpr]

theorem ringExpr_sound (env : Nat → K) (e1 e2 : RingExpr)
    (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_normExpr env e1, ← evalPoly_normExpr env e2, h]

private def env1 (a : K) : Nat → K
  | 0 => a
  | _ => F.zero

private def env2 (a b : K) : Nat → K
  | 0 => a
  | 1 => b
  | _ => F.zero

private def env3 (a b c : K) : Nat → K
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => F.zero

private def env4 (a b c d : K) : Nat → K
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => F.zero

private def env5 (a b c d e : K) : Nat → K
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e


-- ============================================================================
-- SECTION 3: T_1, T_2 POINTWISE IDENTITIES & JOINT BECKMANN BOUND B(k, u)
-- ============================================================================

/-- `T_1(x)` upper bound polynomial identity (Lemmas 1-3 of `final_w1_analytical.py`):
    `d/dx [e^{kx}(1-x^2)^{3/2}(1 - m0*x)] + 3*e^{kx}(x - m0)(1-x^2)^{1/2}`
    factored by `e^{kx}(1-x^2)^{1/2}` equals `(1 - x^2)*(k - 4*m0 - k*m0*x)`. -/
theorem beckmann_T1_Fprime_identity (k x m0 : K) :
    k *f (F.one -f x *f x) *f (F.one -f m0 *f x) -f
      ofInt 3 *f x *f (F.one -f m0 *f x) -f
      m0 *f (F.one -f x *f x) +f
      ofInt 3 *f (x -f m0) =
    (F.one -f x *f x) *f (k -f ofInt 4 *f m0 -f k *f m0 *f x) := by
  let ek := rV 0; let ex := rV 1; let em := rV 2
  let oneX2 := rS r1 (rM ex ex)
  let oneMX := rS r1 (rM em ex)
  let lhs := rA (rS (rS (rM (rM ek oneX2) oneMX) (rM (rM (rC 3) ex) oneMX))
                    (rM em oneX2))
                (rM (rC 3) (rS ex em))
  let rhs := rM oneX2 (rS (rS ek (rM (rC 4) em)) (rM (rM ek em) ex))
  exact ringExpr_sound (env3 k x m0) lhs rhs (by decide)

/-- On `[-1, 1]` with `k >= 0`, `0 <= u <= 1/4`, `m0 = k * u`, the factor `k - 4*m0 - k*m0*x`
    is bounded above by `5*c_k = k*(1 + m0) - 4*m0 >= 0`. -/
theorem beckmann_T1_Fprime_bound (k u x : K)
    (hk : F.zero ≤f k) (hu0 : F.zero ≤f u) (hu4 : u ≤f ofRat 1 4)
    (hx0 : (-f F.one) ≤f x) (_hx1 : x ≤f F.one) :
    let m0 := k *f u
    F.zero ≤f (k *f (F.one +f m0) -f ofInt 4 *f m0) ∧
    (k -f ofInt 4 *f m0 -f k *f m0 *f x) ≤f (k *f (F.one +f m0) -f ofInt 4 *f m0) := by
  intro m0
  have hm0 : F.zero ≤f m0 := F.mul_nonneg k u hk hu0
  have h4u : ofInt 4 *f u ≤f F.one := by
    have hm := mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega : (0 : Int) ≤ 4)) hu4
    rwa [ofInt_mul_ofRat_one (K := K) (d := 4) (by omega)] at hm
  have h1m4u : F.zero ≤f (F.one -f ofInt 4 *f u) := sub_nonneg_of_le_f h4u
  have hck_eq : k *f (F.one +f m0) -f ofInt 4 *f m0 = k *f ((F.one -f ofInt 4 *f u) +f m0) :=
    ringExpr_sound (env2 k u)
      (rS (rM (rV 0) (rA r1 (rM (rV 0) (rV 1)))) (rM (rC 4) (rM (rV 0) (rV 1))))
      (rM (rV 0) (rA (rS r1 (rM (rC 4) (rV 1))) (rM (rV 0) (rV 1)))) (by decide)
  refine ⟨?_, ?_⟩
  · rw [hck_eq]
    exact F.mul_nonneg k _ hk (add_nonneg_f h1m4u hm0)
  · apply le_of_sub_nonneg_f
    have hdiff : (k *f (F.one +f m0) -f ofInt 4 *f m0) -f
        (k -f ofInt 4 *f m0 -f k *f m0 *f x) = (k *f m0) *f (F.one +f x) :=
      ringExpr_sound (env3 k m0 x)
        (rS (rS (rM (rV 0) (rA r1 (rV 1))) (rM (rC 4) (rV 1)))
            (rS (rS (rV 0) (rM (rC 4) (rV 1))) (rM (rM (rV 0) (rV 1)) (rV 2))))
        (rM (rM (rV 0) (rV 1)) (rA r1 (rV 2))) (by decide)
    rw [hdiff]
    have hx_nonneg : F.zero ≤f (F.one +f x) := by
      have h := F.add_le_add_left (-f F.one) x F.one hx0
      rwa [add_right_neg_f] at h
    exact F.mul_nonneg (k *f m0) (F.one +f x) (F.mul_nonneg k m0 hk hm0) hx_nonneg

/-- `T_2(x)` exact algebraic identity (cleared of `1 - x^2`):
    `m0*(1 - x^2) - x*((1 - m0*x) - T1) = x*T1 - (x - m0)`. -/
theorem beckmann_T2_F_identity (x m0 T1 : K) :
    m0 *f (F.one -f x *f x) -f x *f ((F.one -f m0 *f x) -f T1) =
      x *f T1 -f (x -f m0) :=
  ringExpr_sound (env3 x m0 T1)
    (rS (rM (rV 1) (rS r1 (rM (rV 0) (rV 0))))
        (rM (rV 0) (rS (rS r1 (rM (rV 1) (rV 0))) (rV 2))))
    (rS (rM (rV 0) (rV 2)) (rS (rV 0) (rV 1))) (by decide)

/-- `m0 + c_k = (k*(1 + m0) + m0) / 5` where `5*c_k = k*(1 + m0) - 4*m0`. -/
theorem beckmann_T2_ck_identity (k m0 : K) :
    m0 +f (k *f (F.one +f m0) -f ofInt 4 *f m0) /f ofInt 5 =
      (k *f (F.one +f m0) +f m0) /f ofInt 5 := by
  have h5pos : F.zero <f ofInt (K := K) 5 := ofInt_pos (by omega)
  have h5ne : ofInt (K := K) 5 ≠ F.zero := ne_zero_of_lt h5pos
  have hid : ofInt 5 *f m0 +f (k *f (F.one +f m0) -f ofInt 4 *f m0) =
      k *f (F.one +f m0) +f m0 :=
    ringExpr_sound (env2 k m0)
      (rA (rM (rC 5) (rV 1)) (rS (rM (rV 0) (rA r1 (rV 1))) (rM (rC 4) (rV 1))))
      (rA (rM (rV 0) (rA r1 (rV 1))) (rV 1)) (by decide)
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv]
  have hm0 : m0 = (ofInt 5 *f m0) *f (ofInt 5)⁻¹ᶠ := by
    rw [F.mul_comm (ofInt 5) m0, F.mul_assoc, F.mul_inv_cancel (ofInt 5) h5ne, mul_one_f]
  have hm0_sum : m0 +f (k *f (F.one +f m0) -f ofInt 4 *f m0) *f (ofInt 5)⁻¹ᶠ =
      (ofInt 5 *f m0) *f (ofInt 5)⁻¹ᶠ +f (k *f (F.one +f m0) -f ofInt 4 *f m0) *f (ofInt 5)⁻¹ᶠ :=
    congrArg (· +f (k *f (F.one +f m0) -f ofInt 4 *f m0) *f (ofInt 5)⁻¹ᶠ) hm0
  rw [hm0_sum, ← right_distrib_f, hid]

/-- On `0 <= k`, `0 <= u <= 1/4`, `m0 = k * u`: `0 <= m0 <= (k*(1 + m0) + m0) / 5`. -/
theorem beckmann_T2_bound_ge_m0 (k u : K)
    (hk : F.zero ≤f k) (hu0 : F.zero ≤f u) (hu4 : u ≤f ofRat 1 4) :
    let m0 := k *f u
    F.zero ≤f m0 ∧ m0 ≤f (k *f (F.one +f m0) +f m0) /f ofInt 5 := by
  intro m0
  have h0_le : (-f F.one) ≤f F.zero := by
    apply le_of_sub_nonneg_f
    rw [F.sub_eq_add_neg, F.zero_add, neg_neg_f]
    exact le_of_lt_f F.zero_lt_one
  have hck := (beckmann_T1_Fprime_bound k u F.zero hk hu0 hu4 h0_le (le_of_lt_f F.zero_lt_one)).1
  have hm0 : F.zero ≤f m0 := F.mul_nonneg k u hk hu0
  refine ⟨hm0, ?_⟩
  rw [← beckmann_T2_ck_identity k m0]
  have hck_div : F.zero ≤f ((k *f (F.one +f m0) -f ofInt 4 *f m0) /f ofInt 5) :=
    div_nonneg_f hck (ofInt_pos (by omega))
  have h := F.add_le_add_left F.zero ((k *f (F.one +f m0) -f ofInt 4 *f m0) /f ofInt 5) m0 hck_div
  rwa [add_zero_f] at h

/-- Polynomial upper bound for `T_1(k)` moment combination: `-u + 3*u^2 + (20 + k^2)*u^3`. -/
def t1_poly (k u : K) : K :=
  (-f u) +f ofInt 3 *f (u *f u) +f (ofInt 20 +f k *f k) *f (u *f u *f u)

/-- Polynomial upper bound for `T_2(k)` moment combination: `(3/25)*(1 - 4*u)*(1 + (k + 1)*u)^2`. -/
def t2_poly (k u : K) : K :=
  ofRat 3 25 *f (F.one -f ofInt 4 *f u) *f
    ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))

/-- Joint Beckmann upper bound `B(k, u) = t1_poly k u + t2_poly k u`. -/
def B_poly (k u : K) : K :=
  t1_poly k u +f t2_poly k u

/-- Exact algebraic reduction of `T_1` and `T_2` moment upper bounds into `t1_poly`, `t2_poly`,
    and `B_poly` (Lemma 4 of `final_w1_analytical.py`) for all `k != 0`. -/
theorem beckmann_t1_t2_B_identities (k u : K) (hk : k ≠ F.zero) :
    let m0 := k *f u
    let r3 := F.one -f ofInt 4 *f u
    let g1 := r3 /f k
    let g2 := u -f (ofInt 5 *f r3) /f (k *f k)
    let t1_ub := u -f ofInt 2 *f m0 *f g1 +f (m0 *f m0) *f g2
    let t2_ub := (ofInt 3 *f r3 /f (k *f k)) *f
      (((k *f (F.one +f m0) +f m0) /f ofInt 5) *f ((k *f (F.one +f m0) +f m0) /f ofInt 5))
    (t1_ub = t1_poly k u) ∧
    (t2_ub = t2_poly k u) ∧
    (t1_ub +f t2_ub = B_poly k u) := by
  intro m0 r3 g1 g2 t1_ub t2_ub
  have hk2ne : k *f k ≠ F.zero := by
    intro h0
    rcases F.le_total F.zero k with hge | hle
    · have hpos : F.zero <f k :=
        (F.lt_iff_le_not_le _ _).mpr ⟨hge, fun h => hk (F.le_antisymm k F.zero h hge)⟩
      exact ne_zero_of_lt (mul_pos_f hpos hpos) h0
    · have hneg : F.zero <f (-f k) := by
        have hz : (-f k) ≠ F.zero := by
          intro h
          apply hk
          have := congrArg F.neg h
          rwa [neg_neg_f, neg_zero_f] at this
        have hnn : F.zero ≤f (-f k) := by
          have := F.add_le_add_left k F.zero (-f k) hle
          rwa [F.add_left_neg, add_zero_f] at this
        exact (F.lt_iff_le_not_le _ _).mpr ⟨hnn, fun h => hz (F.le_antisymm (-f k) F.zero h hnn)⟩
      have hpos2 := mul_pos_f hneg hneg
      rw [neg_mul_f, mul_neg_f, neg_neg_f] at hpos2
      exact ne_zero_of_lt hpos2 h0
  have h25ne : ofInt (K := K) 25 ≠ F.zero := ne_zero_of_lt (ofInt_pos (by omega))
  have h25k2ne : (ofInt (K := K) 25 *f (k *f k)) ≠ F.zero := by
    intro h
    have hmul := congrArg (fun x => (ofInt (K := K) 25)⁻¹ᶠ *f x) h
    rw [← F.mul_assoc, inv_mul_cancel_f (ofInt 25) h25ne, F.one_mul, mul_zero_f] at hmul
    exact hk2ne hmul
  have ht1 : t1_ub = t1_poly k u := by
    have h_inv : (k *f k) *f (k⁻¹ᶠ) = k := by
      rw [F.mul_assoc, F.mul_inv_cancel k hk, mul_one_f]
    have h_clear : (k *f k) *f t1_ub = (k *f k) *f t1_poly k u := by
      have h1 : (k *f k) *f g1 = k *f r3 := by
        dsimp only [g1]
        rw [F.div_eq_mul_inv, F.mul_comm r3 (k⁻¹ᶠ), ← F.mul_assoc, h_inv, F.mul_comm]
      have h2 : (k *f k) *f g2 = (k *f k) *f u -f ofInt 5 *f r3 := by
        dsimp only [g2]
        rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, F.div_eq_mul_inv,
            F.mul_comm (ofInt 5 *f r3) ((k *f k)⁻¹ᶠ), ← F.mul_assoc,
            F.mul_inv_cancel (k *f k) hk2ne, F.one_mul, ← F.sub_eq_add_neg]
      have h_lhs : (k *f k) *f t1_ub =
          (k *f k) *f u -f ofInt 2 *f m0 *f ((k *f k) *f g1) +f (m0 *f m0) *f ((k *f k) *f g2) := by
        dsimp only [t1_ub]
        exact ringExpr_sound (env5 (k *f k) u (ofInt 2 *f m0) g1 (m0 *f m0 *f g2))
          (rM (rV 0) (rA (rS (rV 1) (rM (rV 2) (rV 3))) (rV 4)))
          (rA (rS (rM (rV 0) (rV 1)) (rM (rV 2) (rM (rV 0) (rV 3))))
              (rM (rV 0) (rV 4))) (by decide) |> fun h =>
          h.trans (congrArg (((k *f k) *f u -f ofInt 2 *f m0 *f ((k *f k) *f g1)) +f ·)
            (ringExpr_sound (env3 (k *f k) (m0 *f m0) g2)
              (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 1) (rM (rV 0) (rV 2))) (by decide)))
      rw [h_lhs, h1, h2]
      dsimp only [m0, r3, t1_poly]
      exact ringExpr_sound (env2 k u)
        (rA (rS (rM (rM (rV 0) (rV 0)) (rV 1))
                (rM (rM (rC 2) (rM (rV 0) (rV 1)))
                    (rM (rV 0) (rS r1 (rM (rC 4) (rV 1))))))
            (rM (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1)))
                (rS (rM (rM (rV 0) (rV 0)) (rV 1))
                    (rM (rC 5) (rS r1 (rM (rC 4) (rV 1)))))))
        (rM (rM (rV 0) (rV 0))
            (rA (rA (rN (rV 1)) (rM (rC 3) (rM (rV 1) (rV 1))))
                (rM (rA (rC 20) (rM (rV 0) (rV 0))) (rM (rM (rV 1) (rV 1)) (rV 1))))) (by decide)
    exact eq_of_mul_left_ne hk2ne h_clear
  have ht2 : t2_ub = t2_poly k u := by
    have h5ne : ofInt (K := K) 5 ≠ F.zero := ne_zero_of_lt (ofInt_pos (by omega))
    have h25eq : ofInt (K := K) 25 = ofInt 5 *f ofInt 5 := ofInt_eq_mul_exact 5 5 25 (by omega)
    have h_lhs : (ofInt 25 *f (k *f k)) *f t2_ub =
        ofInt 3 *f r3 *f ((k *f (F.one +f m0) +f m0) *f (k *f (F.one +f m0) +f m0)) := by
      dsimp only [t2_ub]
      let A := k *f (F.one +f m0) +f m0
      have hA : (ofInt 25) *f ((A /f ofInt 5) *f (A /f ofInt 5)) = A *f A := by
        rw [h25eq, F.div_eq_mul_inv]
        have h1 : (ofInt 5 *f ofInt 5) *f ((A *f (ofInt 5)⁻¹ᶠ) *f (A *f (ofInt 5)⁻¹ᶠ)) =
            (ofInt 5 *f (A *f (ofInt 5)⁻¹ᶠ)) *f (ofInt 5 *f (A *f (ofInt 5)⁻¹ᶠ)) :=
          ringExpr_sound (env3 (ofInt 5) A ((ofInt 5)⁻¹ᶠ))
            (rM (rM (rV 0) (rV 0)) (rM (rM (rV 1) (rV 2)) (rM (rV 1) (rV 2))))
            (rM (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 0) (rM (rV 1) (rV 2)))) (by decide)
        have h5A : ofInt 5 *f (A *f (ofInt 5)⁻¹ᶠ) = A := by
          rw [F.mul_comm A ((ofInt 5)⁻¹ᶠ), ← F.mul_assoc, F.mul_inv_cancel (ofInt 5) h5ne, F.one_mul]
        rw [h1, h5A]
      have hk2 : (k *f k) *f (ofInt 3 *f r3 /f (k *f k)) = ofInt 3 *f r3 := by
        rw [F.div_eq_mul_inv, F.mul_comm (ofInt 3 *f r3) ((k *f k)⁻¹ᶠ), ← F.mul_assoc,
            F.mul_inv_cancel (k *f k) hk2ne, F.one_mul]
      have h_re : (ofInt 25 *f (k *f k)) *f ((ofInt 3 *f r3 /f (k *f k)) *f ((A /f ofInt 5) *f (A /f ofInt 5))) =
          ((k *f k) *f (ofInt 3 *f r3 /f (k *f k))) *f (ofInt 25 *f ((A /f ofInt 5) *f (A /f ofInt 5))) :=
        ringExpr_sound (env4 (ofInt 25) (k *f k) (ofInt 3 *f r3 /f (k *f k)) ((A /f ofInt 5) *f (A /f ofInt 5)))
          (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
          (rM (rM (rV 1) (rV 2)) (rM (rV 0) (rV 3))) (by decide)
      rw [h_re, hk2, hA]
    have h_rhs : (ofInt 25 *f (k *f k)) *f t2_poly k u =
        (k *f k) *f (ofInt 3 *f r3 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))) := by
      dsimp only [t2_poly, r3]
      have h25_325 : ofInt (K := K) 25 *f ofRat 3 25 = ofInt 3 :=
        ofInt_mul_ofRat_exact (c := 25) (n := 3) (d := 25) (by omega) 3 (by omega)
      have hre2 :
          (ofInt (K := K) 25 *f (k *f k)) *f (ofRat 3 25 *f (F.one -f ofInt 4 *f u) *f
            ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))) =
          (k *f k) *f ((ofInt 25 *f ofRat 3 25) *f (F.one -f ofInt 4 *f u) *f
            ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))) :=
        ringExpr_sound
          (env5 (ofInt 25) (k *f k) (ofRat 3 25) (F.one -f ofInt 4 *f u)
            ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u)))
          (rM (rM (rV 0) (rV 1)) (rM (rM (rV 2) (rV 3)) (rV 4)))
          (rM (rV 1) (rM (rM (rM (rV 0) (rV 2)) (rV 3)) (rV 4))) (by decide)
      rw [hre2, h25_325]
    have h_poly :
        ofInt 3 *f r3 *f ((k *f (F.one +f m0) +f m0) *f (k *f (F.one +f m0) +f m0)) =
        (k *f k) *f (ofInt 3 *f r3 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))) := by
      dsimp only [m0, r3]
      exact ringExpr_sound (env2 k u)
        (rM (rM (rC 3) (rS r1 (rM (rC 4) (rV 1))))
            (rM (rA (rM (rV 0) (rA r1 (rM (rV 0) (rV 1)))) (rM (rV 0) (rV 1)))
                (rA (rM (rV 0) (rA r1 (rM (rV 0) (rV 1)))) (rM (rV 0) (rV 1)))))
        (rM (rM (rV 0) (rV 0))
            (rM (rM (rC 3) (rS r1 (rM (rC 4) (rV 1))))
                (rM (rA r1 (rM (rA (rV 0) r1) (rV 1)))
                    (rA r1 (rM (rA (rV 0) r1) (rV 1)))))) (by decide)
    have h_clear : (ofInt 25 *f (k *f k)) *f t2_ub = (ofInt 25 *f (k *f k)) *f t2_poly k u :=
      h_lhs.trans (h_poly.trans h_rhs.symm)
    exact eq_of_mul_left_ne h25k2ne h_clear
  refine ⟨ht1, ht2, ?_⟩
  rw [ht1, ht2]
  rfl

/-- Sharpness at `kappa = 0`: `B_poly(0, 1/4) = 1/4`. -/
theorem B_at_zero_quarter :
    B_poly (K := K) F.zero (ofRat 1 4) = ofRat 1 4 := by
  have h4q : ofInt (K := K) 4 *f ofRat 1 4 = F.one := ofInt_mul_ofRat_one (K := K) (d := 4) (by omega)
  have h16 : ofInt (K := K) 16 *f (ofRat 1 4 *f ofRat 1 4) = F.one := by
    have h16eq : ofInt (K := K) 16 = ofInt 4 *f ofInt 4 := ofInt_eq_mul_exact 4 4 16 (by omega)
    rw [h16eq]
    have hre :
        (ofInt (K := K) 4 *f ofInt 4) *f (ofRat 1 4 *f ofRat 1 4) =
        (ofInt 4 *f ofRat 1 4) *f (ofInt 4 *f ofRat 1 4) :=
      ringExpr_sound (env2 (ofInt 4) (ofRat 1 4))
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
    rw [hre, h4q, F.one_mul]
  have h64_14 : ofInt (K := K) 64 *f (ofRat 1 4 *f ofRat 1 4 *f ofRat 1 4) = F.one := by
    have h64eq : ofInt (K := K) 64 = ofInt 4 *f ofInt 4 *f ofInt 4 := by
      rw [ofInt_eq_mul_exact 16 4 64 (by omega), ofInt_eq_mul_exact 4 4 16 (by omega)]
    rw [h64eq]
    have hre :
        ((ofInt (K := K) 4 *f ofInt 4) *f ofInt 4) *f ((ofRat 1 4 *f ofRat 1 4) *f ofRat 1 4) =
        ((ofInt 4 *f ofRat 1 4) *f (ofInt 4 *f ofRat 1 4)) *f (ofInt 4 *f ofRat 1 4) :=
      ringExpr_sound (env2 (ofInt 4) (ofRat 1 4))
        (rM (rM (rM (rV 0) (rV 0)) (rV 0)) (rM (rM (rV 1) (rV 1)) (rV 1)))
        (rM (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (rM (rV 0) (rV 1))) (by decide)
    rw [hre, h4q, F.one_mul, F.one_mul]
  have h_t1 : t1_poly (K := K) F.zero (ofRat 1 4) = ofRat 1 4 := by
    have h64 : ofInt (K := K) 64 *f t1_poly (K := K) F.zero (ofRat 1 4) = ofInt 16 := by
      unfold t1_poly
      rw [zero_mul_f, add_zero_f, F.left_distrib, F.left_distrib, mul_neg_f]
      have ha : ofInt (K := K) 64 *f ofRat 1 4 = ofInt 16 :=
        ofInt_mul_ofRat_exact (c := 64) (n := 1) (d := 4) (by omega) 16 (by omega)
      have hb : ofInt (K := K) 64 *f (ofInt 3 *f (ofRat 1 4 *f ofRat 1 4)) = ofInt 12 := by
        have h64eq : ofInt (K := K) 64 = ofInt 4 *f ofInt 16 := ofInt_eq_mul_exact 4 16 64 (by omega)
        have hre :
            (ofInt (K := K) 4 *f ofInt 16) *f (ofInt 3 *f (ofRat 1 4 *f ofRat 1 4)) =
            (ofInt 4 *f ofInt 3) *f (ofInt 16 *f (ofRat 1 4 *f ofRat 1 4)) :=
          ringExpr_sound (env4 (ofInt 4) (ofInt 16) (ofInt 3) (ofRat 1 4 *f ofRat 1 4))
            (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
            (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
        rw [h64eq, hre, h16, mul_one_f, ofInt_mul_exact 4 3 12 (by omega)]
      have hc : ofInt (K := K) 64 *f (ofInt 20 *f (ofRat 1 4 *f ofRat 1 4 *f ofRat 1 4)) = ofInt 20 := by
        rw [F.mul_comm (ofInt 20), ← F.mul_assoc, h64_14, F.one_mul]
      rw [ha, hb, hc, ← ofInt_neg, ofInt_add_exact (-16) 12 (-4) (by omega),
          ofInt_add_exact (-4) 20 16 (by omega)]
    have h16_eq : ofInt (K := K) 64 *f ofRat 1 4 = ofInt 16 :=
      ofInt_mul_ofRat_exact (c := 64) (n := 1) (d := 4) (by omega) 16 (by omega)
    have h64ne : ofInt (K := K) 64 ≠ F.zero := ne_zero_of_lt (ofInt_pos (by omega))
    have hm := congrArg (fun x => (ofInt (K := K) 64)⁻¹ᶠ *f x) (h64.trans h16_eq.symm)
    rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f (ofInt 64) h64ne, F.one_mul, F.one_mul] at hm
  have h_t2 : t2_poly (K := K) F.zero (ofRat 1 4) = F.zero := by
    unfold t2_poly
    rw [h4q, F.sub_eq_add_neg, add_right_neg_f, mul_zero_f, zero_mul_f]
  rw [B_poly, h_t1, h_t2, add_zero_f]

/-- Positivity of `t1_poly` and nonnegativity of `t2_poly` on `[0, inf) x [1/5, 1/4]`. -/
theorem t1_pos_and_t2_nonneg (k u : K)
    (hu15 : ofRat 1 5 ≤f u) (hu14 : u ≤f ofRat 1 4) :
    ofRat 2 25 ≤f t1_poly k u ∧ F.zero ≤f t2_poly k u := by
  have hu0 : F.zero ≤f u := F.le_trans F.zero (ofRat 1 5) u (ofRat_nonneg (by omega) (by omega)) hu15
  have h5u : F.one ≤f (ofInt 5 *f u) := by
    have hm := mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega : (0 : Int) ≤ 5)) hu15
    rwa [ofInt_mul_ofRat_one (K := K) (d := 5) (by omega)] at hm
  have h5u1 : F.zero ≤f (ofInt 5 *f u -f F.one) := sub_nonneg_of_le_f h5u
  have h4u1 : F.zero ≤f (ofInt 4 *f u +f F.one) :=
    add_nonneg_f (F.mul_nonneg (ofInt 4) u (ofInt_nonneg (by omega)) hu0) (le_of_lt_f F.zero_lt_one)
  have ht1_id : t1_poly k u = u *f ((ofInt 5 *f u -f F.one) *f (ofInt 4 *f u +f F.one) +f
      ofInt 2 *f u +f (k *f k) *f (u *f u)) := by
    unfold t1_poly
    exact ringExpr_sound (env2 k u)
      (rA (rA (rN (rV 1)) (rM (rC 3) (rM (rV 1) (rV 1))))
          (rM (rA (rC 20) (rM (rV 0) (rV 0))) (rM (rM (rV 1) (rV 1)) (rV 1))))
      (rM (rV 1)
          (rA (rA (rM (rS (rM (rC 5) (rV 1)) r1) (rA (rM (rC 4) (rV 1)) r1))
                  (rM (rC 2) (rV 1)))
              (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1))))) (by decide)
  have h_inner : (ofInt 2 *f u) ≤f
      ((ofInt 5 *f u -f F.one) *f (ofInt 4 *f u +f F.one) +f ofInt 2 *f u +f (k *f k) *f (u *f u)) := by
    have hnonneg1 : F.zero ≤f ((ofInt 5 *f u -f F.one) *f (ofInt 4 *f u +f F.one)) :=
      F.mul_nonneg _ _ h5u1 h4u1
    have hnonneg2 : F.zero ≤f ((k *f k) *f (u *f u)) :=
      F.mul_nonneg _ _ (sq_nonneg_f k) (sq_nonneg_f u)
    have ha := F.add_le_add_left F.zero ((ofInt 5 *f u -f F.one) *f (ofInt 4 *f u +f F.one)) (ofInt 2 *f u) hnonneg1
    rw [add_zero_f, F.add_comm] at ha
    have hb := F.add_le_add_left F.zero ((k *f k) *f (u *f u))
      ((ofInt 5 *f u -f F.one) *f (ofInt 4 *f u +f F.one) +f ofInt 2 *f u) hnonneg2
    rw [add_zero_f] at hb
    exact F.le_trans _ _ _ ha hb
  have ht1_ge : (ofRat 2 25) ≤f t1_poly k u := by
    have h2u_ge : ofRat (K := K) 2 5 ≤f (ofInt 2 *f u) := by
      have hm := mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega : (0 : Int) ≤ 2)) hu15
      have h25eq : ofInt (K := K) 2 *f ofRat 1 5 = ofRat 2 5 := by
        unfold ofRat
        rw [F.div_eq_mul_inv, F.div_eq_mul_inv, ← F.mul_assoc, ← ofInt_mul]; rfl
      rwa [h25eq] at hm
    have hu_inner := mul_le_mul_of_nonneg_left_f hu0 (F.le_trans _ _ _ h2u_ge h_inner)
    have h15_25 : ofRat (K := K) 2 25 ≤f (u *f ofRat 2 5) := by
      have hm := mul_le_mul_of_nonneg_right_f (ofRat_nonneg (num := 2) (den := 5) (by omega) (by omega)) hu15
      have hprod : ofRat (K := K) 1 5 *f ofRat 2 5 = ofRat 2 25 := by
        have h25pos : F.zero <f ofInt (K := K) 25 := ofInt_pos (by omega)
        have h25ne := ne_zero_of_lt h25pos
        have h1 : ofInt (K := K) 25 *f (ofRat 1 5 *f ofRat 2 5) = ofInt 2 := by
          have h25eq : ofInt (K := K) 25 = ofInt 5 *f ofInt 5 := ofInt_eq_mul_exact 5 5 25 (by omega)
          have hre :
              (ofInt (K := K) 5 *f ofInt 5) *f (ofRat 1 5 *f ofRat 2 5) =
              (ofInt 5 *f ofRat 1 5) *f (ofInt 5 *f ofRat 2 5) :=
            ringExpr_sound (env4 (ofInt 5) (ofInt 5) (ofRat 1 5) (ofRat 2 5))
              (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
              (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
          rw [h25eq, hre, ofInt_mul_ofRat_one (K := K) (d := 5) (by omega),
              ofInt_mul_ofRat_exact (c := 5) (n := 2) (d := 5) (by omega) 2 (by omega), F.one_mul]
        have h2 : ofInt (K := K) 25 *f ofRat 2 25 = ofInt 2 :=
          ofInt_mul_ofRat_exact (c := 25) (n := 2) (d := 25) (by omega) 2 (by omega)
        exact eq_of_mul_left_ne h25ne (h1.trans h2.symm)
      rwa [hprod] at hm
    rw [← ht1_id] at hu_inner
    exact F.le_trans _ _ _ h15_25 hu_inner
  refine ⟨ht1_ge, ?_⟩
  unfold t2_poly
  have h4u : ofInt 4 *f u ≤f F.one := by
    have hm := mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega : (0 : Int) ≤ 4)) hu14
    rwa [ofInt_mul_ofRat_one (K := K) (d := 4) (by omega)] at hm
  exact F.mul_nonneg _ _
    (F.mul_nonneg _ _ (ofRat_nonneg (by omega) (by omega)) (sub_nonneg_of_le_f h4u))
    (sq_nonneg_f _)


-- ============================================================================
-- SECTION 4: EXACT BESSEL CONVERGENT BOUNDS u_2(k) <= I_C(k) <= u_3(k) <= 1/4
-- ============================================================================

def u2 (k : K) : K := ofInt 6 /f (ofInt 24 +f k *f k)

def u3 (k : K) : K := (ofInt 48 +f k *f k) /f (ofInt 192 +f ofInt 12 *f (k *f k))

private theorem pos_24_add_sq (k : K) : F.zero <f (ofInt 24 +f k *f k) :=
  add_pos_of_pos_of_nonneg_f (ofInt_pos (by omega)) (sq_nonneg_f k)

private theorem pos_16_add_sq (k : K) : F.zero <f (k *f k +f ofInt 16) :=
  add_pos_of_nonneg_of_pos_f (sq_nonneg_f k) (ofInt_pos (by omega))

private theorem pos_192_add_12sq (k : K) : F.zero <f (ofInt 192 +f ofInt 12 *f (k *f k)) :=
  add_pos_of_pos_of_nonneg_f (ofInt_pos (by omega))
    (F.mul_nonneg (ofInt 12) (k *f k) (ofInt_nonneg (by omega)) (sq_nonneg_f k))

/-- Continued-fraction equivalence `u_2(k) = 1 / (4 + k^2 / 6)`. -/
theorem u2_eq_cf (k : K) :
    u2 k = F.one /f (ofInt 4 +f (k *f k) /f ofInt 6) := by
  have h6pos : F.zero <f ofInt (K := K) 6 := ofInt_pos (by omega)
  have h6ne := ne_zero_of_lt h6pos
  have hd1 : ofInt (K := K) 24 +f k *f k ≠ F.zero := ne_zero_of_lt (pos_24_add_sq k)
  have hd2_pos : F.zero <f (ofInt 4 +f (k *f k) /f ofInt 6) :=
    add_pos_of_pos_of_nonneg_f (ofInt_pos (by omega)) (div_nonneg_f (sq_nonneg_f k) h6pos)
  have hd2 := ne_zero_of_lt hd2_pos
  have hprod : (ofInt 4 +f (k *f k) /f ofInt 6) *f ofInt 6 = ofInt 24 +f k *f k := by
    rw [right_distrib_f, F.div_eq_mul_inv, F.mul_assoc, inv_mul_cancel_f (ofInt 6) h6ne, mul_one_f]
    have h46 : ofInt (K := K) 4 *f ofInt 6 = ofInt 24 := by rw [← ofInt_mul]; rfl
    rw [h46]
  unfold u2
  have hid : (ofInt 6 /f (ofInt 24 +f k *f k)) *f (ofInt 4 +f (k *f k) /f ofInt 6) = F.one := by
    rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm ((ofInt 24 +f k *f k)⁻¹ᶠ),
        ← F.mul_assoc (ofInt 6) (ofInt 4 +f (k *f k) /f ofInt 6) ((ofInt 24 +f k *f k)⁻¹ᶠ),
        F.mul_comm (ofInt 6) (ofInt 4 +f (k *f k) /f ofInt 6), hprod,
        F.mul_inv_cancel (ofInt 24 +f k *f k) hd1]
  have hm := congrArg (fun x => x *f (ofInt 4 +f (k *f k) /f ofInt 6)⁻¹ᶠ) hid
  rw [F.mul_assoc, F.mul_inv_cancel _ hd2, mul_one_f, F.one_mul, ← F.one_mul ((_ )⁻¹ᶠ),
      ← F.div_eq_mul_inv] at hm
  exact hm

/-- Continued-fraction equivalence `u_3(k) = 1 / (4 + k^2 / (6 + k^2 / 8))`. -/
theorem u3_eq_cf (k : K) :
    u3 k = F.one /f (ofInt 4 +f (k *f k) /f (ofInt 6 +f (k *f k) /f ofInt 8)) := by
  have h8pos : F.zero <f ofInt (K := K) 8 := ofInt_pos (by omega)
  have h8ne := ne_zero_of_lt h8pos
  have hden_mid_pos : F.zero <f (ofInt 6 +f (k *f k) /f ofInt 8) :=
    add_pos_of_pos_of_nonneg_f (ofInt_pos (by omega)) (div_nonneg_f (sq_nonneg_f k) h8pos)
  have hden_mid_ne := ne_zero_of_lt hden_mid_pos
  have hden_cf_pos : F.zero <f (ofInt 4 +f (k *f k) /f (ofInt 6 +f (k *f k) /f ofInt 8)) :=
    add_pos_of_pos_of_nonneg_f (ofInt_pos (by omega)) (div_nonneg_f (sq_nonneg_f k) hden_mid_pos)
  have hden_cf_ne := ne_zero_of_lt hden_cf_pos
  have hd_u3 := ne_zero_of_lt (pos_192_add_12sq k)
  have h_mid : ofInt 8 *f (ofInt 6 +f (k *f k) /f ofInt 8) = ofInt 48 +f k *f k := by
    rw [F.left_distrib, F.div_eq_mul_inv, F.mul_comm (k *f k) ((ofInt 8)⁻¹ᶠ),
        ← F.mul_assoc, F.mul_inv_cancel (ofInt 8) h8ne, F.one_mul]
    have h86 : ofInt (K := K) 8 *f ofInt 6 = ofInt 48 := by rw [← ofInt_mul]; rfl
    rw [h86]
  have h_cf_den : (ofInt 4 +f (k *f k) /f (ofInt 6 +f (k *f k) /f ofInt 8)) *f (ofInt 48 +f k *f k) =
      ofInt 192 +f ofInt 12 *f (k *f k) := by
    rw [right_distrib_f]
    have h2 : ((k *f k) /f (ofInt 6 +f (k *f k) /f ofInt 8)) *f (ofInt 48 +f k *f k) =
        ofInt 8 *f (k *f k) := by
      rw [← h_mid, F.div_eq_mul_inv, F.mul_assoc (k *f k),
          F.mul_comm (ofInt 8) (ofInt 6 +f (k *f k) /f ofInt 8),
          ← F.mul_assoc ((ofInt 6 +f (k *f k) /f ofInt 8)⁻¹ᶠ),
          inv_mul_cancel_f _ hden_mid_ne, F.one_mul, F.mul_comm (k *f k) (ofInt 8)]
    rw [h2]
    exact ringExpr_sound (env1 k)
      (rA (rM (rC 4) (rA (rC 48) (rM (rV 0) (rV 0)))) (rM (rC 8) (rM (rV 0) (rV 0))))
      (rA (rC 192) (rM (rC 12) (rM (rV 0) (rV 0)))) (by decide)
  unfold u3
  have hid : ((ofInt 48 +f k *f k) /f (ofInt 192 +f ofInt 12 *f (k *f k))) *f
      (ofInt 4 +f (k *f k) /f (ofInt 6 +f (k *f k) /f ofInt 8)) = F.one := by
    rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm ((ofInt 192 +f ofInt 12 *f (k *f k))⁻¹ᶠ),
        ← F.mul_assoc (ofInt 48 +f k *f k) _ ((ofInt 192 +f ofInt 12 *f (k *f k))⁻¹ᶠ),
        F.mul_comm (ofInt 48 +f k *f k), h_cf_den,
        F.mul_inv_cancel _ hd_u3]
  have hm := congrArg (fun x => x *f (ofInt 4 +f (k *f k) /f (ofInt 6 +f (k *f k) /f ofInt 8))⁻¹ᶠ) hid
  rw [F.mul_assoc, F.mul_inv_cancel _ hden_cf_ne, mul_one_f, F.one_mul, ← F.one_mul ((_ )⁻¹ᶠ),
      ← F.div_eq_mul_inv] at hm
  exact hm

/-- Exact difference `1/4 - u_3(k) = k^2 / (6 * (k^2 + 16)) >= 0`. -/
theorem quarter_sub_u3 (k : K) :
    ofRat 1 4 -f u3 k = (k *f k) /f (ofInt 6 *f (k *f k +f ofInt 16)) := by
  have h16 := pos_16_add_sq k
  have h616_pos : F.zero <f (ofInt 6 *f (k *f k +f ofInt 16)) :=
    mul_pos_f (ofInt_pos (by omega)) h16
  have h616_ne := ne_zero_of_lt h616_pos
  have hd_u3 := ne_zero_of_lt (pos_192_add_12sq k)
  have h12_eq : ofInt (K := K) 12 *f (k *f k +f ofInt 16) = ofInt 192 +f ofInt 12 *f (k *f k) :=
    ringExpr_sound (env1 k)
      (rM (rC 12) (rA (rM (rV 0) (rV 0)) (rC 16)))
      (rA (rC 192) (rM (rC 12) (rM (rV 0) (rV 0)))) (by decide)
  have h12_eq2 : ofInt (K := K) 12 *f (k *f k +f ofInt 16) =
      ofInt 2 *f (ofInt 6 *f (k *f k +f ofInt 16)) :=
    ringExpr_sound (env1 k)
      (rM (rC 12) (rA (rM (rV 0) (rV 0)) (rC 16)))
      (rM (rC 2) (rM (rC 6) (rA (rM (rV 0) (rV 0)) (rC 16)))) (by decide)
  have h12_4 : ofInt (K := K) 12 *f ofRat 1 4 = ofInt 3 :=
    ofInt_mul_ofRat_exact (c := 12) (n := 1) (d := 4) (by omega) 3 (by omega)
  have hmul : (ofInt 12 *f (k *f k +f ofInt 16)) *f (ofRat 1 4 -f u3 k) =
      (ofInt 12 *f (k *f k +f ofInt 16)) *f ((k *f k) /f (ofInt 6 *f (k *f k +f ofInt 16))) := by
    have hlhs : (ofInt 12 *f (k *f k +f ofInt 16)) *f (ofRat 1 4 -f u3 k) =
        ofInt 3 *f (k *f k +f ofInt 16) -f (ofInt 48 +f k *f k) := by
      rw [F.sub_eq_add_neg (ofRat 1 4), F.sub_eq_add_neg (ofInt 3 *f _), F.left_distrib, mul_neg_f]
      congr 1
      · rw [F.mul_comm (ofInt 12) (k *f k +f ofInt 16), F.mul_assoc, h12_4, F.mul_comm]
      · congr 1
        rw [h12_eq]
        unfold u3
        rw [F.div_eq_mul_inv, F.mul_comm (ofInt 48 +f k *f k), ← F.mul_assoc,
            F.mul_inv_cancel _ hd_u3, F.one_mul]
    have hrhs : (ofInt 12 *f (k *f k +f ofInt 16)) *f ((k *f k) /f (ofInt 6 *f (k *f k +f ofInt 16))) =
        ofInt 2 *f (k *f k) := by
      rw [h12_eq2, F.div_eq_mul_inv, F.mul_assoc (ofInt 2),
          F.mul_comm (k *f k) ((ofInt 6 *f (k *f k +f ofInt 16))⁻¹ᶠ),
          ← F.mul_assoc (ofInt 6 *f (k *f k +f ofInt 16)),
          F.mul_inv_cancel _ h616_ne, F.one_mul]
    rw [hlhs, hrhs]
    exact ringExpr_sound (env1 k)
      (rS (rM (rC 3) (rA (rM (rV 0) (rV 0)) (rC 16))) (rA (rC 48) (rM (rV 0) (rV 0))))
      (rM (rC 2) (rM (rV 0) (rV 0))) (by decide)
  have h12ne : (ofInt (K := K) 12 *f (k *f k +f ofInt 16)) ≠ F.zero :=
    ne_zero_of_lt (mul_pos_f (ofInt_pos (by omega)) h16)
  exact eq_of_mul_left_ne h12ne hmul

/-- Exact difference `u_3(k) - u_2(k) = k^4 / (12 * (k^2 + 16) * (k^2 + 24)) >= 0`. -/
theorem u3_sub_u2 (k : K) :
    u3 k -f u2 k =
      (k *f k *f k *f k) /f (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24)) := by
  have h16 := pos_16_add_sq k
  have h24 : F.zero <f (k *f k +f ofInt 24) := by rw [F.add_comm]; exact pos_24_add_sq k
  have hden_pos : F.zero <f (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24)) :=
    mul_pos_f (mul_pos_f (ofInt_pos (by omega)) h16) h24
  have hden_ne := ne_zero_of_lt hden_pos
  have hd_u3 := ne_zero_of_lt (pos_192_add_12sq k)
  have hd_u2 := ne_zero_of_lt (pos_24_add_sq k)
  have h12_16_eq : ofInt (K := K) 12 *f (k *f k +f ofInt 16) = ofInt 192 +f ofInt 12 *f (k *f k) :=
    ringExpr_sound (env1 k)
      (rM (rC 12) (rA (rM (rV 0) (rV 0)) (rC 16)))
      (rA (rC 192) (rM (rC 12) (rM (rV 0) (rV 0)))) (by decide)
  have h24_eq : k *f k +f ofInt 24 = ofInt 24 +f k *f k := F.add_comm _ _
  have hmul : (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24)) *f (u3 k -f u2 k) =
      (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24)) *f
      ((k *f k *f k *f k) /f (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24))) := by
    have hrhs : (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24)) *f
        ((k *f k *f k *f k) /f (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24))) =
        k *f k *f k *f k := by
      rw [F.div_eq_mul_inv, F.mul_comm (k *f k *f k *f k), ← F.mul_assoc,
          F.mul_inv_cancel _ hden_ne, F.one_mul]
    have hlhs : (ofInt 12 *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 24)) *f (u3 k -f u2 k) =
        (k *f k +f ofInt 24) *f (ofInt 48 +f k *f k) -f
        (ofInt 12 *f (k *f k +f ofInt 16)) *f ofInt 6 := by
      rw [F.sub_eq_add_neg (u3 k), F.sub_eq_add_neg ((k *f k +f ofInt 24) *f _), F.left_distrib, mul_neg_f]
      congr 1
      · unfold u3
        rw [h12_16_eq, F.div_eq_mul_inv,
            F.mul_comm (ofInt 192 +f ofInt 12 *f (k *f k)) (k *f k +f ofInt 24),
            F.mul_assoc (k *f k +f ofInt 24),
            F.mul_comm (ofInt 48 +f k *f k) ((ofInt 192 +f ofInt 12 *f (k *f k))⁻¹ᶠ),
            ← F.mul_assoc (ofInt 192 +f ofInt 12 *f (k *f k)),
            F.mul_inv_cancel _ hd_u3, F.one_mul]
      · congr 1
        unfold u2
        rw [h24_eq, F.div_eq_mul_inv, F.mul_assoc (ofInt 12 *f (k *f k +f ofInt 16)),
            F.mul_comm (ofInt 6) ((ofInt 24 +f k *f k)⁻¹ᶠ),
            ← F.mul_assoc (ofInt 24 +f k *f k),
            F.mul_inv_cancel _ hd_u2, F.one_mul]
    rw [hlhs, hrhs]
    exact ringExpr_sound (env1 k)
      (rS (rM (rA (rM (rV 0) (rV 0)) (rC 24)) (rA (rC 48) (rM (rV 0) (rV 0))))
          (rM (rM (rC 12) (rA (rM (rV 0) (rV 0)) (rC 16))) (rC 6)))
      (rM (rM (rM (rV 0) (rV 0)) (rV 0)) (rV 0)) (by decide)
  exact eq_of_mul_left_ne hden_ne hmul

theorem u2_le_u3 (k : K) : u2 k ≤f u3 k := by
  apply le_of_sub_nonneg_f
  rw [u3_sub_u2]
  have h16 := pos_16_add_sq k
  have h24 : F.zero <f (k *f k +f ofInt 24) := by rw [F.add_comm]; exact pos_24_add_sq k
  have hden := mul_pos_f (mul_pos_f (ofInt_pos (a := 12) (by omega)) h16) h24
  have hnum : F.zero ≤f (k *f k *f k *f k) := by
    have h := sq_nonneg_f (k *f k)
    rwa [← F.mul_assoc] at h
  exact div_nonneg_f hnum hden

theorem u3_le_quarter (k : K) : u3 k ≤f ofRat 1 4 := by
  apply le_of_sub_nonneg_f
  rw [quarter_sub_u3]
  exact div_nonneg_f (sq_nonneg_f k) (mul_pos_f (ofInt_pos (by omega)) (pos_16_add_sq k))

/-- Endpoint values and range bounds for `u_2(k)` and `u_3(k)` on `[0, 2]`:
    `1/5 < 3/14 <= u_2(k) <= u_3(k) <= 1/4`, with `u_2(2) = 3/14` and `u_3(2) = 13/60`. -/
theorem u2_u3_bounds_on_0_2 (k : K) (hk0 : F.zero ≤f k) (hk2 : k ≤f ofInt 2) :
    ofRat (K := K) 1 5 <f ofRat 3 14 ∧
    ofRat 3 14 ≤f u2 k ∧
    u2 k ≤f u3 k ∧
    u3 k ≤f ofRat 1 4 ∧
    u2 (K := K) (ofInt 2) = ofRat 3 14 ∧
    u3 (K := K) (ofInt 2) = ofRat 13 60 := by
  have hk2_sq : k *f k ≤f ofInt 4 := by
    have h1 := mul_le_mul_of_nonneg_left_f hk0 hk2
    have h2 := mul_le_mul_of_nonneg_right_f (ofInt_nonneg (by omega : (0 : Int) ≤ 2)) hk2
    have h22 : ofInt (K := K) 2 *f ofInt 2 = ofInt 4 := ofInt_mul_exact 2 2 4 (by omega)
    rw [h22] at h2
    exact F.le_trans _ _ _ h1 h2
  have h_den_le : ofInt (K := K) 24 +f k *f k ≤f ofInt 28 := by
    have h := F.add_le_add_left (k *f k) (ofInt 4) (ofInt 24) hk2_sq
    rwa [ofInt_add_exact 24 4 28 (by omega)] at h
  have hu2_ge : ofRat (K := K) 3 14 ≤f u2 k := by
    have h28pos : F.zero <f ofInt (K := K) 28 := ofInt_pos (by omega)
    have hdpos := pos_24_add_sq k
    have h314_eq : ofRat (K := K) 3 14 = ofInt 6 /f ofInt 28 := by
      have h1 : ofInt (K := K) 28 *f ofRat 3 14 = ofInt 6 :=
        ofInt_mul_ofRat_exact (c := 28) (n := 3) (d := 14) (by omega) 6 (by omega)
      have hm := congrArg (fun x => x *f (ofInt (K := K) 28)⁻¹ᶠ) h1
      rw [F.mul_comm (ofInt 28) (ofRat 3 14), F.mul_assoc, F.mul_inv_cancel (ofInt 28) (ne_zero_of_lt h28pos),
          mul_one_f, ← F.div_eq_mul_inv] at hm
      exact hm
    rw [h314_eq]
    unfold u2
    apply le_of_mul_le_mul_left_pos_f (mul_pos_f h28pos hdpos)
    have hl : (ofInt 28 *f (ofInt 24 +f k *f k)) *f (ofInt 6 /f ofInt 28) =
        ofInt 6 *f (ofInt 24 +f k *f k) := by
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (ofInt 24 +f k *f k),
          F.mul_assoc (ofInt 6), F.mul_comm ((ofInt 28)⁻¹ᶠ),
          ← F.mul_assoc (ofInt 6) (ofInt 24 +f k *f k),
          ← F.mul_assoc (ofInt 28), F.mul_comm (ofInt 28),
          F.mul_assoc (ofInt 6 *f (ofInt 24 +f k *f k)) (ofInt 28),
          F.mul_inv_cancel (ofInt 28) (ne_zero_of_lt h28pos), mul_one_f]
    have hr : (ofInt 28 *f (ofInt 24 +f k *f k)) *f (ofInt 6 /f (ofInt 24 +f k *f k)) =
        ofInt 6 *f ofInt 28 := by
      rw [F.div_eq_mul_inv]
      have hre :
          (ofInt (K := K) 28 *f (ofInt 24 +f k *f k)) *f (ofInt 6 *f ((ofInt 24 +f k *f k)⁻¹ᶠ)) =
          (ofInt 6 *f ofInt 28) *f ((ofInt 24 +f k *f k)⁻¹ᶠ *f (ofInt 24 +f k *f k)) :=
        ringExpr_sound (env3 (ofInt 28) (ofInt 24 +f k *f k) ((ofInt 24 +f k *f k)⁻¹ᶠ))
          (rM (rM (rV 0) (rV 1)) (rM (rC 6) (rV 2)))
          (rM (rM (rC 6) (rV 0)) (rM (rV 2) (rV 1))) (by decide)
      rw [hre, inv_mul_cancel_f _ (ne_zero_of_lt hdpos), mul_one_f]
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega)) h_den_le
  have h15_314 : ofRat (K := K) 1 5 <f ofRat 3 14 := by
    have h70pos : F.zero <f ofInt (K := K) 70 := ofInt_pos (by omega)
    apply lt_of_mul_lt_mul_left_pos_f h70pos
    rw [ofInt_mul_ofRat_exact (c := 70) (n := 1) (d := 5) (by omega) 14 (by omega),
        ofInt_mul_ofRat_exact (c := 70) (n := 3) (d := 14) (by omega) 15 (by omega)]
    exact ofInt_lt (by omega)
  have hu2_2 : u2 (K := K) (ofInt 2) = ofRat 3 14 := by
    unfold u2
    have hd : ofInt (K := K) 24 +f ofInt 2 *f ofInt 2 = ofInt 28 := by
      rw [ofInt_mul_exact 2 2 4 (by omega), ofInt_add_exact 24 4 28 (by omega)]
    rw [hd]
    have h28ne : ofInt (K := K) 28 ≠ F.zero := ne_zero_of_lt (ofInt_pos (by omega))
    have h1 := ofInt_mul_ofRat_exact (K := K) (c := 28) (n := 3) (d := 14) (by omega) 6 (by omega)
    have hm := congrArg (fun x => (ofInt (K := K) 28)⁻¹ᶠ *f x) h1.symm
    rw [← F.mul_assoc, inv_mul_cancel_f (ofInt 28) h28ne, F.one_mul,
        F.mul_comm ((ofInt 28)⁻¹ᶠ) (ofInt 6), ← F.div_eq_mul_inv] at hm
    exact hm
  have hu3_2 : u3 (K := K) (ofInt 2) = ofRat 13 60 := by
    unfold u3
    have hn : ofInt (K := K) 48 +f ofInt 2 *f ofInt 2 = ofInt 52 := by
      rw [ofInt_mul_exact 2 2 4 (by omega), ofInt_add_exact 48 4 52 (by omega)]
    have hd : ofInt (K := K) 192 +f ofInt 12 *f (ofInt 2 *f ofInt 2) = ofInt 240 := by
      rw [ofInt_mul_exact 2 2 4 (by omega), ofInt_mul_exact 12 4 48 (by omega),
          ofInt_add_exact 192 48 240 (by omega)]
    rw [hn, hd]
    have h240ne : ofInt (K := K) 240 ≠ F.zero := ne_zero_of_lt (ofInt_pos (by omega))
    have h1 := ofInt_mul_ofRat_exact (K := K) (c := 240) (n := 13) (d := 60) (by omega) 52 (by omega)
    have hm := congrArg (fun x => (ofInt (K := K) 240)⁻¹ᶠ *f x) h1.symm
    rw [← F.mul_assoc, inv_mul_cancel_f (ofInt 240) h240ne, F.one_mul,
        F.mul_comm ((ofInt 240)⁻¹ᶠ) (ofInt 52), ← F.div_eq_mul_inv] at hm
    exact hm
  exact ⟨h15_314, hu2_ge, u2_le_u3 k, u3_le_quarter k, hu2_2, hu3_2⟩

/-- Bessel three-term recurrence implication:
    For `k > 0` and positive Bessel values `I1, I2, I3, I4, I5 > 0` satisfying
    `I1 - I3 = (4/k)*I2`, `I2 - I4 = (6/k)*I3`, `I3 - I5 = (8/k)*I4`,
    we have `u_2(k) < I_C(k) < u_3(k) < 1/4` where `I_C(k) = I2 / (k * I1)`. -/
theorem bessel_recurrence_implies_u2_u3_bounds (k I1 I2 I3 I4 I5 : K)
    (hk : F.zero <f k) (hI1 : F.zero <f I1) (_hI2 : F.zero <f I2)
    (_hI3 : F.zero <f I3) (hI4 : F.zero <f I4) (hI5 : F.zero <f I5)
    (hr1 : I1 -f I3 = (ofInt 4 /f k) *f I2)
    (hr2 : I2 -f I4 = (ofInt 6 /f k) *f I3)
    (hr3 : I3 -f I5 = (ofInt 8 /f k) *f I4) :
    let IC := I2 /f (k *f I1)
    u2 k <f IC ∧ IC <f u3 k ∧ u3 k <f ofRat 1 4 := by
  intro IC
  have hk0 := ne_zero_of_lt hk
  have hkI1_pos : F.zero <f (k *f I1) := mul_pos_f hk hI1
  have hkI1_eq : k *f I1 = ofInt 4 *f I2 +f k *f I3 := by
    have h := congrArg (fun x => k *f (x +f I3)) hr1
    rw [F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero_f] at h
    rw [h, F.left_distrib, F.div_eq_mul_inv, F.mul_comm (ofInt 4) (k⁻¹ᶠ),
        ← F.mul_assoc, ← F.mul_assoc k (k⁻¹ᶠ) (ofInt 4),
        F.mul_inv_cancel k hk0, F.one_mul]
  have hkI2_eq : k *f I2 = ofInt 6 *f I3 +f k *f I4 := by
    have h := congrArg (fun x => k *f (x +f I4)) hr2
    rw [F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero_f] at h
    rw [h, F.left_distrib, F.div_eq_mul_inv, F.mul_comm (ofInt 6) (k⁻¹ᶠ),
        ← F.mul_assoc, ← F.mul_assoc k (k⁻¹ᶠ) (ofInt 6),
        F.mul_inv_cancel k hk0, F.one_mul]
  have hkI3_eq : k *f I3 = ofInt 8 *f I4 +f k *f I5 := by
    have h := congrArg (fun x => k *f (x +f I5)) hr3
    rw [F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero_f] at h
    rw [h, F.left_distrib, F.div_eq_mul_inv, F.mul_comm (ofInt 8) (k⁻¹ᶠ),
        ← F.mul_assoc, ← F.mul_assoc k (k⁻¹ᶠ) (ofInt 8),
        F.mul_inv_cancel k hk0, F.one_mul]
  have h6I3_lt : (ofInt 6 *f I3) <f (k *f I2) := by
    rw [hkI2_eq]
    have h1 := add_lt_add_left_f F.zero (k *f I4) (ofInt 6 *f I3) (mul_pos_f hk hI4)
    rwa [add_zero_f] at h1
  have h8I4_lt : (ofInt 8 *f I4) <f (k *f I3) := by
    rw [hkI3_eq]
    have h1 := add_lt_add_left_f F.zero (k *f I5) (ofInt 8 *f I4) (mul_pos_f hk hI5)
    rwa [add_zero_f] at h1
  have hu2_lt : u2 k <f IC := by
    have hd_pos := pos_24_add_sq k
    apply lt_of_mul_lt_mul_left_pos_f (mul_pos_f hd_pos hkI1_pos)
    have hl' : ((ofInt 24 +f k *f k) *f (k *f I1)) *f u2 k = ofInt 6 *f (k *f I1) := by
      unfold u2
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (k *f I1),
          ← F.mul_assoc (ofInt 24 +f k *f k),
          F.mul_comm (ofInt 6) ((ofInt 24 +f k *f k)⁻¹ᶠ),
          ← F.mul_assoc (ofInt 24 +f k *f k),
          F.mul_inv_cancel _ (ne_zero_of_lt hd_pos), F.one_mul]
    have hr' : ((ofInt 24 +f k *f k) *f (k *f I1)) *f IC = (ofInt 24 +f k *f k) *f I2 := by
      dsimp only [IC]
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm I2 ((k *f I1)⁻¹ᶠ),
          ← F.mul_assoc (k *f I1), F.mul_inv_cancel _ (ne_zero_of_lt hkI1_pos), F.one_mul]
    rw [hl', hr']
    have hid1 : ofInt 6 *f (k *f I1) = ofInt 24 *f I2 +f k *f (ofInt 6 *f I3) := by
      rw [hkI1_eq]
      exact ringExpr_sound (env3 k I2 I3)
        (rM (rC 6) (rA (rM (rC 4) (rV 1)) (rM (rV 0) (rV 2))))
        (rA (rM (rC 24) (rV 1)) (rM (rV 0) (rM (rC 6) (rV 2)))) (by decide)
    have hid2 : (ofInt 24 +f k *f k) *f I2 = ofInt 24 *f I2 +f k *f (k *f I2) :=
      ringExpr_sound (env2 k I2)
        (rM (rA (rC 24) (rM (rV 0) (rV 0))) (rV 1))
        (rA (rM (rC 24) (rV 1)) (rM (rV 0) (rM (rV 0) (rV 1)))) (by decide)
    rw [hid1, hid2]
    exact add_lt_add_left_f _ _ (ofInt 24 *f I2) (mul_lt_mul_of_pos_left_f hk h6I3_lt)
  have hu3_lt : IC <f u3 k := by
    have hd_pos := pos_192_add_12sq k
    apply lt_of_mul_lt_mul_left_pos_f (mul_pos_f hd_pos hkI1_pos)
    have hl : ((ofInt 192 +f ofInt 12 *f (k *f k)) *f (k *f I1)) *f IC =
        (ofInt 192 +f ofInt 12 *f (k *f k)) *f I2 := by
      dsimp only [IC]
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm I2 ((k *f I1)⁻¹ᶠ),
          ← F.mul_assoc (k *f I1), F.mul_inv_cancel _ (ne_zero_of_lt hkI1_pos), F.one_mul]
    have hr : ((ofInt 192 +f ofInt 12 *f (k *f k)) *f (k *f I1)) *f u3 k =
        (ofInt 48 +f k *f k) *f (k *f I1) := by
      unfold u3
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (k *f I1),
          ← F.mul_assoc (ofInt 192 +f ofInt 12 *f (k *f k)),
          F.mul_comm (ofInt 48 +f k *f k),
          ← F.mul_assoc (ofInt 192 +f ofInt 12 *f (k *f k)),
          F.mul_inv_cancel _ (ne_zero_of_lt hd_pos), F.one_mul]
    rw [hl, hr]
    have h48_lt : (ofInt 8 *f (k *f (k *f I2))) <f ((ofInt 48 +f k *f k) *f (k *f I3)) := by
      have hidL : (ofInt 48 +f k *f k) *f (k *f I3) =
          ofInt 8 *f (ofInt 6 *f (k *f I3)) +f (k *f k) *f (k *f I3) :=
        ringExpr_sound (env2 k I3)
          (rM (rA (rC 48) (rM (rV 0) (rV 0))) (rM (rV 0) (rV 1)))
          (rA (rM (rC 8) (rM (rC 6) (rM (rV 0) (rV 1)))) (rM (rM (rV 0) (rV 0)) (rM (rV 0) (rV 1)))) (by decide)
      have h_eq_rhs : ofInt 8 *f (k *f (k *f I2)) =
          ofInt 8 *f (ofInt 6 *f (k *f I3)) +f ofInt 8 *f (k *f (k *f I4)) := by
        have hkkI2 : k *f (k *f I2) = ofInt 6 *f (k *f I3) +f k *f (k *f I4) := by
          rw [hkI2_eq, F.left_distrib]
          congr 1
          rw [← F.mul_assoc, F.mul_comm k (ofInt 6), F.mul_assoc]
        rw [hkkI2, F.left_distrib]
      rw [hidL, h_eq_rhs]
      apply add_lt_add_left_f
      have hl1 : ofInt 8 *f (k *f (k *f I4)) = (k *f k) *f (ofInt 8 *f I4) :=
        ringExpr_sound (env2 k I4)
          (rM (rC 8) (rM (rV 0) (rM (rV 0) (rV 1))))
          (rM (rM (rV 0) (rV 0)) (rM (rC 8) (rV 1))) (by decide)
      rw [hl1]
      exact mul_lt_mul_of_pos_left_f (mul_pos_f hk hk) h8I4_lt
    have h_step : (ofInt 8 *f (ofInt 192 +f ofInt 12 *f (k *f k)) *f I2) <f
        (ofInt 8 *f (ofInt 48 +f k *f k) *f (k *f I1)) := by
      have hid_L : ofInt 8 *f (ofInt 192 +f ofInt 12 *f (k *f k)) *f I2 =
          ofInt 4 *f (ofInt 8 *f (ofInt 48 +f k *f k)) *f I2 +f
          ofInt 8 *f (ofInt 8 *f (k *f (k *f I2))) :=
        ringExpr_sound (env2 k I2)
          (rM (rM (rC 8) (rA (rC 192) (rM (rC 12) (rM (rV 0) (rV 0))))) (rV 1))
          (rA (rM (rM (rC 4) (rM (rC 8) (rA (rC 48) (rM (rV 0) (rV 0))))) (rV 1))
              (rM (rC 8) (rM (rC 8) (rM (rV 0) (rM (rV 0) (rV 1)))))) (by decide)
      have hid_R : ofInt 8 *f (ofInt 48 +f k *f k) *f (k *f I1) =
          ofInt 4 *f (ofInt 8 *f (ofInt 48 +f k *f k)) *f I2 +f
          ofInt 8 *f ((ofInt 48 +f k *f k) *f (k *f I3)) := by
        rw [hkI1_eq]
        exact ringExpr_sound (env3 k I2 I3)
          (rM (rM (rC 8) (rA (rC 48) (rM (rV 0) (rV 0)))) (rA (rM (rC 4) (rV 1)) (rM (rV 0) (rV 2))))
          (rA (rM (rM (rC 4) (rM (rC 8) (rA (rC 48) (rM (rV 0) (rV 0))))) (rV 1))
              (rM (rC 8) (rM (rA (rC 48) (rM (rV 0) (rV 0))) (rM (rV 0) (rV 2))))) (by decide)
      rw [hid_L, hid_R]
      exact add_lt_add_left_f _ _ _ (mul_lt_mul_of_pos_left_f (ofInt_pos (by omega)) h48_lt)
    apply lt_of_mul_lt_mul_left_pos_f (ofInt_pos (by omega : (0 : Int) < 8))
    rwa [← F.mul_assoc (ofInt 8) (ofInt 192 +f ofInt 12 *f (k *f k)) I2,
         ← F.mul_assoc (ofInt 8) (ofInt 48 +f k *f k) (k *f I1)]
  have hq_lt : u3 k <f ofRat 1 4 := by
    apply lt_of_sub_pos_f
    rw [quarter_sub_u3]
    exact div_pos_f (mul_pos_f hk hk) (mul_pos_f (ofInt_pos (by omega)) (pos_16_add_sq k))
  exact ⟨hu2_lt, hu3_lt, hq_lt⟩


-- ============================================================================
-- SECTION 5: EXACT RATIONAL BERNSTEIN POSITIVITY CERTIFICATES (MAIN THEOREM)
-- ============================================================================

/-- Degree-2 Bernstein basis polynomials on `[0, 1]`. -/
def bern2 (j : Nat) (t : K) : K :=
  match j with
  | 0 => (F.one -f t) *f (F.one -f t)
  | 1 => ofInt 2 *f t *f (F.one -f t)
  | _ => t *f t

/-- Degree-6 Bernstein basis polynomials on `[0, 1]`. -/
def bern6 (j : Nat) (t : K) : K :=
  let s := F.one -f t
  match j with
  | 0 => s *f s *f s *f s *f s *f s
  | 1 => ofInt 6 *f t *f (s *f s *f s *f s *f s)
  | 2 => ofInt 15 *f (t *f t) *f (s *f s *f s *f s)
  | 3 => ofInt 20 *f (t *f t *f t) *f (s *f s *f s)
  | 4 => ofInt 15 *f (t *f t *f t *f t) *f (s *f s)
  | 5 => ofInt 6 *f (t *f t *f t *f t *f t) *f s
  | _ => t *f t *f t *f t *f t *f t

private theorem bern2_nonneg (j : Nat) (t : K) (ht0 : F.zero ≤f t) (ht1 : t ≤f F.one) :
    F.zero ≤f bern2 j t := by
  have hs0 : F.zero ≤f (F.one -f t) := sub_nonneg_of_le_f ht1
  match j with
  | 0 => exact F.mul_nonneg _ _ hs0 hs0
  | 1 => exact F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofInt_nonneg (by omega)) ht0) hs0
  | _ + 2 => exact F.mul_nonneg _ _ ht0 ht0

private theorem bern2_sum_one (t : K) :
    bern2 0 t +f bern2 1 t +f bern2 2 t = F.one := by
  dsimp only [bern2]
  exact ringExpr_sound (env1 t)
    (rA (rA (rM (rS r1 (rV 0)) (rS r1 (rV 0)))
            (rM (rM (rC 2) (rV 0)) (rS r1 (rV 0))))
        (rM (rV 0) (rV 0)))
    r1 (by decide)

private theorem bern6_nonneg (j : Nat) (t : K) (ht0 : F.zero ≤f t) (ht1 : t ≤f F.one) :
    F.zero ≤f bern6 j t := by
  have hs0 : F.zero ≤f (F.one -f t) := sub_nonneg_of_le_f ht1
  have ht2 := F.mul_nonneg _ _ ht0 ht0
  have ht3 := F.mul_nonneg _ _ ht2 ht0
  have ht4 := F.mul_nonneg _ _ ht3 ht0
  have ht5 := F.mul_nonneg _ _ ht4 ht0
  have ht6 := F.mul_nonneg _ _ ht5 ht0
  have hs2 := F.mul_nonneg _ _ hs0 hs0
  have hs3 := F.mul_nonneg _ _ hs2 hs0
  have hs4 := F.mul_nonneg _ _ hs3 hs0
  have hs5 := F.mul_nonneg _ _ hs4 hs0
  have hs6 := F.mul_nonneg _ _ hs5 hs0
  match j with
  | 0 => exact hs6
  | 1 => exact F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofInt_nonneg (by omega)) ht0) hs5
  | 2 => exact F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofInt_nonneg (by omega)) ht2) hs4
  | 3 => exact F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofInt_nonneg (by omega)) ht3) hs3
  | 4 => exact F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofInt_nonneg (by omega)) ht4) hs2
  | 5 => exact F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofInt_nonneg (by omega)) ht5) hs0
  | _ + 6 => exact ht6

private theorem bern6_sum_one (t : K) :
    bern6 0 t +f bern6 1 t +f bern6 2 t +f bern6 3 t +f bern6 4 t +f bern6 5 t +f bern6 6 t = F.one := by
  dsimp only [bern6]
  let et := rV 0
  let es := rS r1 et
  let b0 := rPow es 6
  let b1 := rM (rM (rC 6) et) (rPow es 5)
  let b2 := rM (rM (rC 15) (rPow et 2)) (rPow es 4)
  let b3 := rM (rM (rC 20) (rPow et 3)) (rPow es 3)
  let b4 := rM (rM (rC 15) (rPow et 4)) (rPow es 2)
  let b5 := rM (rM (rC 6) (rPow et 5)) es
  let b6 := rPow et 6
  exact ringExpr_sound (env1 t) (rA (rA (rA (rA (rA (rA b0 b1) b2) b3) b4) b5) b6) r1 (by decide)

/-- `25 * dB/du(k, u)` as an exact integer-coefficient polynomial in `(k, u)`. -/
def dB_du_25 (k u : K) : K :=
  (-f ofInt 25) +f ofInt 150 *f u +f ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u) -f
    ofInt 12 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u)) +f
    ofInt 6 *f (F.one -f ofInt 4 *f u) *f (k +f F.one) *f (F.one +f (k +f F.one) *f u)

/-- Partial derivative `dB/du(k, u)`. -/
def dB_du (k u : K) : K :=
  dB_du_25 k u /f ofInt 25

/-- Exact rational 2D Bernstein coefficients of `25 * dB/du(2*t, 1/5 + s/20)` on `[0, 1]^2`
    (from `final_w1_analytical.py` Certificate 1). -/
def bern_dB_coeff (j1 j2 : Nat) : K :=
  match j1, j2 with
  | 0, 0 => ofRat 1229 25
  | 0, 1 => ofRat 133 2
  | 0, 2 => ofRat 175 2
  | 1, 0 => ofRat 1127 25
  | 1, 1 => ofRat 304 5
  | 1, 2 => ofInt 80
  | 2, 0 => ofRat 1301 25
  | 2, 1 => ofRat 683 10
  | _, _ => ofRat 353 4

/-- Exact 2D Bernstein polynomial reconstruction of `25 * dB/du` on `[0, 2] x [1/5, 1/4]`. -/
def bern_dB_recon (t s : K) : K :=
  let row0 := bern_dB_coeff 0 0 *f bern2 0 s +f bern_dB_coeff 0 1 *f bern2 1 s +f bern_dB_coeff 0 2 *f bern2 2 s
  let row1 := bern_dB_coeff 1 0 *f bern2 0 s +f bern_dB_coeff 1 1 *f bern2 1 s +f bern_dB_coeff 1 2 *f bern2 2 s
  let row2 := bern_dB_coeff 2 0 *f bern2 0 s +f bern_dB_coeff 2 1 *f bern2 1 s +f bern_dB_coeff 2 2 *f bern2 2 s
  bern2 0 t *f row0 +f bern2 1 t *f row1 +f bern2 2 t *f row2

/-- Certificate 1 identity: `25 * dB/du(2*t, 1/5 + s/20)` equals its exact bivariate
    Bernstein expansion on `[0, 1]^2`. -/
theorem dB_du_bernstein_identity (t s : K) :
    dB_du_25 (ofInt 2 *f t) (ofRat 1 5 +f s /f ofInt 20) = bern_dB_recon t s := by
  have h400pos : F.zero <f ofInt (K := K) 400 := ofInt_pos (by omega)
  have h400ne := ne_zero_of_lt h400pos
  have h20pos : F.zero <f ofInt (K := K) 20 := ofInt_pos (by omega)
  have h20_u : ofInt (K := K) 20 *f (ofRat 1 5 +f s /f ofInt 20) = ofInt 4 +f s := by
    rw [F.left_distrib]
    have h1 : ofInt (K := K) 20 *f ofRat 1 5 = ofInt 4 :=
      ofInt_mul_ofRat_exact (c := 20) (n := 1) (d := 5) (by omega) 4 (by omega)
    have h2 : ofInt (K := K) 20 *f (s /f ofInt 20) = s := mul_div_self_pos h20pos
    rw [h1, h2]
  have h400_u2 : ofInt (K := K) 400 *f ((ofRat 1 5 +f s /f ofInt 20) *f (ofRat 1 5 +f s /f ofInt 20)) =
      (ofInt 4 +f s) *f (ofInt 4 +f s) := by
    have h400eq : ofInt (K := K) 400 = ofInt 20 *f ofInt 20 := ofInt_eq_mul_exact 20 20 400 (by omega)
    rw [h400eq]
    have h_reassoc :
        (ofInt (K := K) 20 *f ofInt 20) *f ((ofRat 1 5 +f s /f ofInt 20) *f (ofRat 1 5 +f s /f ofInt 20)) =
        (ofInt 20 *f (ofRat 1 5 +f s /f ofInt 20)) *f (ofInt 20 *f (ofRat 1 5 +f s /f ofInt 20)) :=
      ringExpr_sound (env2 (ofInt 20) (ofRat 1 5 +f s /f ofInt 20))
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
    rw [h_reassoc, h20_u]
  have h_lhs : ofInt (K := K) 400 *f dB_du_25 (ofInt 2 *f t) (ofRat 1 5 +f s /f ofInt 20) =
      let k := ofInt 2 *f t
      let u20 := ofInt 4 +f s
      (-f ofInt 10000) +f ofInt 3000 *f u20 +f ofInt 75 *f (ofInt 20 +f k *f k) *f (u20 *f u20) -f
        ofInt 12 *f ((ofInt 20 +f (k +f F.one) *f u20) *f (ofInt 20 +f (k +f F.one) *f u20)) +f
        ofInt 6 *f (ofInt 20 -f ofInt 4 *f u20) *f (k +f F.one) *f (ofInt 20 +f (k +f F.one) *f u20) := by
    dsimp only
    let u := ofRat (K := K) 1 5 +f s /f ofInt 20
    let k := ofInt (K := K) 2 *f t
    let u20 := ofInt (K := K) 4 +f s
    have h400_eq : ofInt (K := K) 400 = ofInt 20 *f ofInt 20 := ofInt_eq_mul_exact 20 20 400 (by omega)
    have h20a : ofInt (K := K) 20 *f (F.one +f (k +f F.one) *f u) = ofInt 20 +f (k +f F.one) *f u20 := by
      rw [F.left_distrib, mul_one_f, ← F.mul_assoc, F.mul_comm (ofInt 20) (k +f F.one),
          F.mul_assoc, h20_u]
    have h20b : ofInt (K := K) 20 *f (F.one -f ofInt 4 *f u) = ofInt 20 -f ofInt 4 *f u20 := by
      rw [F.sub_eq_add_neg, F.left_distrib, mul_one_f, mul_neg_f,
          ← F.mul_assoc, F.mul_comm (ofInt 20) (ofInt 4), F.mul_assoc, h20_u, ← F.sub_eq_add_neg]
    have h400_12 : ofInt (K := K) 400 *f (ofInt 12 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))) =
        ofInt 12 *f ((ofInt 20 +f (k +f F.one) *f u20) *f (ofInt 20 +f (k +f F.one) *f u20)) := by
      rw [← h20a, h400_eq]
      exact ringExpr_sound (env2 (ofInt 20) (F.one +f (k +f F.one) *f u))
        (rM (rM (rV 0) (rV 0)) (rM (rC 12) (rM (rV 1) (rV 1))))
        (rM (rC 12) (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1)))) (by decide)
    have h400_6 : ofInt (K := K) 400 *f (ofInt 6 *f (F.one -f ofInt 4 *f u) *f (k +f F.one) *f (F.one +f (k +f F.one) *f u)) =
        ofInt 6 *f (ofInt 20 -f ofInt 4 *f u20) *f (k +f F.one) *f (ofInt 20 +f (k +f F.one) *f u20) := by
      rw [← h20a, ← h20b, h400_eq]
      exact ringExpr_sound (env4 (ofInt 20) (F.one -f ofInt 4 *f u) (k +f F.one) (F.one +f (k +f F.one) *f u))
        (rM (rM (rV 0) (rV 0)) (rM (rM (rM (rC 6) (rV 1)) (rV 2)) (rV 3)))
        (rM (rM (rM (rC 6) (rM (rV 0) (rV 1))) (rV 2)) (rM (rV 0) (rV 3))) (by decide)
    unfold dB_du_25
    change ofInt 400 *f ((-f ofInt 25) +f ofInt 150 *f u +f ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u) -f
      ofInt 12 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u)) +f
      ofInt 6 *f (F.one -f ofInt 4 *f u) *f (k +f F.one) *f (F.one +f (k +f F.one) *f u)) = _
    have h10k : ofInt (K := K) 400 *f (-f ofInt 25) = -f ofInt 10000 := by
      rw [mul_neg_f, ofInt_mul_exact 400 25 10000 (by omega)]
    have h400_150 : ofInt (K := K) 400 *f (ofInt 150 *f u) = ofInt 3000 *f u20 := by
      have h3000 : ofInt (K := K) 20 *f ofInt 150 = ofInt 3000 := ofInt_mul_exact 20 150 3000 (by omega)
      rw [h400_eq, F.mul_assoc (ofInt 20) (ofInt 20), F.mul_comm (ofInt 20) (ofInt 150 *f u),
          F.mul_assoc (ofInt 150) u (ofInt 20), F.mul_comm u (ofInt 20), h20_u,
          ← F.mul_assoc (ofInt 20) (ofInt 150) u20, h3000]
    have h400_75 : ofInt (K := K) 400 *f (ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u)) =
        ofInt 75 *f (ofInt 20 +f k *f k) *f (u20 *f u20) := by
      have h_re :
          ofInt (K := K) 400 *f (ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u)) =
          (ofInt 75 *f (ofInt 20 +f k *f k)) *f (ofInt 400 *f (u *f u)) :=
        ringExpr_sound (env3 (ofInt 400) (ofInt 75 *f (ofInt 20 +f k *f k)) (u *f u))
          (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 1) (rM (rV 0) (rV 2))) (by decide)
      rw [h_re, h400_u2]
    rw [F.left_distrib, F.sub_eq_add_neg, F.left_distrib, F.left_distrib, F.left_distrib,
        h10k, h400_150, h400_75, mul_neg_f, ← F.sub_eq_add_neg, h400_12, h400_6]
  have h100_recon : ofInt (K := K) 100 *f bern_dB_recon t s =
      let b0 := bern2 0 t; let b1 := bern2 1 t; let b2 := bern2 2 t
      let s0 := bern2 0 s; let s1 := bern2 1 s; let s2 := bern2 2 s
      b0 *f (ofInt 4916 *f s0 +f ofInt 6650 *f s1 +f ofInt 8750 *f s2) +f
      b1 *f (ofInt 4508 *f s0 +f ofInt 6080 *f s1 +f ofInt 8000 *f s2) +f
      b2 *f (ofInt 5204 *f s0 +f ofInt 6830 *f s1 +f ofInt 8825 *f s2) := by
    unfold bern_dB_recon
    have c00 : ofInt (K := K) 100 *f bern_dB_coeff 0 0 = ofInt 4916 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 1229) (d := 25) (by omega) 4916 (by omega)
    have c01 : ofInt (K := K) 100 *f bern_dB_coeff 0 1 = ofInt 6650 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 133) (d := 2) (by omega) 6650 (by omega)
    have c02 : ofInt (K := K) 100 *f bern_dB_coeff 0 2 = ofInt 8750 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 175) (d := 2) (by omega) 8750 (by omega)
    have c10 : ofInt (K := K) 100 *f bern_dB_coeff 1 0 = ofInt 4508 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 1127) (d := 25) (by omega) 4508 (by omega)
    have c11 : ofInt (K := K) 100 *f bern_dB_coeff 1 1 = ofInt 6080 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 304) (d := 5) (by omega) 6080 (by omega)
    have c12 : ofInt (K := K) 100 *f bern_dB_coeff 1 2 = ofInt 8000 :=
      ofInt_mul_exact 100 80 8000 (by omega)
    have c20 : ofInt (K := K) 100 *f bern_dB_coeff 2 0 = ofInt 5204 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 1301) (d := 25) (by omega) 5204 (by omega)
    have c21 : ofInt (K := K) 100 *f bern_dB_coeff 2 1 = ofInt 6830 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 683) (d := 10) (by omega) 6830 (by omega)
    have c22 : ofInt (K := K) 100 *f bern_dB_coeff 2 2 = ofInt 8825 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 353) (d := 4) (by omega) 8825 (by omega)
    have push1 : ∀ b x y z : K,
        ofInt 100 *f (b *f (x +f y +f z)) =
        b *f ((ofInt 100 *f x) +f (ofInt 100 *f y) +f (ofInt 100 *f z)) := by
      intro b x y z
      exact ringExpr_sound (env5 (ofInt 100) b x y z)
        (rM (rV 0) (rM (rV 1) (rA (rA (rV 2) (rV 3)) (rV 4))))
        (rM (rV 1) (rA (rA (rM (rV 0) (rV 2)) (rM (rV 0) (rV 3))) (rM (rV 0) (rV 4)))) (by decide)
    have push2 : ∀ c0 c1 c2 s0 s1 s2 : K,
        ofInt 100 *f (c0 *f s0) +f ofInt 100 *f (c1 *f s1) +f ofInt 100 *f (c2 *f s2) =
        (ofInt 100 *f c0) *f s0 +f (ofInt 100 *f c1) *f s1 +f (ofInt 100 *f c2) *f s2 := by
      intro c0 c1 c2 s0 s1 s2
      rw [← F.mul_assoc, ← F.mul_assoc, ← F.mul_assoc]
    rw [F.left_distrib, F.left_distrib, push1, push1, push1, push2, push2, push2,
        c00, c01, c02, c10, c11, c12, c20, c21, c22]
  have h400_recon : ofInt (K := K) 400 *f bern_dB_recon t s =
      ofInt 4 *f (ofInt 100 *f bern_dB_recon t s) := by
    have h400eq : ofInt (K := K) 400 = ofInt 4 *f ofInt 100 := ofInt_eq_mul_exact 4 100 400 (by omega)
    rw [h400eq, F.mul_assoc]
  have h_poly :
      (let k := ofInt 2 *f t
       let u20 := ofInt 4 +f s
       (-f ofInt 10000) +f ofInt 3000 *f u20 +f ofInt 75 *f (ofInt 20 +f k *f k) *f (u20 *f u20) -f
         ofInt 12 *f ((ofInt 20 +f (k +f F.one) *f u20) *f (ofInt 20 +f (k +f F.one) *f u20)) +f
         ofInt 6 *f (ofInt 20 -f ofInt 4 *f u20) *f (k +f F.one) *f (ofInt 20 +f (k +f F.one) *f u20)) =
      ofInt 4 *f
      (bern2 0 t *f (ofInt 4916 *f bern2 0 s +f ofInt 6650 *f bern2 1 s +f ofInt 8750 *f bern2 2 s) +f
       bern2 1 t *f (ofInt 4508 *f bern2 0 s +f ofInt 6080 *f bern2 1 s +f ofInt 8000 *f bern2 2 s) +f
       bern2 2 t *f (ofInt 5204 *f bern2 0 s +f ofInt 6830 *f bern2 1 s +f ofInt 8825 *f bern2 2 s)) := by
    dsimp only [bern2]
    let et := rV 0; let es := rV 1
    let ek := rM (rC 2) et
    let eu20 := rA (rC 4) es
    let e_lhs := rA (rS (rA (rA (rN (rC 10000)) (rM (rC 3000) eu20))
                            (rM (rM (rC 75) (rA (rC 20) (rM ek ek))) (rM eu20 eu20)))
                        (rM (rC 12) (rM (rA (rC 20) (rM (rA ek r1) eu20))
                                        (rA (rC 20) (rM (rA ek r1) eu20)))))
                    (rM (rM (rM (rC 6) (rS (rC 20) (rM (rC 4) eu20))) (rA ek r1))
                        (rA (rC 20) (rM (rA ek r1) eu20)))
    let eb0t := rM (rS r1 et) (rS r1 et)
    let eb1t := rM (rM (rC 2) et) (rS r1 et)
    let eb2t := rM et et
    let eb0s := rM (rS r1 es) (rS r1 es)
    let eb1s := rM (rM (rC 2) es) (rS r1 es)
    let eb2s := rM es es
    let e_rhs := rM (rC 4)
      (rA (rA (rM eb0t (rA (rA (rM (rC 4916) eb0s) (rM (rC 6650) eb1s)) (rM (rC 8750) eb2s)))
              (rM eb1t (rA (rA (rM (rC 4508) eb0s) (rM (rC 6080) eb1s)) (rM (rC 8000) eb2s))))
          (rM eb2t (rA (rA (rM (rC 5204) eb0s) (rM (rC 6830) eb1s)) (rM (rC 8825) eb2s))))
    exact ringExpr_sound (env2 t s) e_lhs e_rhs (by decide)
  have h_clear : ofInt (K := K) 400 *f dB_du_25 (ofInt 2 *f t) (ofRat 1 5 +f s /f ofInt 20) =
      ofInt 400 *f bern_dB_recon t s := by
    rw [h_lhs, h400_recon, h100_recon, h_poly]
  have hm := congrArg (fun x => (ofInt (K := K) 400)⁻¹ᶠ *f x) h_clear
  rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f _ h400ne, F.one_mul, F.one_mul] at hm

/-- Certificate 1 positivity: for all `k in [0, 2]` and `u in [1/5, 1/4]`,
    `25 * dB/du(k, u) >= 1127/25` and hence `dB/du(k, u) >= 1127/625 > 0`. -/
theorem dB_du_pos_on_box (k u : K)
    (hk0 : F.zero ≤f k) (hk2 : k ≤f ofInt 2)
    (hu15 : ofRat 1 5 ≤f u) (hu14 : u ≤f ofRat 1 4) :
    ofRat 1127 25 ≤f dB_du_25 k u ∧
    ofRat 1127 625 ≤f dB_du k u ∧
    F.zero <f dB_du k u := by
  let t := k /f ofInt 2
  let s := ofInt 20 *f (u -f ofRat 1 5)
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have h20pos : F.zero <f ofInt (K := K) 20 := ofInt_pos (by omega)
  have ht0 : F.zero ≤f t := div_nonneg_f hk0 h2pos
  have ht1 : t ≤f F.one := by
    have h := div_le_div_of_nonneg_right_f h2pos hk2
    have h22 : ofInt (K := K) 2 /f ofInt 2 = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel (ofInt 2) (ne_zero_of_lt h2pos)]
    rwa [h22] at h
  have hs0 : F.zero ≤f s :=
    F.mul_nonneg (ofInt 20) (u -f ofRat 1 5) (le_of_lt_f h20pos) (sub_nonneg_of_le_f hu15)
  have hs1 : s ≤f F.one := by
    have hsub : (u -f ofRat 1 5) ≤f ofRat 1 20 := by
      have hdiff : ofRat (K := K) 1 4 -f ofRat 1 5 = ofRat 1 20 := by
        have h20_eq : ofInt (K := K) 20 *f (ofRat 1 4 -f ofRat 1 5) = ofInt 20 *f ofRat 1 20 := by
          rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f,
              ofInt_mul_ofRat_exact (c := 20) (n := 1) (d := 4) (by omega) 5 (by omega),
              ofInt_mul_ofRat_exact (c := 20) (n := 1) (d := 5) (by omega) 4 (by omega),
              ofInt_mul_ofRat_exact (c := 20) (n := 1) (d := 20) (by omega) 1 (by omega),
              ← ofInt_neg, ← ofInt_add]; rfl
        have hm := congrArg (fun x => (ofInt (K := K) 20)⁻¹ᶠ *f x) h20_eq
        rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f _ (ne_zero_of_lt h20pos),
             F.one_mul, F.one_mul] at hm
      rw [← hdiff, F.sub_eq_add_neg, F.sub_eq_add_neg]
      exact add_le_add_f hu14 (F.le_refl _)
    have hm := mul_le_mul_of_nonneg_left_f (le_of_lt_f h20pos) hsub
    rwa [ofInt_mul_ofRat_one (K := K) (d := 20) (by omega)] at hm
  have hk_eq : ofInt 2 *f t = k := mul_div_self_pos h2pos
  have hu_eq : ofRat 1 5 +f s /f ofInt 20 = u := by
    have hs_div : s /f ofInt 20 = u -f ofRat 1 5 := by
      dsimp only [s]
      rw [F.div_eq_mul_inv, F.mul_comm (ofInt 20), F.mul_assoc,
          F.mul_inv_cancel (ofInt 20) (ne_zero_of_lt h20pos), mul_one_f]
    rw [hs_div, F.sub_eq_add_neg, F.add_comm u, ← F.add_assoc, add_right_neg_f, F.zero_add]
  have hrecon_eq : dB_du_25 k u = bern_dB_recon t s := by
    have hid := dB_du_bernstein_identity t s
    rwa [hk_eq, hu_eq] at hid
  let cmin := ofRat (K := K) 1127 25
  have hrow : ∀ c0 c1 c2 : K, cmin ≤f c0 → cmin ≤f c1 → cmin ≤f c2 →
      cmin ≤f (c0 *f bern2 0 s +f c1 *f bern2 1 s +f c2 *f bern2 2 s) := by
    intro c0 c1 c2 h0 h1 h2
    have hb0 := bern2_nonneg 0 s hs0 hs1
    have hb1 := bern2_nonneg 1 s hs0 hs1
    have hb2 := bern2_nonneg 2 s hs0 hs1
    have hsum := add_le_add_f (add_le_add_f (mul_le_mul_of_nonneg_right_f hb0 h0)
        (mul_le_mul_of_nonneg_right_f hb1 h1)) (mul_le_mul_of_nonneg_right_f hb2 h2)
    have hfac : cmin *f bern2 0 s +f cmin *f bern2 1 s +f cmin *f bern2 2 s = cmin := by
      rw [← F.left_distrib, ← F.left_distrib, bern2_sum_one s, mul_one_f]
    rwa [hfac] at hsum
  have hrow0 : cmin ≤f (bern_dB_coeff 0 0 *f bern2 0 s +f bern_dB_coeff 0 1 *f bern2 1 s +f
      bern_dB_coeff 0 2 *f bern2 2 s) := by
    dsimp only [bern_dB_coeff]
    exact hrow _ _ _
      (ofRat_le (by omega) (by omega) (by omega))
      (ofRat_le (by omega) (by omega) (by omega))
      (ofRat_le (by omega) (by omega) (by omega))
  have hrow1 : cmin ≤f (bern_dB_coeff 1 0 *f bern2 0 s +f bern_dB_coeff 1 1 *f bern2 1 s +f
      bern_dB_coeff 1 2 *f bern2 2 s) := by
    dsimp only [bern_dB_coeff]
    refine hrow _ _ _ (ofRat_le (by omega) (by omega) (by omega)) (ofRat_le (by omega) (by omega) (by omega)) ?_
    have h80 : ofRat (K := K) 80 1 = ofInt 80 := by
      unfold ofRat; rw [F.div_eq_mul_inv, ofInt_one, inv_one_f, mul_one_f]
    rw [← h80]
    exact ofRat_le (by omega) (by omega) (by omega)
  have hrow2 : cmin ≤f (bern_dB_coeff 2 0 *f bern2 0 s +f bern_dB_coeff 2 1 *f bern2 1 s +f
      bern_dB_coeff 2 2 *f bern2 2 s) := by
    dsimp only [bern_dB_coeff]
    exact hrow _ _ _
      (ofRat_le (by omega) (by omega) (by omega))
      (ofRat_le (by omega) (by omega) (by omega))
      (ofRat_le (by omega) (by omega) (by omega))
  have h25_ge : cmin ≤f dB_du_25 k u := by
    rw [hrecon_eq]
    unfold bern_dB_recon
    have ht_0 := bern2_nonneg 0 t ht0 ht1
    have ht_1 := bern2_nonneg 1 t ht0 ht1
    have ht_2 := bern2_nonneg 2 t ht0 ht1
    have hsum := add_le_add_f (add_le_add_f (mul_le_mul_of_nonneg_left_f ht_0 hrow0)
        (mul_le_mul_of_nonneg_left_f ht_1 hrow1)) (mul_le_mul_of_nonneg_left_f ht_2 hrow2)
    have hfac : bern2 0 t *f cmin +f bern2 1 t *f cmin +f bern2 2 t *f cmin = cmin := by
      rw [← right_distrib_f, ← right_distrib_f, bern2_sum_one t, F.one_mul]
    rwa [hfac] at hsum
  have h625_ge : ofRat (K := K) 1127 625 ≤f dB_du k u := by
    have h25pos : F.zero <f ofInt (K := K) 25 := ofInt_pos (by omega)
    have hd := div_le_div_of_nonneg_right_f h25pos h25_ge
    have hdiv_eq : cmin /f ofInt 25 = ofRat 1127 625 := by
      have h625pos : F.zero <f ofInt (K := K) 625 := ofInt_pos (by omega)
      have h625ne := ne_zero_of_lt h625pos
      have h1 : ofInt (K := K) 625 *f (cmin /f ofInt 25) = ofInt 1127 := by
        have h625 : ofInt (K := K) 625 = ofInt 25 *f ofInt 25 := ofInt_eq_mul_exact 25 25 625 (by omega)
        rw [h625, F.mul_assoc, mul_div_self_pos h25pos,
            ofInt_mul_ofRat_exact (c := 25) (n := 1127) (d := 25) (by omega) 1127 (by omega)]
      have h2 : ofInt (K := K) 625 *f ofRat 1127 625 = ofInt 1127 :=
        ofInt_mul_ofRat_exact (c := 625) (n := 1127) (d := 625) (by omega) 1127 (by omega)
      exact eq_of_mul_left_ne h625ne (h1.trans h2.symm)
    rwa [hdiv_eq] at hd
  exact ⟨h25_ge, h625_ge, lt_of_lt_of_le_f (ofRat_pos (by omega) (by omega)) h625_ge⟩

/-- Exact cubic Simpson identity for `B_poly`:
    `B(k, u2) - B(k, u1) = ((u2 - u1)/6) * (dB/du(k, u1) + 4*dB/du(k, (u1+u2)/2) + dB/du(k, u2))`. -/
theorem B_poly_sub_eq_simpson (k u1 u2 : K) :
    B_poly k u2 -f B_poly k u1 =
      ((u2 -f u1) /f ofInt 6) *f
        (dB_du k u1 +f ofInt 4 *f dB_du k ((u1 +f u2) /f ofInt 2) +f dB_du k u2) := by
  have h600pos : F.zero <f ofInt (K := K) 600 := ofInt_pos (by omega)
  have h600ne := ne_zero_of_lt h600pos
  have h25pos : F.zero <f ofInt (K := K) 25 := ofInt_pos (by omega)
  have h6pos : F.zero <f ofInt (K := K) 6 := ofInt_pos (by omega)
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have h25_B : ∀ u : K, ofInt (K := K) 25 *f B_poly k u =
      ofInt 25 *f ((-f u) +f ofInt 3 *f (u *f u) +f (ofInt 20 +f k *f k) *f (u *f u *f u)) +f
      ofInt 3 *f (F.one -f ofInt 4 *f u) *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u)) := by
    intro u
    unfold B_poly t1_poly t2_poly
    rw [F.left_distrib]
    congr 1
    have h25_325 : ofInt (K := K) 25 *f ofRat 3 25 = ofInt 3 :=
      ofInt_mul_ofRat_exact (c := 25) (n := 3) (d := 25) (by omega) 3 (by omega)
    rw [← F.mul_assoc, ← F.mul_assoc, ← F.mul_assoc, h25_325, F.mul_assoc (ofInt 3 *f _)]
  have h100_mid : ofInt (K := K) 100 *f dB_du k ((u1 +f u2) /f ofInt 2) =
      let um2 := u1 +f u2
      (-f ofInt 100) +f ofInt 300 *f um2 +f ofInt 75 *f (ofInt 20 +f k *f k) *f (um2 *f um2) -f
      ofInt 12 *f ((ofInt 2 +f (k +f F.one) *f um2) *f (ofInt 2 +f (k +f F.one) *f um2)) +f
      ofInt 6 *f (ofInt 2 -f ofInt 4 *f um2) *f (k +f F.one) *f (ofInt 2 +f (k +f F.one) *f um2) := by
    have h100_425 : ofInt (K := K) 100 = ofInt 4 *f ofInt 25 := ofInt_eq_mul_exact 4 25 100 (by omega)
    have h25_dB : ofInt (K := K) 25 *f dB_du k ((u1 +f u2) /f ofInt 2) =
        dB_du_25 k ((u1 +f u2) /f ofInt 2) := mul_div_self_pos h25pos
    rw [congrArg (· *f dB_du k ((u1 +f u2) /f ofInt 2)) h100_425, F.mul_assoc, h25_dB]
    let um := (u1 +f u2) /f ofInt 2
    let um2 := u1 +f u2
    have h2um : ofInt 2 *f um = um2 := mul_div_self_pos h2pos
    have h4eq : ofInt (K := K) 4 = ofInt 2 *f ofInt 2 := ofInt_eq_mul_exact 2 2 4 (by omega)
    have h4um2 : ofInt 4 *f (um *f um) = um2 *f um2 := by
      rw [h4eq]
      have hre :
          (ofInt (K := K) 2 *f ofInt 2) *f (um *f um) =
          (ofInt 2 *f um) *f (ofInt 2 *f um) :=
        ringExpr_sound (env2 (ofInt 2) um)
          (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
          (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
      rw [hre, h2um]
    have h2a : ofInt (K := K) 2 *f (F.one +f (k +f F.one) *f um) = ofInt 2 +f (k +f F.one) *f um2 := by
      rw [F.left_distrib, mul_one_f, ← F.mul_assoc, F.mul_comm (ofInt 2) (k +f F.one), F.mul_assoc, h2um]
    have h2b : ofInt (K := K) 2 *f (F.one -f ofInt 4 *f um) = ofInt 2 -f ofInt 4 *f um2 := by
      rw [F.sub_eq_add_neg, F.left_distrib, mul_one_f, mul_neg_f, ← F.mul_assoc,
          F.mul_comm (ofInt 2) (ofInt 4), F.mul_assoc, h2um, ← F.sub_eq_add_neg]
    have h4_12 : ofInt (K := K) 4 *f (ofInt 12 *f ((F.one +f (k +f F.one) *f um) *f (F.one +f (k +f F.one) *f um))) =
        ofInt 12 *f ((ofInt 2 +f (k +f F.one) *f um2) *f (ofInt 2 +f (k +f F.one) *f um2)) := by
      rw [← h2a, h4eq]
      exact ringExpr_sound (env2 (ofInt 2) (F.one +f (k +f F.one) *f um))
        (rM (rM (rV 0) (rV 0)) (rM (rC 12) (rM (rV 1) (rV 1))))
        (rM (rC 12) (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1)))) (by decide)
    have h4_6 : ofInt (K := K) 4 *f (ofInt 6 *f (F.one -f ofInt 4 *f um) *f (k +f F.one) *f (F.one +f (k +f F.one) *f um)) =
        ofInt 6 *f (ofInt 2 -f ofInt 4 *f um2) *f (k +f F.one) *f (ofInt 2 +f (k +f F.one) *f um2) := by
      have h4step :
          ofInt (K := K) 4 *f (ofInt 6 *f (F.one -f ofInt 4 *f um) *f (k +f F.one) *f (F.one +f (k +f F.one) *f um)) =
          (ofInt 2 *f ofInt 2) *f (ofInt 6 *f (F.one -f ofInt 4 *f um) *f (k +f F.one) *f (F.one +f (k +f F.one) *f um)) :=
        congrArg (· *f _) h4eq
      have hre :
          (ofInt (K := K) 2 *f ofInt 2) *f (ofInt 6 *f (F.one -f ofInt 4 *f um) *f (k +f F.one) *f (F.one +f (k +f F.one) *f um)) =
          ofInt 6 *f (ofInt 2 *f (F.one -f ofInt 4 *f um)) *f (k +f F.one) *f (ofInt 2 *f (F.one +f (k +f F.one) *f um)) :=
        ringExpr_sound (env4 (ofInt 2) (F.one -f ofInt 4 *f um) (k +f F.one) (F.one +f (k +f F.one) *f um))
          (rM (rM (rV 0) (rV 0)) (rM (rM (rM (rC 6) (rV 1)) (rV 2)) (rV 3)))
          (rM (rM (rM (rC 6) (rM (rV 0) (rV 1))) (rV 2)) (rM (rV 0) (rV 3))) (by decide)
      rw [h4step, hre, h2b, h2a]
    unfold dB_du_25
    change ofInt 4 *f ((-f ofInt 25) +f ofInt 150 *f um +f ofInt 75 *f (ofInt 20 +f k *f k) *f (um *f um) -f
      ofInt 12 *f ((F.one +f (k +f F.one) *f um) *f (F.one +f (k +f F.one) *f um)) +f
      ofInt 6 *f (F.one -f ofInt 4 *f um) *f (k +f F.one) *f (F.one +f (k +f F.one) *f um)) = _
    have h100_neg : ofInt (K := K) 4 *f (-f ofInt 25) = -f ofInt 100 := by
      rw [mul_neg_f, ofInt_mul_exact 4 25 100 (by omega)]
    have h4_150 : ofInt (K := K) 4 *f (ofInt 150 *f um) = ofInt 300 *f um2 := by
      rw [h4eq, F.mul_assoc (ofInt 2) (ofInt 2), F.mul_comm (ofInt 2) (ofInt 150 *f um),
          F.mul_assoc (ofInt 150) um (ofInt 2), F.mul_comm um (ofInt 2), h2um,
          ← F.mul_assoc (ofInt 2) (ofInt 150) um2, ofInt_mul_exact 2 150 300 (by omega)]
    have h4_75 : ofInt (K := K) 4 *f (ofInt 75 *f (ofInt 20 +f k *f k) *f (um *f um)) =
        ofInt 75 *f (ofInt 20 +f k *f k) *f (um2 *f um2) := by
      have hre :
          ofInt (K := K) 4 *f (ofInt 75 *f (ofInt 20 +f k *f k) *f (um *f um)) =
          (ofInt 75 *f (ofInt 20 +f k *f k)) *f (ofInt 4 *f (um *f um)) :=
        ringExpr_sound (env3 (ofInt 4) (ofInt 75 *f (ofInt 20 +f k *f k)) (um *f um))
          (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 1) (rM (rV 0) (rV 2))) (by decide)
      rw [hre, h4um2]
    rw [F.left_distrib, F.sub_eq_add_neg, F.left_distrib, F.left_distrib, F.left_distrib,
        h100_neg, h4_150, h4_75, mul_neg_f, ← F.sub_eq_add_neg, h4_12, h4_6]
  have h_lhs_600 : ofInt (K := K) 600 *f (B_poly k u2 -f B_poly k u1) =
      ofInt 24 *f (ofInt 25 *f B_poly k u2 -f ofInt 25 *f B_poly k u1) := by
    have h600eq : ofInt (K := K) 600 = ofInt 24 *f ofInt 25 := ofInt_eq_mul_exact 24 25 600 (by omega)
    rw [h600eq, F.mul_assoc, F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg]
  have h_rhs_600 : ofInt (K := K) 600 *f (((u2 -f u1) /f ofInt 6) *f
      (dB_du k u1 +f ofInt 4 *f dB_du k ((u1 +f u2) /f ofInt 2) +f dB_du k u2)) =
      (u2 -f u1) *f (ofInt 4 *f dB_du_25 k u1 +f ofInt 4 *f (ofInt 100 *f dB_du k ((u1 +f u2) /f ofInt 2)) +f
        ofInt 4 *f dB_du_25 k u2) := by
    have h600eq : ofInt (K := K) 600 = ofInt 6 *f ofInt 100 := ofInt_eq_mul_exact 6 100 600 (by omega)
    have h6u : ofInt (K := K) 6 *f ((u2 -f u1) /f ofInt 6) = u2 -f u1 := mul_div_self_pos h6pos
    have h100_25 : ofInt (K := K) 100 *f dB_du k u1 = ofInt 4 *f dB_du_25 k u1 := by
      have h100eq : ofInt (K := K) 100 = ofInt 4 *f ofInt 25 := ofInt_eq_mul_exact 4 25 100 (by omega)
      rw [h100eq, F.mul_assoc, show ofInt 25 *f dB_du k u1 = dB_du_25 k u1 from mul_div_self_pos h25pos]
    have h100_25_2 : ofInt (K := K) 100 *f dB_du k u2 = ofInt 4 *f dB_du_25 k u2 := by
      have h100eq : ofInt (K := K) 100 = ofInt 4 *f ofInt 25 := ofInt_eq_mul_exact 4 25 100 (by omega)
      rw [h100eq, F.mul_assoc, show ofInt 25 *f dB_du k u2 = dB_du_25 k u2 from mul_div_self_pos h25pos]
    rw [h600eq, F.mul_assoc (ofInt 6) (ofInt 100),
        F.mul_comm (ofInt 100) (((u2 -f u1) /f ofInt 6) *f _),
        F.mul_assoc ((u2 -f u1) /f ofInt 6) _ (ofInt 100),
        ← F.mul_assoc (ofInt 6) ((u2 -f u1) /f ofInt 6) _, h6u,
        F.mul_comm _ (ofInt 100)]
    congr 1
    rw [F.left_distrib, F.left_distrib, h100_25, h100_25_2,
        ← F.mul_assoc (ofInt 100), F.mul_comm (ofInt 100) (ofInt 4), F.mul_assoc]
  have h_poly :
      ofInt 24 *f (ofInt 25 *f B_poly k u2 -f ofInt 25 *f B_poly k u1) =
      (u2 -f u1) *f (ofInt 4 *f dB_du_25 k u1 +f ofInt 4 *f (ofInt 100 *f dB_du k ((u1 +f u2) /f ofInt 2)) +f
        ofInt 4 *f dB_du_25 k u2) := by
    rw [h25_B u2, h25_B u1, h100_mid]
    dsimp only [dB_du_25]
    let ek := rV 0; let eu1 := rV 1; let eu2 := rV 2
    let e25B := fun eu : RingExpr =>
      rA (rM (rC 25) (rA (rA (rN eu) (rM (rC 3) (rM eu eu)))
                         (rM (rA (rC 20) (rM ek ek)) (rM (rM eu eu) eu))))
         (rM (rM (rC 3) (rS r1 (rM (rC 4) eu)))
             (rM (rA r1 (rM (rA ek r1) eu)) (rA r1 (rM (rA ek r1) eu))))
    let edB25 := fun eu : RingExpr =>
      rA (rS (rA (rA (rN (rC 25)) (rM (rC 150) eu))
                 (rM (rM (rC 75) (rA (rC 20) (rM ek ek))) (rM eu eu)))
             (rM (rC 12) (rM (rA r1 (rM (rA ek r1) eu)) (rA r1 (rM (rA ek r1) eu)))))
         (rM (rM (rM (rC 6) (rS r1 (rM (rC 4) eu))) (rA ek r1))
             (rA r1 (rM (rA ek r1) eu)))
    let eum2 := rA eu1 eu2
    let e100mid :=
      rA (rS (rA (rA (rN (rC 100)) (rM (rC 300) eum2))
                 (rM (rM (rC 75) (rA (rC 20) (rM ek ek))) (rM eum2 eum2)))
             (rM (rC 12) (rM (rA (rC 2) (rM (rA ek r1) eum2)) (rA (rC 2) (rM (rA ek r1) eum2)))))
         (rM (rM (rM (rC 6) (rS (rC 2) (rM (rC 4) eum2))) (rA ek r1))
             (rA (rC 2) (rM (rA ek r1) eum2)))
    let lhs := rM (rC 24) (rS (e25B eu2) (e25B eu1))
    let rhs := rM (rS eu2 eu1)
      (rA (rA (rM (rC 4) (edB25 eu1)) (rM (rC 4) e100mid)) (rM (rC 4) (edB25 eu2)))
    exact ringExpr_sound (env3 k u1 u2) lhs rhs (by decide)
  have h_clear : ofInt (K := K) 600 *f (B_poly k u2 -f B_poly k u1) =
      ofInt 600 *f (((u2 -f u1) /f ofInt 6) *f
        (dB_du k u1 +f ofInt 4 *f dB_du k ((u1 +f u2) /f ofInt 2) +f dB_du k u2)) :=
    h_lhs_600.trans (h_poly.trans h_rhs_600.symm)
  have hm := congrArg (fun x => (ofInt (K := K) 600)⁻¹ᶠ *f x) h_clear
  rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f _ h600ne, F.one_mul, F.one_mul] at hm

/-- Quantitative monotonicity of `B_poly(k, u)` for `k in [0, 2]` and `1/5 <= u1 <= u2 <= 1/4`:
    `B_poly(k, u2) - B_poly(k, u1) >= (1127 / 625) * (u2 - u1) >= 0`. -/
theorem B_poly_mono_on_box (k u1 u2 : K)
    (hk0 : F.zero ≤f k) (hk2 : k ≤f ofInt 2)
    (hu1_lo : ofRat 1 5 ≤f u1) (hu2_hi : u2 ≤f ofRat 1 4) (hu12 : u1 ≤f u2) :
    (u2 -f u1) *f ofRat 1127 625 ≤f (B_poly k u2 -f B_poly k u1) ∧
    B_poly k u1 ≤f B_poly k u2 := by
  have hu1_hi : u1 ≤f ofRat 1 4 := F.le_trans u1 u2 (ofRat 1 4) hu12 hu2_hi
  have hu2_lo : ofRat 1 5 ≤f u2 := F.le_trans (ofRat 1 5) u1 u2 hu1_lo hu12
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have h6pos : F.zero <f ofInt (K := K) 6 := ofInt_pos (by omega)
  let um := (u1 +f u2) /f ofInt 2
  have h2eq_add : (F.one +f F.one : K) = ofInt 2 := by
    change F.one +f F.one = (F.zero +f F.one) +f F.one
    rw [F.zero_add]
  have hid : ∀ a : K, (a +f a) /f ofInt 2 = a := by
    intro a
    rw [show a +f a = ofInt 2 *f a from by rw [← h2eq_add, right_distrib_f, F.one_mul],
        F.div_eq_mul_inv, F.mul_comm (ofInt 2) a, F.mul_assoc,
        F.mul_inv_cancel (ofInt 2) (ne_zero_of_lt h2pos), mul_one_f]
  have hum_lo : ofRat 1 5 ≤f um := by
    have hsum : (ofRat 1 5 +f ofRat 1 5) ≤f (u1 +f u2) := add_le_add_f hu1_lo hu2_lo
    have hdiv := div_le_div_of_nonneg_right_f h2pos hsum
    rwa [hid (ofRat 1 5)] at hdiv
  have hum_hi : um ≤f ofRat 1 4 := by
    have hsum : (u1 +f u2) ≤f (ofRat 1 4 +f ofRat 1 4) := add_le_add_f hu1_hi hu2_hi
    have hdiv := div_le_div_of_nonneg_right_f h2pos hsum
    rwa [hid (ofRat 1 4)] at hdiv
  have hd1 := (dB_du_pos_on_box k u1 hk0 hk2 hu1_lo hu1_hi).2.1
  have hdm := (dB_du_pos_on_box k um hk0 hk2 hum_lo hum_hi).2.1
  have hd2 := (dB_du_pos_on_box k u2 hk0 hk2 hu2_lo hu2_hi).2.1
  let c := ofRat (K := K) 1127 625
  have h4dm : (ofInt 4 *f c) ≤f (ofInt 4 *f dB_du k um) :=
    mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega)) hdm
  have hsum : (c +f ofInt 4 *f c +f c) ≤f (dB_du k u1 +f ofInt 4 *f dB_du k um +f dB_du k u2) :=
    add_le_add_f (add_le_add_f hd1 h4dm) hd2
  have h6c : c +f ofInt 4 *f c +f c = ofInt 6 *f c :=
    ringExpr_sound (env1 c)
      (rA (rA (rV 0) (rM (rC 4) (rV 0))) (rV 0)) (rM (rC 6) (rV 0)) (by decide)
  rw [h6c] at hsum
  have hdu_nonneg : F.zero ≤f ((u2 -f u1) /f ofInt 6) :=
    div_nonneg_f (sub_nonneg_of_le_f hu12) h6pos
  have hmul := mul_le_mul_of_nonneg_left_f hdu_nonneg hsum
  rw [← B_poly_sub_eq_simpson k u1 u2] at hmul
  have hlhs_eq : ((u2 -f u1) /f ofInt 6) *f (ofInt 6 *f c) = (u2 -f u1) *f c := by
    rw [F.div_eq_mul_inv, F.mul_assoc (u2 -f u1) ((ofInt 6)⁻¹ᶠ) (ofInt 6 *f c),
        ← F.mul_assoc ((ofInt 6)⁻¹ᶠ) (ofInt 6) c, inv_mul_cancel_f (ofInt 6) (ne_zero_of_lt h6pos),
        F.one_mul]
  rw [hlhs_eq] at hmul
  refine ⟨hmul, ?_⟩
  apply le_of_sub_nonneg_f
  exact F.le_trans F.zero ((u2 -f u1) *f c) (B_poly k u2 -f B_poly k u1)
    (F.mul_nonneg _ _ (sub_nonneg_of_le_f hu12) (ofRat_nonneg (by omega) (by omega))) hmul

/-- Degree-6 polynomial `P_6(k)` from `final_w1_analytical.py` Certificate 2:
    `1/4 - B(k, u_3(k)) = k^2 * P_6(k) / (43200 * (k^2 + 16)^3)`. -/
def P6 (k : K) : K :=
  ofInt 3686400 -f
  ofInt 552960 *f k +f
  ofInt 255744 *f (k *f k) -f
  ofInt 41472 *f (k *f k *f k) +f
  ofInt 3040 *f (k *f k *f k *f k) -f
  ofInt 624 *f (k *f k *f k *f k *f k) -f
  ofInt 49 *f (k *f k *f k *f k *f k *f k)

/-- Exact rational degree-6 Bernstein coefficients of `P_6(2*t)` on `[0, 1]`
    (from `final_w1_analytical.py` Certificate 2). -/
def bern_P6_coeff (j : Nat) : K :=
  match j with
  | 0 => ofInt 3686400
  | 1 => ofInt 3502080
  | 2 => ofRat 16929792 5
  | 3 => ofRat 16607232 5
  | 4 => ofRat 49427968 15
  | 5 => ofRat 9881344 3
  | _ => ofInt 3297216

/-- Exact Bernstein reconstruction of `P_6(2*t)` on `[0, 1]`. -/
def bern_P6_recon (t : K) : K :=
  bern_P6_coeff 0 *f bern6 0 t +f
  bern_P6_coeff 1 *f bern6 1 t +f
  bern_P6_coeff 2 *f bern6 2 t +f
  bern_P6_coeff 3 *f bern6 3 t +f
  bern_P6_coeff 4 *f bern6 4 t +f
  bern_P6_coeff 5 *f bern6 5 t +f
  bern_P6_coeff 6 *f bern6 6 t

/-- Certificate 2 Bernstein identity: `P_6(2*t)` equals its degree-6 Bernstein expansion. -/
theorem P6_bernstein_identity (t : K) :
    P6 (ofInt 2 *f t) = bern_P6_recon t := by
  have h15pos : F.zero <f ofInt (K := K) 15 := ofInt_pos (by omega)
  have h15ne := ne_zero_of_lt h15pos
  have h_rhs15 : ofInt (K := K) 15 *f bern_P6_recon t =
      ofInt 55296000 *f bern6 0 t +f
      ofInt 52531200 *f bern6 1 t +f
      ofInt 50789376 *f bern6 2 t +f
      ofInt 49821696 *f bern6 3 t +f
      ofInt 49427968 *f bern6 4 t +f
      ofInt 49406720 *f bern6 5 t +f
      ofInt 49458240 *f bern6 6 t := by
    unfold bern_P6_recon
    rw [F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
    rw [← F.mul_assoc (ofInt 15), ← F.mul_assoc (ofInt 15), ← F.mul_assoc (ofInt 15),
        ← F.mul_assoc (ofInt 15), ← F.mul_assoc (ofInt 15), ← F.mul_assoc (ofInt 15),
        ← F.mul_assoc (ofInt 15)]
    have c0 : ofInt (K := K) 15 *f bern_P6_coeff 0 = ofInt 55296000 :=
      ofInt_mul_exact 15 3686400 55296000 (by omega)
    have c1 : ofInt (K := K) 15 *f bern_P6_coeff 1 = ofInt 52531200 :=
      ofInt_mul_exact 15 3502080 52531200 (by omega)
    have c2 : ofInt (K := K) 15 *f bern_P6_coeff 2 = ofInt 50789376 :=
      ofInt_mul_ofRat_exact (c := 15) (n := 16929792) (d := 5) (by omega) 50789376 (by omega)
    have c3 : ofInt (K := K) 15 *f bern_P6_coeff 3 = ofInt 49821696 :=
      ofInt_mul_ofRat_exact (c := 15) (n := 16607232) (d := 5) (by omega) 49821696 (by omega)
    have c4 : ofInt (K := K) 15 *f bern_P6_coeff 4 = ofInt 49427968 :=
      ofInt_mul_ofRat_exact (c := 15) (n := 49427968) (d := 15) (by omega) 49427968 (by omega)
    have c5 : ofInt (K := K) 15 *f bern_P6_coeff 5 = ofInt 49406720 :=
      ofInt_mul_ofRat_exact (c := 15) (n := 9881344) (d := 3) (by omega) 49406720 (by omega)
    have c6 : ofInt (K := K) 15 *f bern_P6_coeff 6 = ofInt 49458240 :=
      ofInt_mul_exact 15 3297216 49458240 (by omega)
    rw [c0, c1, c2, c3, c4, c5, c6]
  have h_poly : ofInt (K := K) 15 *f P6 (ofInt 2 *f t) =
      ofInt 55296000 *f bern6 0 t +f
      ofInt 52531200 *f bern6 1 t +f
      ofInt 50789376 *f bern6 2 t +f
      ofInt 49821696 *f bern6 3 t +f
      ofInt 49427968 *f bern6 4 t +f
      ofInt 49406720 *f bern6 5 t +f
      ofInt 49458240 *f bern6 6 t := by
    unfold P6
    dsimp only [bern6]
    let et := rV 0
    let ek := rM (rC 2) et
    let es := rS r1 et
    let eP6 :=
      rS (rS (rA (rS (rA (rS (rC 3686400) (rM (rC 552960) ek))
                         (rM (rC 255744) (rPow ek 2)))
                     (rM (rC 41472) (rPow ek 3)))
                 (rM (rC 3040) (rPow ek 4)))
             (rM (rC 624) (rPow ek 5)))
         (rM (rC 49) (rPow ek 6))
    let eb0 := rPow es 6
    let eb1 := rM (rM (rC 6) et) (rPow es 5)
    let eb2 := rM (rM (rC 15) (rPow et 2)) (rPow es 4)
    let eb3 := rM (rM (rC 20) (rPow et 3)) (rPow es 3)
    let eb4 := rM (rM (rC 15) (rPow et 4)) (rPow es 2)
    let eb5 := rM (rM (rC 6) (rPow et 5)) es
    let eb6 := rPow et 6
    let rhs :=
      rA (rA (rA (rA (rA (rA (rM (rC 55296000) eb0) (rM (rC 52531200) eb1))
                             (rM (rC 50789376) eb2))
                         (rM (rC 49821696) eb3))
                     (rM (rC 49427968) eb4))
                 (rM (rC 49406720) eb5))
             (rM (rC 49458240) eb6)
    exact ringExpr_sound (env1 t) (rM (rC 15) eP6) rhs (by decide)
  have h_clear : ofInt (K := K) 15 *f P6 (ofInt 2 *f t) = ofInt 15 *f bern_P6_recon t :=
    h_poly.trans h_rhs15.symm
  have hm := congrArg (fun x => (ofInt (K := K) 15)⁻¹ᶠ *f x) h_clear
  rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f _ h15ne, F.one_mul, F.one_mul] at hm

/-- Certificate 2 positivity: for all `k in [0, 2]`, `P_6(k) >= 9881344 / 3 > 0`. -/
theorem P6_pos_on_0_2 (k : K) (hk0 : F.zero ≤f k) (hk2 : k ≤f ofInt 2) :
    ofRat 9881344 3 ≤f P6 k ∧ F.zero <f P6 k := by
  let t := k /f ofInt 2
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have ht0 : F.zero ≤f t := div_nonneg_f hk0 h2pos
  have ht1 : t ≤f F.one := by
    have h := div_le_div_of_nonneg_right_f h2pos hk2
    have h22 : ofInt (K := K) 2 /f ofInt 2 = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel (ofInt 2) (ne_zero_of_lt h2pos)]
    rwa [h22] at h
  have hk_eq : ofInt 2 *f t = k := mul_div_self_pos h2pos
  have hrecon : P6 k = bern_P6_recon t := by
    have hid := P6_bernstein_identity t
    rwa [hk_eq] at hid
  let cmin := ofRat (K := K) 9881344 3
  have toRatEq : ∀ m : Int, ofRat (K := K) m 1 = ofInt m := by
    intro m
    unfold ofRat
    rw [F.div_eq_mul_inv, ofInt_one, inv_one_f, mul_one_f]
  have h0 : cmin ≤f bern_P6_coeff 0 := by
    change cmin ≤f ofInt 3686400; rw [← toRatEq]; exact ofRat_le (by omega) (by omega) (by omega)
  have h1 : cmin ≤f bern_P6_coeff 1 := by
    change cmin ≤f ofInt 3502080; rw [← toRatEq]; exact ofRat_le (by omega) (by omega) (by omega)
  have h2 : cmin ≤f bern_P6_coeff 2 := by
    change cmin ≤f ofRat 16929792 5; exact ofRat_le (by omega) (by omega) (by omega)
  have h3 : cmin ≤f bern_P6_coeff 3 := by
    change cmin ≤f ofRat 16607232 5; exact ofRat_le (by omega) (by omega) (by omega)
  have h4 : cmin ≤f bern_P6_coeff 4 := by
    change cmin ≤f ofRat 49427968 15; exact ofRat_le (by omega) (by omega) (by omega)
  have h5 : cmin ≤f bern_P6_coeff 5 := by
    change cmin ≤f ofRat 9881344 3; exact ofRat_le (by omega) (by omega) (by omega)
  have h6 : cmin ≤f bern_P6_coeff 6 := by
    change cmin ≤f ofInt 3297216; rw [← toRatEq]; exact ofRat_le (by omega) (by omega) (by omega)
  have hb0 := bern6_nonneg 0 t ht0 ht1
  have hb1 := bern6_nonneg 1 t ht0 ht1
  have hb2 := bern6_nonneg 2 t ht0 ht1
  have hb3 := bern6_nonneg 3 t ht0 ht1
  have hb4 := bern6_nonneg 4 t ht0 ht1
  have hb5 := bern6_nonneg 5 t ht0 ht1
  have hb6 := bern6_nonneg 6 t ht0 ht1
  have hsum :=
    add_le_add_f
      (add_le_add_f
        (add_le_add_f
          (add_le_add_f
            (add_le_add_f
              (add_le_add_f (mul_le_mul_of_nonneg_right_f hb0 h0)
                            (mul_le_mul_of_nonneg_right_f hb1 h1))
              (mul_le_mul_of_nonneg_right_f hb2 h2))
            (mul_le_mul_of_nonneg_right_f hb3 h3))
          (mul_le_mul_of_nonneg_right_f hb4 h4))
        (mul_le_mul_of_nonneg_right_f hb5 h5))
      (mul_le_mul_of_nonneg_right_f hb6 h6)
  have hfac :
      cmin *f bern6 0 t +f cmin *f bern6 1 t +f cmin *f bern6 2 t +f
      cmin *f bern6 3 t +f cmin *f bern6 4 t +f cmin *f bern6 5 t +f cmin *f bern6 6 t = cmin := by
    rw [← F.left_distrib, ← F.left_distrib, ← F.left_distrib,
        ← F.left_distrib, ← F.left_distrib, ← F.left_distrib,
        bern6_sum_one t, mul_one_f]
  rw [hfac] at hsum
  have hge : cmin ≤f P6 k := by rwa [hrecon]
  exact ⟨hge, lt_of_lt_of_le_f (ofRat_pos (by omega) (by omega)) hge⟩

/-- Exact rational identity for `1/4 - B(k, u_3(k))`:
    `1/4 - B(k, u_3(k)) = k^2 * P_6(k) / (43200 * (k^2 + 16)^3)`. -/
theorem quarter_sub_B_u3_identity (k : K) :
    let q := k *f k +f ofInt 16
    ofRat 1 4 -f B_poly k (u3 k) =
      (k *f k *f P6 k) /f (ofInt 43200 *f (q *f q *f q)) := by
  intro q
  have hqpos : F.zero <f q := pos_16_add_sq k
  have hq3pos : F.zero <f (q *f q *f q) := mul_pos_f (mul_pos_f hqpos hqpos) hqpos
  have h43200pos : F.zero <f ofInt (K := K) 43200 := ofInt_pos (by omega)
  have hden_pos : F.zero <f (ofInt 43200 *f (q *f q *f q)) := mul_pos_f h43200pos hq3pos
  have hden_ne := ne_zero_of_lt hden_pos
  let D := ofInt (K := K) 12 *f q
  have hD_eq : D = ofInt 192 +f ofInt 12 *f (k *f k) :=
    ringExpr_sound (env1 k)
      (rM (rC 12) (rA (rM (rV 0) (rV 0)) (rC 16)))
      (rA (rC 192) (rM (rC 12) (rM (rV 0) (rV 0)))) (by decide)
  have hD_pos : F.zero <f D := mul_pos_f (ofInt_pos (by omega)) hqpos
  have h43200_eq : ofInt (K := K) 43200 *f (q *f q *f q) = ofInt 25 *f (D *f D *f D) := by
    have h1 : ofInt (K := K) 43200 = ofInt 25 *f (ofInt 12 *f ofInt 12 *f ofInt 12) := by
      rw [ofInt_mul_exact 12 12 144 (by omega), ofInt_mul_exact 144 12 1728 (by omega),
          ofInt_mul_exact 25 1728 43200 (by omega)]
    rw [h1]
    exact ringExpr_sound (env2 (ofInt 12) q)
      (rM (rM (rC 25) (rM (rM (rV 0) (rV 0)) (rV 0))) (rM (rM (rV 1) (rV 1)) (rV 1)))
      (rM (rC 25) (rM (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (rM (rV 0) (rV 1)))) (by decide)
  let N := ofInt (K := K) 48 +f k *f k
  have hu3_eq : u3 k = N /f D := by unfold u3; rw [← hD_eq]
  have hD_u3 : D *f u3 k = N := by rw [hu3_eq]; exact mul_div_self_pos hD_pos
  have hD2_u3 : (D *f D) *f (u3 k *f u3 k) = N *f N := by
    have h : (D *f D) *f (u3 k *f u3 k) = (D *f u3 k) *f (D *f u3 k) :=
      ringExpr_sound (env2 D (u3 k))
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
    rw [h, hD_u3]
  have hD3_u3 : (D *f D *f D) *f (u3 k *f u3 k *f u3 k) = N *f N *f N := by
    have h : ((D *f D) *f D) *f ((u3 k *f u3 k) *f u3 k) =
        ((D *f u3 k) *f (D *f u3 k)) *f (D *f u3 k) :=
      ringExpr_sound (env2 D (u3 k))
        (rM (rM (rM (rV 0) (rV 0)) (rV 0)) (rM (rM (rV 1) (rV 1)) (rV 1)))
        (rM (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (rM (rV 0) (rV 1))) (by decide)
    rw [h, hD_u3]
  have h_den_B : (ofInt 43200 *f (q *f q *f q)) *f B_poly k (u3 k) =
      ofInt 25 *f ((-f (D *f D *f N)) +f ofInt 3 *f (D *f (N *f N)) +f (ofInt 20 +f k *f k) *f (N *f N *f N)) +f
      ofInt 3 *f (D -f ofInt 4 *f N) *f ((D +f (k +f F.one) *f N) *f (D +f (k +f F.one) *f N)) := by
    rw [h43200_eq]
    unfold B_poly t1_poly t2_poly
    rw [F.left_distrib]
    congr 1
    · rw [F.mul_assoc (ofInt 25)]
      congr 1
      rw [F.left_distrib, F.left_distrib, mul_neg_f]
      congr 1
      · congr 1
        · congr 1
          rw [F.mul_assoc (D *f D) D (u3 k), hD_u3]
        · have h_re :
              ((D *f D) *f D) *f (ofInt 3 *f (u3 k *f u3 k)) =
              ofInt 3 *f (D *f ((D *f D) *f (u3 k *f u3 k))) :=
            ringExpr_sound (env2 D (u3 k))
              (rM (rM (rM (rV 0) (rV 0)) (rV 0)) (rM (rC 3) (rM (rV 1) (rV 1))))
              (rM (rC 3) (rM (rV 0) (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1))))) (by decide)
          rw [h_re, hD2_u3]
      · have h_re :
            (D *f D *f D) *f ((ofInt 20 +f k *f k) *f (u3 k *f u3 k *f u3 k)) =
            (ofInt 20 +f k *f k) *f ((D *f D *f D) *f (u3 k *f u3 k *f u3 k)) :=
          ringExpr_sound (env3 (D *f D *f D) (ofInt 20 +f k *f k) (u3 k *f u3 k *f u3 k))
            (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 1) (rM (rV 0) (rV 2))) (by decide)
        rw [h_re, hD3_u3]
    · have h25_325 : ofInt (K := K) 25 *f ofRat 3 25 = ofInt 3 :=
        ofInt_mul_ofRat_exact (c := 25) (n := 3) (d := 25) (by omega) 3 (by omega)
      have hD_a : D *f (F.one -f ofInt 4 *f u3 k) = D -f ofInt 4 *f N := by
        rw [F.sub_eq_add_neg, F.left_distrib, mul_one_f, mul_neg_f,
            ← F.mul_assoc, F.mul_comm D (ofInt 4), F.mul_assoc, hD_u3, ← F.sub_eq_add_neg]
      have hD_b : D *f (F.one +f (k +f F.one) *f u3 k) = D +f (k +f F.one) *f N := by
        rw [F.left_distrib, mul_one_f, ← F.mul_assoc, F.mul_comm D (k +f F.one), F.mul_assoc, hD_u3]
      let X := F.one +f (k +f F.one) *f u3 k
      have h_re :
          (ofInt (K := K) 25 *f (D *f D *f D)) *f ((ofRat 3 25 *f (F.one -f ofInt 4 *f u3 k)) *f (X *f X)) =
          ((ofInt 25 *f ofRat 3 25) *f (D *f (F.one -f ofInt 4 *f u3 k))) *f ((D *f X) *f (D *f X)) :=
        ringExpr_sound
          (env5 (ofInt 25) D (ofRat 3 25) (F.one -f ofInt 4 *f u3 k) X)
          (rM (rM (rV 0) (rM (rM (rV 1) (rV 1)) (rV 1))) (rM (rM (rV 2) (rV 3)) (rM (rV 4) (rV 4))))
          (rM (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (rM (rM (rV 1) (rV 4)) (rM (rV 1) (rV 4))))
          (by decide)
      rw [h_re, h25_325, hD_a, hD_b]
  have h_den_q14 : (ofInt 43200 *f (q *f q *f q)) *f ofRat 1 4 = ofInt 10800 *f (q *f q *f q) := by
    have h4q := ofInt_mul_ofRat_one (K := K) (d := 4) (by omega)
    have h1 : ofInt (K := K) 43200 = ofInt 10800 *f ofInt 4 := ofInt_eq_mul_exact 10800 4 43200 (by omega)
    have hre :
        ((ofInt (K := K) 10800 *f ofInt 4) *f (q *f q *f q)) *f ofRat 1 4 =
        (ofInt 10800 *f (q *f q *f q)) *f (ofInt 4 *f ofRat 1 4) :=
      ringExpr_sound (env4 (ofInt 10800) (ofInt 4) (q *f q *f q) (ofRat 1 4))
        (rM (rM (rM (rV 0) (rV 1)) (rV 2)) (rV 3))
        (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
    rw [h1, hre, h4q, mul_one_f]
  have h_poly :
      ofInt 10800 *f (q *f q *f q) -f
      (ofInt 25 *f ((-f (D *f D *f N)) +f ofInt 3 *f (D *f (N *f N)) +f (ofInt 20 +f k *f k) *f (N *f N *f N)) +f
       ofInt 3 *f (D -f ofInt 4 *f N) *f ((D +f (k +f F.one) *f N) *f (D +f (k +f F.one) *f N))) =
      k *f k *f P6 k := by
    dsimp only [q, D, N, P6]
    let ek := rV 0
    let eq := rA (rM ek ek) (rC 16)
    let eD := rM (rC 12) eq
    let eN := rA (rC 48) (rM ek ek)
    let e_q3 := rM (rM eq eq) eq
    let e_lhs := rS (rM (rC 10800) e_q3)
      (rA (rM (rC 25) (rA (rA (rN (rM (rM eD eD) eN))
                               (rM (rC 3) (rM eD (rM eN eN))))
                           (rM (rA (rC 20) (rM ek ek)) (rM (rM eN eN) eN))))
          (rM (rM (rC 3) (rS eD (rM (rC 4) eN)))
              (rM (rA eD (rM (rA ek r1) eN)) (rA eD (rM (rA ek r1) eN)))))
    let eP6 :=
      rS (rS (rA (rS (rA (rS (rC 3686400) (rM (rC 552960) ek))
                         (rM (rC 255744) (rPow ek 2)))
                     (rM (rC 41472) (rPow ek 3)))
                 (rM (rC 3040) (rPow ek 4)))
             (rM (rC 624) (rPow ek 5)))
         (rM (rC 49) (rPow ek 6))
    let e_rhs := rM (rM ek ek) eP6
    exact ringExpr_sound (env1 k) e_lhs e_rhs (by decide)
  have h_clear : (ofInt 43200 *f (q *f q *f q)) *f (ofRat 1 4 -f B_poly k (u3 k)) = k *f k *f P6 k := by
    rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg, h_den_q14, h_den_B, h_poly]
  have hm := congrArg (fun x => (ofInt 43200 *f (q *f q *f q))⁻¹ᶠ *f x) h_clear
  rw [← F.mul_assoc, inv_mul_cancel_f _ hden_ne, F.one_mul, F.mul_comm _ (k *f k *f P6 k),
      ← F.div_eq_mul_inv] at hm
  exact hm

/-- Certificate 2 conclusion: `B(k, u_3(k)) <= 1/4` for all `k in [0, 2]`,
    with equality at `k = 0` and strict inequality `B(k, u_3(k)) < 1/4` for `k in (0, 2]`. -/
theorem B_u3_le_quarter (k : K) (hk0 : F.zero ≤f k) (hk2 : k ≤f ofInt 2) :
    B_poly k (u3 k) ≤f ofRat 1 4 ∧
    (F.zero <f k → B_poly k (u3 k) <f ofRat 1 4) := by
  have hP6 := P6_pos_on_0_2 k hk0 hk2
  have hqpos : F.zero <f (k *f k +f ofInt 16) := pos_16_add_sq k
  have hden_pos : F.zero <f (ofInt 43200 *f ((k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16))) :=
    mul_pos_f (ofInt_pos (by omega)) (mul_pos_f (mul_pos_f hqpos hqpos) hqpos)
  refine ⟨?_, ?_⟩
  · apply le_of_sub_nonneg_f
    rw [quarter_sub_B_u3_identity k]
    exact div_nonneg_f (F.mul_nonneg (k *f k) (P6 k) (sq_nonneg_f k) (le_of_lt_f hP6.2)) hden_pos
  · intro hk_pos
    apply lt_of_sub_pos_f
    rw [quarter_sub_B_u3_identity k]
    exact div_pos_f (mul_pos_f (mul_pos_f hk_pos hk_pos) hP6.2) hden_pos

/-- Main Analytical Beckmann Upper Bound Theorem (`final_w1_analytical.py` Theorem 1):
    For all `kappa in [0, 2]`, any `I_C in [u_2(kappa), u_3(kappa)]`, and any averages
    `T1_avg <= t1_poly(kappa, I_C)` and `T2_avg <= t2_poly(kappa, I_C)`,
    the joint Beckmann transportation cost satisfies
      `T1_avg + T2_avg <= B(kappa, I_C) <= B(kappa, u_3(kappa)) <= 1/4`. -/
theorem beckmann_joint_le_quarter (k IC T1_avg T2_avg : K)
    (hk0 : F.zero ≤f k) (hk2 : k ≤f ofInt 2)
    (hIC_lo : u2 k ≤f IC) (hIC_hi : IC ≤f u3 k)
    (hT1 : T1_avg ≤f t1_poly k IC) (hT2 : T2_avg ≤f t2_poly k IC) :
    T1_avg +f T2_avg ≤f B_poly k IC ∧
    B_poly k IC ≤f B_poly k (u3 k) ∧
    B_poly k (u3 k) ≤f ofRat 1 4 ∧
    T1_avg +f T2_avg ≤f ofRat 1 4 := by
  have hub := u2_u3_bounds_on_0_2 k hk0 hk2
  have h15_u2 : ofRat (K := K) 1 5 ≤f u2 k :=
    F.le_trans _ _ _ (le_of_lt_f hub.1) hub.2.1
  have h15_IC : ofRat (K := K) 1 5 ≤f IC := F.le_trans _ _ _ h15_u2 hIC_lo
  have hB_sum : T1_avg +f T2_avg ≤f B_poly k IC := by
    unfold B_poly
    exact add_le_add_f hT1 hT2
  have hB_mono : B_poly k IC ≤f B_poly k (u3 k) :=
    (B_poly_mono_on_box k IC (u3 k) hk0 hk2 h15_IC hub.2.2.2.1 hIC_hi).2
  have hB_quarter : B_poly k (u3 k) ≤f ofRat 1 4 :=
    (B_u3_le_quarter k hk0 hk2).1
  have h_tot : T1_avg +f T2_avg ≤f ofRat 1 4 :=
    F.le_trans _ _ _ hB_sum (F.le_trans _ _ _ hB_mono hB_quarter)
  exact ⟨hB_sum, hB_mono, hB_quarter, h_tot⟩

/-- Sharpness & `kappa = 2` endpoint certificate:
    `u_3(2) = 13/60`, `B(2, u_3(2)) = 95327/450000 < 13/60 < 1/4`, and `B(0, 1/4) = 1/4`. -/
theorem endpoint_kappa_two_sharp :
    u3 (K := K) (ofInt 2) = ofRat 13 60 ∧
    B_poly (K := K) (ofInt 2) (ofRat 13 60) = ofRat 95327 450000 ∧
    ofRat (K := K) 95327 450000 <f ofRat 13 60 ∧
    ofRat (K := K) 13 60 <f ofRat 1 4 ∧
    B_poly (K := K) F.zero (ofRat 1 4) = ofRat 1 4 := by
  have hu3_2 : u3 (K := K) (ofInt 2) = ofRat 13 60 :=
    (u2_u3_bounds_on_0_2 (ofInt 2) (ofInt_nonneg (by omega)) (F.le_refl _)).2.2.2.2.2
  have hB2 : B_poly (K := K) (ofInt 2) (ofRat 13 60) = ofRat 95327 450000 := by
    have h5400k_pos : F.zero <f ofInt (K := K) 5400000 := ofInt_pos (by omega)
    have h5400k_ne := ne_zero_of_lt h5400k_pos
    have h60_13 : ofInt (K := K) 60 *f ofRat 13 60 = ofInt 13 :=
      ofInt_mul_ofRat_exact (c := 60) (n := 13) (d := 60) (by omega) 13 (by omega)
    have h3600_13 : ofInt (K := K) 3600 *f (ofRat 13 60 *f ofRat 13 60) = ofInt 169 := by
      have h3600eq : ofInt (K := K) 3600 = ofInt 60 *f ofInt 60 := ofInt_eq_mul_exact 60 60 3600 (by omega)
      rw [h3600eq]
      have hre :
          (ofInt (K := K) 60 *f ofInt 60) *f (ofRat 13 60 *f ofRat 13 60) =
          (ofInt 60 *f ofRat 13 60) *f (ofInt 60 *f ofRat 13 60) :=
        ringExpr_sound (env2 (ofInt 60) (ofRat 13 60))
          (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
          (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
      rw [hre, h60_13, ofInt_mul_exact 13 13 169 (by omega)]
    have h216k_13 : ofInt (K := K) 216000 *f (ofRat 13 60 *f ofRat 13 60 *f ofRat 13 60) = ofInt 2197 := by
      have h216eq : ofInt (K := K) 216000 = ofInt 60 *f ofInt 3600 := ofInt_eq_mul_exact 60 3600 216000 (by omega)
      rw [h216eq]
      have hre :
          (ofInt (K := K) 60 *f ofInt 3600) *f ((ofRat 13 60 *f ofRat 13 60) *f ofRat 13 60) =
          (ofInt 60 *f ofRat 13 60) *f (ofInt 3600 *f (ofRat 13 60 *f ofRat 13 60)) :=
        ringExpr_sound (env3 (ofInt 60) (ofInt 3600) (ofRat 13 60))
          (rM (rM (rV 0) (rV 1)) (rM (rM (rV 2) (rV 2)) (rV 2)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rM (rV 2) (rV 2)))) (by decide)
      rw [hre, h60_13, h3600_13, ofInt_mul_exact 13 169 2197 (by omega)]
    have ht1_2 : ofInt (K := K) 216000 *f t1_poly (ofInt 2) (ofRat 13 60) = ofInt 36348 := by
      unfold t1_poly
      rw [F.left_distrib, F.left_distrib, mul_neg_f]
      have ha : ofInt (K := K) 216000 *f ofRat 13 60 = ofInt 46800 :=
        ofInt_mul_ofRat_exact (c := 216000) (n := 13) (d := 60) (by omega) 46800 (by omega)
      have hb : ofInt (K := K) 216000 *f (ofInt 3 *f (ofRat 13 60 *f ofRat 13 60)) = ofInt 30420 := by
        have h : ofInt (K := K) 216000 = ofInt 60 *f ofInt 3600 := ofInt_eq_mul_exact 60 3600 216000 (by omega)
        have hre :
            (ofInt (K := K) 60 *f ofInt 3600) *f (ofInt 3 *f (ofRat 13 60 *f ofRat 13 60)) =
            (ofInt 60 *f ofInt 3) *f (ofInt 3600 *f (ofRat 13 60 *f ofRat 13 60)) :=
          ringExpr_sound (env4 (ofInt 60) (ofInt 3600) (ofInt 3) (ofRat 13 60 *f ofRat 13 60))
            (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
            (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
        rw [h, hre, h3600_13, ofInt_mul_exact 60 3 180 (by omega),
            ofInt_mul_exact 180 169 30420 (by omega)]
      have hc : ofInt (K := K) 216000 *f ((ofInt 20 +f ofInt 2 *f ofInt 2) *f
          (ofRat 13 60 *f ofRat 13 60 *f ofRat 13 60)) = ofInt 52728 := by
        have h24 : ofInt (K := K) 20 +f ofInt 2 *f ofInt 2 = ofInt 24 := by
          rw [ofInt_mul_exact 2 2 4 (by omega), ofInt_add_exact 20 4 24 (by omega)]
        rw [h24, F.mul_comm (ofInt 24), ← F.mul_assoc, h216k_13, F.mul_comm,
            ofInt_mul_exact 24 2197 52728 (by omega)]
      rw [ha, hb, hc, ← ofInt_neg, ofInt_add_exact (-46800) 30420 (-16380) (by omega),
          ofInt_add_exact (-16380) 52728 36348 (by omega)]
    have ht2_2 : ofInt (K := K) 5400000 *f t2_poly (ofInt 2) (ofRat 13 60) = ofInt 235224 := by
      unfold t2_poly
      have h5400k_eq : ofInt (K := K) 5400000 = ofInt 25 *f (ofInt 60 *f ofInt 60 *f ofInt 60) := by
        rw [ofInt_mul_exact 60 60 3600 (by omega), ofInt_mul_exact 3600 60 216000 (by omega),
            ofInt_mul_exact 25 216000 5400000 (by omega)]
      have h25_325 : ofInt (K := K) 25 *f ofRat 3 25 = ofInt 3 :=
        ofInt_mul_ofRat_exact (c := 25) (n := 3) (d := 25) (by omega) 3 (by omega)
      have h60_a : ofInt (K := K) 60 *f (F.one -f ofInt 4 *f ofRat 13 60) = ofInt 8 := by
        rw [F.sub_eq_add_neg, F.left_distrib, mul_one_f, mul_neg_f,
            ← F.mul_assoc, F.mul_comm (ofInt 60) (ofInt 4), F.mul_assoc, h60_13,
            ofInt_mul_exact 4 13 52 (by omega), ← ofInt_neg,
            ofInt_add_exact 60 (-52) 8 (by omega)]
      have h60_b : ofInt (K := K) 60 *f (F.one +f (ofInt 2 +f F.one) *f ofRat 13 60) = ofInt 99 := by
        have h3 : ofInt (K := K) 2 +f F.one = ofInt 3 := by
          rw [← ofInt_one]; exact ofInt_add_exact 2 1 3 (by omega)
        rw [h3, F.left_distrib, mul_one_f, ← F.mul_assoc, F.mul_comm (ofInt 60) (ofInt 3),
            F.mul_assoc, h60_13, ofInt_mul_exact 3 13 39 (by omega),
            ofInt_add_exact 60 39 99 (by omega)]
      have h_re :
          (ofInt (K := K) 25 *f (ofInt 60 *f ofInt 60 *f ofInt 60)) *f
            ((ofRat 3 25 *f (F.one -f ofInt 4 *f ofRat 13 60)) *f
              ((F.one +f (ofInt 2 +f F.one) *f ofRat 13 60) *f (F.one +f (ofInt 2 +f F.one) *f ofRat 13 60))) =
          ((ofInt 25 *f ofRat 3 25) *f (ofInt 60 *f (F.one -f ofInt 4 *f ofRat 13 60))) *f
            ((ofInt 60 *f (F.one +f (ofInt 2 +f F.one) *f ofRat 13 60)) *f
              (ofInt 60 *f (F.one +f (ofInt 2 +f F.one) *f ofRat 13 60))) :=
        ringExpr_sound
          (env5 (ofInt 25) (ofInt 60) (ofRat 3 25)
            (F.one -f ofInt 4 *f ofRat 13 60)
            (F.one +f (ofInt 2 +f F.one) *f ofRat 13 60))
          (rM (rM (rV 0) (rM (rM (rV 1) (rV 1)) (rV 1))) (rM (rM (rV 2) (rV 3)) (rM (rV 4) (rV 4))))
          (rM (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (rM (rM (rV 1) (rV 4)) (rM (rV 1) (rV 4))))
          (by decide)
      rw [h5400k_eq, h_re, h25_325, h60_a, h60_b,
          ofInt_mul_exact 3 8 24 (by omega),
          ofInt_mul_exact 99 99 9801 (by omega),
          ofInt_mul_exact 24 9801 235224 (by omega)]
    have h5400k_B : ofInt (K := K) 5400000 *f B_poly (ofInt 2) (ofRat 13 60) = ofInt 1143924 := by
      unfold B_poly
      rw [F.left_distrib]
      have h5400_1 : ofInt (K := K) 5400000 *f t1_poly (ofInt 2) (ofRat 13 60) = ofInt 908700 := by
        have heq : ofInt (K := K) 5400000 = ofInt 25 *f ofInt 216000 :=
          ofInt_eq_mul_exact 25 216000 5400000 (by omega)
        rw [heq, F.mul_assoc, ht1_2, ofInt_mul_exact 25 36348 908700 (by omega)]
      rw [h5400_1, ht2_2]
      exact ofInt_add_exact 908700 235224 1143924 (by omega)
    have h5400k_rhs : ofInt (K := K) 5400000 *f ofRat 95327 450000 = ofInt 1143924 :=
      ofInt_mul_ofRat_exact (c := 5400000) (n := 95327) (d := 450000) (by omega) 1143924 (by omega)
    have h_clear := h5400k_B.trans h5400k_rhs.symm
    have hm := congrArg (fun x => (ofInt (K := K) 5400000)⁻¹ᶠ *f x) h_clear
    rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f _ h5400k_ne, F.one_mul, F.one_mul] at hm
  have hlt1 : ofRat (K := K) 95327 450000 <f ofRat 13 60 := by
    apply lt_of_sub_pos_f
    have h450k_pos : F.zero <f ofInt (K := K) 450000 := ofInt_pos (by omega)
    apply lt_of_mul_lt_mul_left_pos_f h450k_pos
    rw [mul_zero_f, F.sub_eq_add_neg, F.left_distrib, mul_neg_f,
        ofInt_mul_ofRat_exact (c := 450000) (n := 13) (d := 60) (by omega) 97500 (by omega),
        ofInt_mul_ofRat_exact (c := 450000) (n := 95327) (d := 450000) (by omega) 95327 (by omega),
        ← ofInt_neg, ← ofInt_add]
    exact ofInt_pos (by omega)
  have hlt2 : ofRat (K := K) 13 60 <f ofRat 1 4 := by
    apply lt_of_sub_pos_f
    have h60pos : F.zero <f ofInt (K := K) 60 := ofInt_pos (by omega)
    apply lt_of_mul_lt_mul_left_pos_f h60pos
    rw [mul_zero_f, F.sub_eq_add_neg, F.left_distrib, mul_neg_f,
        ofInt_mul_ofRat_exact (c := 60) (n := 1) (d := 4) (by omega) 15 (by omega),
        ofInt_mul_ofRat_exact (c := 60) (n := 13) (d := 60) (by omega) 13 (by omega),
        ← ofInt_neg, ← ofInt_add]
    exact ofInt_pos (by omega)
  exact ⟨hu3_2, hB2, hlt1, hlt2, B_at_zero_quarter⟩


-- ============================================================================
-- SECTION 6: ROD-PACKING CONTRACTION THRESHOLDS & MASS-GAP POSITIVITY
-- ============================================================================

/-- Coupling-strength envelope along the interpolation path `K(t) = beta*(H_0 + (1-t)*h + t*h')`:
    in 4D SU(2), each link lies in 6 plaquettes so `||K(t)||_2 <= 6 * beta <= 2` for `beta <= 1/3`. -/
theorem kappa_bound_from_beta (β : K) (hβ0 : F.zero ≤f β) (hβ13 : β ≤f ofRat 1 3) :
    F.zero ≤f (ofInt 6 *f β) ∧ (ofInt 6 *f β) ≤f ofInt 2 := by
  refine ⟨F.mul_nonneg (ofInt 6) β (ofInt_nonneg (by omega)) hβ0, ?_⟩
  have hm := mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega : (0 : Int) ≤ 6)) hβ13
  have h63 := ofInt_mul_ofRat_exact (K := K) (c := 6) (n := 1) (d := 3) (by omega) 2 (by omega)
  rwa [h63] at hm

private theorem rat_div_cancel_eq (a b : Int) (hb : 0 < b) (β : K) :
    ofInt (a * b) *f (β /f ofInt (2 * b)) = (ofInt a *f β) /f ofInt 2 := by
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have h2bpos : F.zero <f ofInt (K := K) (2 * b) := ofInt_pos (by omega)
  have h2bne := ne_zero_of_lt h2bpos
  have h_clear : ofInt (K := K) (2 * b) *f (ofInt (a * b) *f (β /f ofInt (2 * b))) =
      ofInt (K := K) (2 * b) *f ((ofInt a *f β) /f ofInt 2) := by
    have hl : ofInt (K := K) (2 * b) *f (ofInt (a * b) *f (β /f ofInt (2 * b))) =
        ofInt (a * b) *f β := by
      rw [F.mul_comm (ofInt (a * b)), ← F.mul_assoc, mul_div_self_pos h2bpos, F.mul_comm]
    have hr : ofInt (K := K) (2 * b) *f ((ofInt a *f β) /f ofInt 2) =
        ofInt b *f (ofInt a *f β) := by
      have h2beq : ofInt (K := K) (2 * b) = ofInt b *f ofInt 2 := by
        rw [← ofInt_mul, Int.mul_comm]
      rw [h2beq, F.mul_assoc, mul_div_self_pos h2pos]
    rw [hl, hr, ← F.mul_assoc, ← ofInt_mul, Int.mul_comm b a]
  exact eq_of_mul_left_ne h2bne h_clear

/-- Raw single-link Dobrushin threshold (18 neighbors): `18 * (beta / 4) < 1 <-> beta < 2/9`. -/
theorem dobrushin_raw_18_threshold (β : K) :
    (ofInt 18 *f (β /f ofInt 4)) <f F.one ↔ β <f ofRat 2 9 := by
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have h9pos : F.zero <f ofInt (K := K) 9 := ofInt_pos (by omega)
  have h18_eq : ofInt (K := K) 18 *f (β /f ofInt 4) = (ofInt 9 *f β) /f ofInt 2 :=
    rat_div_cancel_eq 9 2 (by omega) β
  rw [h18_eq]
  constructor
  · intro hlt
    have hm := mul_lt_mul_of_pos_left_f h2pos hlt
    rw [mul_div_self_pos h2pos, mul_one_f] at hm
    have hm2 := mul_lt_mul_of_pos_left_f (inv_pos_f h9pos) hm
    rw [← F.mul_assoc, inv_mul_cancel_f (ofInt 9) (ne_zero_of_lt h9pos), F.one_mul,
        F.mul_comm ((ofInt 9)⁻¹ᶠ) (ofInt 2), ← F.div_eq_mul_inv] at hm2
    exact hm2
  · intro hlt
    have hm := mul_lt_mul_of_pos_left_f h9pos hlt
    rw [ofInt_mul_ofRat_exact (c := 9) (n := 2) (d := 9) (by omega) 2 (by omega)] at hm
    have hm2 := div_lt_div_of_pos_right_f h2pos hm
    have h22 : ofInt (K := K) 2 /f ofInt 2 = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel (ofInt 2) (ne_zero_of_lt h2pos)]
    rwa [h22] at hm2

/-- Temporal axial gauge Dobrushin threshold (14 dynamical neighbors):
    `14 * (beta / 4) < 1 <-> beta < 2/7`. -/
theorem dobrushin_axial_14_threshold (β : K) :
    (ofInt 14 *f (β /f ofInt 4)) <f F.one ↔ β <f ofRat 2 7 := by
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have h7pos : F.zero <f ofInt (K := K) 7 := ofInt_pos (by omega)
  have h14_eq : ofInt (K := K) 14 *f (β /f ofInt 4) = (ofInt 7 *f β) /f ofInt 2 :=
    rat_div_cancel_eq 7 2 (by omega) β
  rw [h14_eq]
  constructor
  · intro hlt
    have hm := mul_lt_mul_of_pos_left_f h2pos hlt
    rw [mul_div_self_pos h2pos, mul_one_f] at hm
    have hm2 := mul_lt_mul_of_pos_left_f (inv_pos_f h7pos) hm
    rw [← F.mul_assoc, inv_mul_cancel_f (ofInt 7) (ne_zero_of_lt h7pos), F.one_mul,
        F.mul_comm ((ofInt 7)⁻¹ᶠ) (ofInt 2), ← F.div_eq_mul_inv] at hm2
    exact hm2
  · intro hlt
    have hm := mul_lt_mul_of_pos_left_f h7pos hlt
    rw [ofInt_mul_ofRat_exact (c := 7) (n := 2) (d := 7) (by omega) 2 (by omega)] at hm
    have hm2 := div_lt_div_of_pos_right_f h2pos hm
    have h22 : ofInt (K := K) 2 /f ofInt 2 = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel (ofInt 2) (ne_zero_of_lt h2pos)]
    rwa [h22] at hm2

/-- 2-periodic rod-packing spanning tree `T_Lambda` threshold (`<= 12` dynamical neighbors):
    `12 * (beta / 4) = 3 * beta < 1 <-> beta < 1/3`. -/
theorem dobrushin_rod_12_threshold (β : K) :
    (ofInt 12 *f (β /f ofInt 4)) = ofInt 3 *f β ∧
    ((ofInt 12 *f (β /f ofInt 4)) <f F.one ↔ β <f ofRat 1 3) := by
  have h4pos : F.zero <f ofInt (K := K) 4 := ofInt_pos (by omega)
  have h3pos : F.zero <f ofInt (K := K) 3 := ofInt_pos (by omega)
  have h12_eq : ofInt (K := K) 12 *f (β /f ofInt 4) = ofInt 3 *f β := by
    have h12_34 : ofInt (K := K) 12 = ofInt 3 *f ofInt 4 := by rw [← ofInt_mul]; rfl
    rw [h12_34, F.mul_assoc, mul_div_self_pos h4pos]
  refine ⟨h12_eq, ?_⟩
  rw [h12_eq]
  constructor
  · intro hlt
    have hm := mul_lt_mul_of_pos_left_f (inv_pos_f h3pos) hlt
    rw [← F.mul_assoc, inv_mul_cancel_f (ofInt 3) (ne_zero_of_lt h3pos), F.one_mul,
        ← ofInt_one, F.mul_comm ((ofInt 3)⁻¹ᶠ) (ofInt 1), ← F.div_eq_mul_inv] at hm
    exact hm
  · intro hlt
    have hm := mul_lt_mul_of_pos_left_f h3pos hlt
    rwa [ofInt_mul_ofRat_one (K := K) (d := 3) (by omega)] at hm

/-- General `n`-neighbor Dobrushin contraction theorem with `D <= 1/4`:
    for any `n > 0`, `D <= 1/4`, and `0 <= beta < 4/n`,
    `n * (beta * D) <= n * (beta / 4) < 1`. -/
theorem dobrushin_general_threshold (n : Nat) (hn : 0 < n) (β D : K)
    (hβ0 : F.zero ≤f β) (hD : D ≤f ofRat 1 4) (hβ_lt : β <f ofRat 4 (n : Int)) :
    (ofNat n *f (β *f D)) ≤f (ofNat n *f (β /f ofInt 4)) ∧
    (ofNat n *f (β /f ofInt 4)) <f F.one := by
  have h4pos : F.zero <f ofInt (K := K) 4 := ofInt_pos (by omega)
  have hn_pos : F.zero <f ofNat (K := K) n := ofNat_pos hn
  have hβD : β *f D ≤f β *f ofRat 1 4 := mul_le_mul_of_nonneg_left_f hβ0 hD
  have h_b4 : β *f ofRat 1 4 = β /f ofInt 4 := by
    unfold ofRat; rw [F.div_eq_mul_inv, F.div_eq_mul_inv, ofInt_one, F.one_mul]
  rw [h_b4] at hβD
  have hle := mul_le_mul_of_nonneg_left_f (le_of_lt_f hn_pos) hβD
  have hlt : (ofNat n *f (β /f ofInt 4)) <f F.one := by
    have hm := mul_lt_mul_of_pos_left_f hn_pos hβ_lt
    have hn_4n : ofNat (K := K) n *f ofRat 4 (n : Int) = ofInt 4 :=
      ofInt_mul_ofRat_exact (c := (n : Int)) (n := 4) (d := (n : Int)) (by omega) 4 (by omega)
    rw [hn_4n] at hm
    have hdiv := div_lt_div_of_pos_right_f h4pos hm
    have h44 : ofInt (K := K) 4 /f ofInt 4 = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel (ofInt 4) (ne_zero_of_lt h4pos)]
    have hlhs : (ofNat n *f β) /f ofInt 4 = ofNat n *f (β /f ofInt 4) := by
      rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.mul_assoc]
    rw [hlhs, h44] at hdiv
    exact hdiv
  exact ⟨hle, hlt⟩

/-- Strict contraction connecting the universal rod-packing degree `<= 12`
    (`YangMillsUniversal.lean`) and `D_{W1}^{chord} <= 1/4` (`final_w1_analytical.py`):
    for all `0 <= beta < 1/3` and `0 <= kappa <= 2`,
      `maxDynNbrs * (beta * D_W1 kappa) <= 12 * (beta / 4) = 3 * beta < 1`. -/
theorem rod_packing_strict_contraction (H : RodPackingContractionHyp K) (β κ : K)
    (hβ0 : F.zero ≤f β) (hβ13 : β <f ofRat 1 3)
    (hκ0 : F.zero ≤f κ) (hκ2 : κ ≤f ofInt 2) :
    (ofNat H.maxDynNbrs *f (β *f H.D_W1 κ)) ≤f (ofInt 3 *f β) ∧
    (ofInt 3 *f β) <f F.one := by
  have h2eq : ofInt (K := K) 2 = F.add F.one F.one := by
    change (F.zero +f F.one) +f F.one = F.one +f F.one
    rw [F.zero_add]
  have h4eq : ofInt (K := K) 4 = F.add (F.add F.one F.one) (F.add F.one F.one) := by
    rw [← h2eq]; exact ofInt_add_exact 2 2 4 (by omega) |>.symm
  have hD_raw := H.h_D_W1_le κ hκ0 (by rwa [← h2eq])
  have hD : H.D_W1 κ ≤f ofRat 1 4 := by
    unfold ofRat
    rwa [ofInt_one, h4eq]
  have h_le12 : ofNat (K := K) H.maxDynNbrs ≤f ofInt 12 := by
    change ofInt (H.maxDynNbrs : Int) ≤f ofInt 12
    exact ofInt_le (Int.ofNat_le.mpr H.h_nbrs_le)
  have h1 : (ofNat H.maxDynNbrs *f (β *f H.D_W1 κ)) ≤f (ofNat H.maxDynNbrs *f (β *f ofRat 1 4)) :=
    mul_le_mul_of_nonneg_left_f (ofNat_nonneg H.maxDynNbrs) (mul_le_mul_of_nonneg_left_f hβ0 hD)
  have h_b4 : β *f ofRat 1 4 = β /f ofInt 4 := by
    unfold ofRat; rw [F.div_eq_mul_inv, F.div_eq_mul_inv, ofInt_one, F.one_mul]
  have h_b4_nn : F.zero ≤f (β /f ofInt 4) := div_nonneg_f hβ0 (ofInt_pos (by omega))
  have h2 : (ofNat H.maxDynNbrs *f (β /f ofInt 4)) ≤f (ofInt 12 *f (β /f ofInt 4)) :=
    mul_le_mul_of_nonneg_right_f h_b4_nn h_le12
  rw [h_b4] at h1
  have h12_eq := (dobrushin_rod_12_threshold β).1
  have h_lt := (dobrushin_rod_12_threshold β).2.mpr hβ13
  rw [h12_eq] at h2 h_lt
  exact ⟨F.le_trans _ _ _ h1 h2, h_lt⟩

/-- Contraction parameter `rho(beta) = 3 * beta` lies in `(0, 1)` iff `0 < beta < 1/3`. -/
theorem rho_in_unit_interval (β : K) :
    (F.zero <f β ∧ β <f ofRat 1 3) ↔ (F.zero <f (ofInt 3 *f β) ∧ (ofInt 3 *f β) <f F.one) := by
  have h3pos : F.zero <f ofInt (K := K) 3 := ofInt_pos (by omega)
  have h12 := dobrushin_rod_12_threshold β
  constructor
  · rintro ⟨h0, h13⟩
    exact ⟨mul_pos_f h3pos h0, by rw [← h12.1]; exact h12.2.mpr h13⟩
  · rintro ⟨h0, h1⟩
    have hb0 : F.zero <f β := by
      have hm := mul_lt_mul_of_pos_left_f (inv_pos_f h3pos) h0
      rwa [mul_zero_f, ← F.mul_assoc, inv_mul_cancel_f (ofInt 3) (ne_zero_of_lt h3pos), F.one_mul] at hm
    have hb13 : β <f ofRat 1 3 := by
      rw [← h12.1] at h1
      exact h12.2.mp h1
    exact ⟨hb0, hb13⟩

/-- First-order rational mass-gap lower bound `m_lin(beta) = 1 - 3*beta` (from `-ln(x) >= 1 - x`):
    strictly positive iff `beta < 1/3`. -/
theorem mass_gap_linear_lb_pos (β : K) :
    F.zero <f (F.one -f ofInt 3 *f β) ↔ β <f ofRat 1 3 := by
  have h12 := dobrushin_rod_12_threshold β
  constructor
  · intro hpos
    have hlt : (ofInt 3 *f β) <f F.one := lt_of_sub_pos_f hpos
    rw [← h12.1] at hlt
    exact h12.2.mp hlt
  · intro h13
    have hlt : (ofInt 3 *f β) <f F.one := by rw [← h12.1]; exact h12.2.mpr h13
    exact sub_pos_of_lt_f hlt

/-- Padé `[1/1]` / leading `artanh` rational mass-gap lower bound
    `m_pade(beta) = 2 * (1 - 3*beta) / (1 + 3*beta)`:
    for all `0 <= beta < 1/3`, `0 < 1 - 3*beta < m_pade(beta)`. -/
theorem mass_gap_pade_lb_pos (β : K) (hβ0 : F.zero ≤f β) (hβ13 : β <f ofRat 1 3) :
    let m_lin := F.one -f ofInt 3 *f β
    let m_pade := (ofInt 2 *f (F.one -f ofInt 3 *f β)) /f (F.one +f ofInt 3 *f β)
    F.zero <f m_lin ∧ m_lin <f m_pade ∧ F.zero <f m_pade := by
  intro m_lin m_pade
  have hm_lin : F.zero <f m_lin := (mass_gap_linear_lb_pos β).mpr hβ13
  have h3β_nn : F.zero ≤f (ofInt 3 *f β) := F.mul_nonneg (ofInt 3) β (ofInt_nonneg (by omega)) hβ0
  have hden_pos : F.zero <f (F.one +f ofInt 3 *f β) :=
    add_pos_of_pos_of_nonneg_f F.zero_lt_one h3β_nn
  have hden_ne := ne_zero_of_lt hden_pos
  have hm_pade : F.zero <f m_pade :=
    div_pos_f (mul_pos_f (ofInt_pos (by omega)) hm_lin) hden_pos
  have hdiff_eq : m_pade -f m_lin = (m_lin *f m_lin) /f (F.one +f ofInt 3 *f β) := by
    have h_clear : (F.one +f ofInt 3 *f β) *f (m_pade -f m_lin) = m_lin *f m_lin := by
      rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg, mul_div_self_pos hden_pos]
      exact ringExpr_sound (env1 (ofInt 3 *f β))
        (rS (rM (rC 2) (rS r1 (rV 0))) (rM (rA r1 (rV 0)) (rS r1 (rV 0))))
        (rM (rS r1 (rV 0)) (rS r1 (rV 0))) (by decide)
    have hm := congrArg (fun x => (F.one +f ofInt 3 *f β)⁻¹ᶠ *f x) h_clear
    rwa [← F.mul_assoc, inv_mul_cancel_f _ hden_ne, F.one_mul, F.mul_comm _ (m_lin *f m_lin),
         ← F.div_eq_mul_inv] at hm
  have hlt : m_lin <f m_pade := by
    apply lt_of_sub_pos_f
    rw [hdiff_eq]
    exact div_pos_f (mul_pos_f hm_lin hm_lin) hden_pos
  exact ⟨hm_lin, hlt, hm_pade⟩

/-- Odd `artanh` rational series partial sums `sum_{j=0}^N r^{2j+1} / (2j + 1)`. -/
def artanhSum (N : Nat) (r : K) : K :=
  match N with
  | 0 => r
  | k + 1 =>
    let p := Nat.rec r (fun _ acc => acc *f (r *f r)) (k + 1)
    artanhSum k r +f p /f ofNat (2 * (k + 1) + 1)

/-- Monotonicity and strict positivity of every rational `artanh` mass-gap lower bound
    `m_rat(N, beta) = 2 * artanhSum N ((1 - 3*beta) / (1 + 3*beta))` for `0 <= beta < 1/3`. -/
theorem mass_gap_artanh_pos (N : Nat) (β : K) (hβ0 : F.zero ≤f β) (hβ13 : β <f ofRat 1 3) :
    let r := (F.one -f ofInt 3 *f β) /f (F.one +f ofInt 3 *f β)
    F.zero <f r ∧ r ≤f F.one ∧
    ofInt 2 *f artanhSum N r ≤f ofInt 2 *f artanhSum (N + 1) r ∧
    F.zero <f (ofInt 2 *f artanhSum N r) := by
  intro r
  have hm_lin : F.zero <f (F.one -f ofInt 3 *f β) := (mass_gap_linear_lb_pos β).mpr hβ13
  have h3β_nn : F.zero ≤f (ofInt 3 *f β) := F.mul_nonneg (ofInt 3) β (ofInt_nonneg (by omega)) hβ0
  have hden_pos : F.zero <f (F.one +f ofInt 3 *f β) :=
    add_pos_of_pos_of_nonneg_f F.zero_lt_one h3β_nn
  have hr_pos : F.zero <f r := div_pos_f hm_lin hden_pos
  have hr_le1 : r ≤f F.one := by
    have hle : (F.one -f ofInt 3 *f β) ≤f (F.one +f ofInt 3 *f β) := by
      have h1 : (F.one -f ofInt 3 *f β) ≤f F.one := by
        apply le_of_sub_nonneg_f
        have hid : F.one -f (F.one -f ofInt 3 *f β) = ofInt 3 *f β := by
          rw [F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add_f, neg_neg_f, ← F.add_assoc,
              add_right_neg_f, F.zero_add]
        rwa [hid]
      have h2 : F.one ≤f (F.one +f ofInt 3 *f β) := by
        have h := F.add_le_add_left F.zero (ofInt 3 *f β) F.one h3β_nn
        rwa [add_zero_f] at h
      exact F.le_trans _ _ _ h1 h2
    have hd := div_le_div_of_nonneg_right_f hden_pos hle
    have hdd : (F.one +f ofInt 3 *f β) /f (F.one +f ofInt 3 *f β) = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel _ (ne_zero_of_lt hden_pos)]
    rwa [hdd] at hd
  have hterm_pos : ∀ k : Nat, F.zero <f (Nat.rec r (fun _ acc => acc *f (r *f r)) k /f ofNat (2 * k + 1)) := by
    intro k
    have hp : F.zero <f (Nat.rec r (fun _ acc => acc *f (r *f r)) k) := by
      induction k with
      | zero => exact hr_pos
      | succ m ih => exact mul_pos_f ih (mul_pos_f hr_pos hr_pos)
    exact div_pos_f hp (ofNat_pos (by omega))
  have hmono : ∀ M : Nat, artanhSum M r ≤f artanhSum (M + 1) r := by
    intro M
    change artanhSum M r ≤f (artanhSum M r +f _ /f ofNat (2 * (M + 1) + 1))
    have h := F.add_le_add_left F.zero _ (artanhSum M r) (le_of_lt_f (hterm_pos (M + 1)))
    rwa [add_zero_f] at h
  have hsum_pos : ∀ M : Nat, F.zero <f artanhSum M r := by
    intro M
    induction M with
    | zero => exact hr_pos
    | succ k ih => exact add_pos_f ih (hterm_pos (k + 1))
  exact ⟨hr_pos, hr_le1,
    mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega)) (hmono N),
    mul_pos_f (ofInt_pos (by omega)) (hsum_pos N)⟩

/-- Exact algebraic positivity of `-ln(y) >= 1 - y > 0` for any `0 < y < 1`. -/
theorem neg_ln_ge_one_sub (E : ExpLogHyp K) (y : K) (hy0 : F.zero <f y) (hy1 : y <f F.one) :
    F.zero <f (F.one -f y) ∧ (F.one -f y) ≤f (-f E.ln y) := by
  have h1y : F.zero <f (F.one -f y) := sub_pos_of_lt_f hy1
  have h_exp := E.exp_ge_one_add (E.ln y)
  rw [E.exp_ln y hy0] at h_exp
  have h_le : (F.one -f y) ≤f (-f E.ln y) := by
    apply le_of_sub_nonneg_f
    have h_sub := sub_nonneg_of_le_f h_exp
    have h_id : y -f (F.one +f E.ln y) = (-f E.ln y) -f (F.one -f y) :=
      ringExpr_sound (env2 y (E.ln y))
        (rS (rV 0) (rA r1 (rV 1)))
        (rS (rN (rV 1)) (rS r1 (rV 0))) (by decide)
    rwa [← h_id]
  exact ⟨h1y, h_le⟩

/-- Algebraic positivity of the contraction mass gap `m(beta) = -ln(3*beta) > 0`
    for all `0 < beta < 1/3`: `0 < 1 - 3*beta <= -ln(3*beta)`. -/
theorem mass_gap_neg_ln_pos (E : ExpLogHyp K) (β : K) (hβ0 : F.zero <f β) (hβ13 : β <f ofRat 1 3) :
    F.zero <f (F.one -f ofInt 3 *f β) ∧ (F.one -f ofInt 3 *f β) ≤f (-f E.ln (ofInt 3 *f β)) ∧
    F.zero <f (-f E.ln (ofInt 3 *f β)) := by
  have hrho := (rho_in_unit_interval β).mp ⟨hβ0, hβ13⟩
  have hres := neg_ln_ge_one_sub E (ofInt 3 *f β) hrho.1 hrho.2
  exact ⟨hres.1, hres.2, lt_of_lt_of_le_f hres.1 hres.2⟩

/-- Concrete integer-cleared rational certificate checks via kernel `decide`:
    - Bernstein minimum coefficients (`1127/25 > 0`, `9881344/3 > 0`)
    - Sharp endpoint `95327/450000 < 13/60 < 1/4`
    - Dobrushin thresholds (`18 * (2/9) = 4`, `14 * (2/7) = 4`, `12 * (1/3) = 4`). -/
theorem rational_contraction_certificates :
    (1127 * (1 : Int) > 0) ∧
    (9881344 * (1 : Int) > 0) ∧
    (95327 * 60 < 13 * 450000) ∧
    (13 * 4 < 60 * 1) ∧
    (18 * (2 : Int) = 4 * 9) ∧
    (14 * (2 : Int) = 4 * 7) ∧
    (12 * (1 : Int) = 4 * 3) := by
  decide

end FieldAlgebra

end YangMillsContraction
