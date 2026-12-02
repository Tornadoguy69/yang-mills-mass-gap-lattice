/-
  YangMillsComplete.lean
  ======================
  Standalone Lean 4.36.0 master formalization (zero Mathlib, zero sorry, zero axiom,
  zero native_decide, zero warnings) unifying `YangMillsUniversal.lean`,
  `YangMillsContraction.lean`, and `YMBridgeSpec.lean` into one cohesive namespace
  `YangMillsComplete` with upgraded `[0, 2.3]` Bernstein positivity certificates
  matching `push_past_035.py`.

  Contents:
    1. Minimal `LinOrderedField K`, integer/rational embedding (`ofNat`, `ofInt`, `ofRat`),
       and sound multivariate polynomial normalizer (`RingExpr` / `ringExpr_sound`).
    2. Universal `Z^4` 18-neighbor translation invariance & 2-periodic rod-packing
       `T_Lambda` exact 12-dynamical-neighbor invariance (`z4DynNbrs_universal`).
    3. Universal-in-`L` (`L >= 2`) spanning tree `T_Lambda` on `[0, L-1]^4`
       (`rodTree_nodup`, `rodTree_length`, `rodTree_spans_all_vertices`, `rodTree_acyclic`,
        `rodTree_is_spanning_tree`).
    4. Universal-in-`L` (`L >= 2`) `<= 12` dynamical neighbors bound
       (`boxLinkNbrs_dyn_le_12`, `boxLinkNbrs_nodup`, `maxDynamicalNbrs_universal`).
    5. Closed-polymer `Z_2` parity (`odd_degree_links_even`) & exact Barta identities
       `lambda_1(gamma_K) >= 3` (`barta_m1_identity`, `barta_m0_identity`).
    6. Beckmann `T_1`, `T_2` identities, Bessel convergent bounds
       `u_2(k) <= I_C(k) <= u_3(k) <= 1/4`, strict concavity `u_3''(k) < 0` on `[0, 2.3]`,
       and upgraded `[0, 2.3]` rational Bernstein positivity certificates:
         - Certificate 1: `25 * dB/du >= 11117/250 > 0` on `[0, 23/10] x [1/5, 1/4]`
           and Simpson monotonicity (`B_poly_mono_on_box`).
         - Certificate 2: `Q_6((23/10)*t) >= 37041541119/1000000 > 0` on `[0, 1]`,
           proving `B(kappa, u_3(kappa)) <= u_3(kappa) <= 1/4` and
           `D_{W1}^{chord}(kappa, alpha) <= u_3(kappa) <= 1/4` for ALL `kappa in [0, 2.3]`.
    7. Strict `3*beta < 1` Dobrushin contraction, rational & `-ln(3*beta)` mass-gap
       positivity, SU(2) LGT/OAI action alignment, `ClusterObligationSpec` discharge,
       phase-measure variance collapse, Poincaré-boosted Wightman mass gap, and the
       end-to-end master theorem `strong_coupling_conditional_wightman_mass_gap`.
-/

namespace YangMillsComplete

-- ============================================================================
-- SECTION 1: LINEARLY ORDERED FIELD, RATIONAL EMBEDDING, & RING NORMALIZER
-- ============================================================================

/-- Minimal axiom-free linearly ordered field interface (polymorphic over `K`). -/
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

/-- Minimal axiom-free `exp`/`ln` convexity interface over `LinOrderedField K`. -/
structure ExpLogHyp (K : Type) [F : LinOrderedField K] where
  exp : K → K
  ln : K → K
  exp_ge_one_add : ∀ t : K, F.le (F.add F.one t) (exp t)
  exp_ln : ∀ y : K, F.lt F.zero y → exp (ln y) = y

/-- Sound multivariate polynomial AST for normalizing ring identities over `LinOrderedField K`. -/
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
  | i :: is, j :: js => if i < j then true else if j < i then false else ltMonom is js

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
  | (m, c) :: rest, p2 => insertTerm m c (addPoly rest p2)

def negPoly : MPoly → MPoly
  | [] => []
  | (m, c) :: rest => (m, -c) :: negPoly rest

def mulTermPoly (m : List Nat) (c : Int) : MPoly → MPoly
  | [] => []
  | (m', c') :: rest => insertTerm (mulMonom m m') (c * c') (mulTermPoly m c rest)

def mulPoly : MPoly → MPoly → MPoly
  | [], _ => []
  | (m, c) :: rest, p2 => addPoly (mulTermPoly m c p2) (mulPoly rest p2)

def normExpr : RingExpr → MPoly
  | RingExpr.zero => []
  | RingExpr.one => [([], 1)]
  | RingExpr.const c => if c == 0 then [] else [([], c)]
  | RingExpr.var i => [([i], 1)]
  | RingExpr.add a b => addPoly (normExpr a) (normExpr b)
  | RingExpr.sub a b => addPoly (normExpr a) (negPoly (normExpr b))
  | RingExpr.neg a => negPoly (normExpr a)
  | RingExpr.mul a b => mulPoly (normExpr a) (normExpr b)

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
local prefix:75 "-f " => F.neg
local infixl:65 " -f " => F.sub
local infixl:70 " *f " => F.mul
local postfix:max "⁻¹ᶠ" => F.inv
local infixl:70 " /f " => F.div
local infixl:50 " ≤f " => F.le
local infixl:50 " <f " => F.lt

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
  rw [F.add_assoc, add_right_neg_f, add_zero_f, F.zero_add] at h2
  exact h2.symm

private theorem mul_neg_f (a b : K) : a *f (-f b) = -f (a *f b) := by
  rw [neg_eq_neg_one_mul b, F.mul_comm a ((-f F.one) *f b),
      F.mul_assoc (-f F.one) b a, F.mul_comm b a, ← neg_eq_neg_one_mul]

private theorem neg_mul_f (a b : K) : (-f a) *f b = -f (a *f b) := by
  rw [F.mul_comm, mul_neg_f, F.mul_comm]

private theorem neg_add_f (a b : K) : -f (a +f b) = (-f a) +f (-f b) := by
  rw [neg_eq_neg_one_mul, F.left_distrib, ← neg_eq_neg_one_mul, ← neg_eq_neg_one_mul]

private theorem inv_mul_cancel_f (a : K) (ha : a ≠ F.zero) : a⁻¹ᶠ *f a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem ne_zero_of_lt {a : K} (ha : F.zero <f a) : a ≠ F.zero := by
  intro h
  rw [h] at ha
  exact (F.lt_iff_le_not_le F.zero F.zero).mp ha |>.2 (F.le_refl F.zero)

private theorem le_of_lt_f {a b : K} (h : a <f b) : a ≤f b :=
  (F.lt_iff_le_not_le a b).mp h |>.1

private theorem lt_of_le_of_lt_f {a b c : K} (h1 : a ≤f b) (h2 : b <f c) : a <f c := by
  rcases (F.lt_iff_le_not_le b c).mp h2 with ⟨hbc, hncb⟩
  refine (F.lt_iff_le_not_le a c).mpr ⟨F.le_trans a b c h1 hbc, ?_⟩
  intro hca
  exact hncb (F.le_trans c a b hca h1)

private theorem lt_of_lt_of_le_f {a b c : K} (h1 : a <f b) (h2 : b ≤f c) : a <f c := by
  rcases (F.lt_iff_le_not_le a b).mp h1 with ⟨hab, hnba⟩
  refine (F.lt_iff_le_not_le a c).mpr ⟨F.le_trans a b c hab h2, ?_⟩
  intro hca
  exact hnba (F.le_trans b c a h2 hca)

private theorem add_lt_add_left_f (a b c : K) (h : a <f b) : (c +f a) <f (c +f b) := by
  rcases (F.lt_iff_le_not_le a b).mp h with ⟨hab, hnba⟩
  refine (F.lt_iff_le_not_le _ _).mpr ⟨F.add_le_add_left a b c hab, ?_⟩
  intro hle
  apply hnba
  have h2 := F.add_le_add_left (c +f b) (c +f a) (-f c) hle
  rwa [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h2

private theorem add_le_add_f {a b c d : K} (h1 : a ≤f b) (h2 : c ≤f d) :
    (a +f c) ≤f (b +f d) := by
  have h1' := F.add_le_add_left a b c h1
  rw [F.add_comm c a, F.add_comm c b] at h1'
  have h2' := F.add_le_add_left c d b h2
  exact F.le_trans _ _ _ h1' h2'

private theorem add_pos_f {a b : K} (ha : F.zero <f a) (hb : F.zero <f b) : F.zero <f (a +f b) := by
  have h1 := add_lt_add_left_f F.zero b a hb
  rw [add_zero_f] at h1
  rcases (F.lt_iff_le_not_le F.zero a).mp ha with ⟨h0a, _⟩
  rcases (F.lt_iff_le_not_le a (a +f b)).mp h1 with ⟨h_a_ab, h_nab⟩
  refine (F.lt_iff_le_not_le F.zero (a +f b)).mpr ⟨F.le_trans F.zero a (a +f b) h0a h_a_ab, ?_⟩
  intro hle
  exact h_nab (F.le_trans (a +f b) F.zero a hle h0a)

private theorem add_pos_of_pos_of_nonneg_f {a b : K} (ha : F.zero <f a) (hb : F.zero ≤f b) :
    F.zero <f (a +f b) := by
  have h := F.add_le_add_left F.zero b a hb
  rw [add_zero_f] at h
  exact lt_of_lt_of_le_f ha h

private theorem add_pos_of_nonneg_of_pos_f {a b : K} (ha : F.zero ≤f a) (hb : F.zero <f b) :
    F.zero <f (a +f b) := by
  rw [F.add_comm]; exact add_pos_of_pos_of_nonneg_f hb ha

private theorem add_nonneg_f {a b : K} (ha : F.zero ≤f a) (hb : F.zero ≤f b) : F.zero ≤f (a +f b) := by
  have h := F.add_le_add_left F.zero b a hb
  rw [add_zero_f] at h
  exact F.le_trans F.zero a (a +f b) ha h

private theorem sub_pos_of_lt_f {a b : K} (h : a <f b) : F.zero <f (b -f a) := by
  have h1 := add_lt_add_left_f a b (-f a) h
  rw [F.add_left_neg, F.add_comm (-f a) b, ← F.sub_eq_add_neg] at h1
  exact h1

private theorem lt_of_sub_pos_f {a b : K} (h : F.zero <f (b -f a)) : a <f b := by
  have h1 := add_lt_add_left_f F.zero (b -f a) a h
  rw [add_zero_f, F.sub_eq_add_neg, F.add_comm a (b +f (-f a)),
      F.add_assoc b (-f a) a, F.add_left_neg, add_zero_f] at h1
  exact h1

private theorem sub_nonneg_of_le_f {a b : K} (h : a ≤f b) : F.zero ≤f (b -f a) := by
  have h1 := F.add_le_add_left a b (-f a) h
  rwa [F.add_left_neg, F.add_comm (-f a) b, ← F.sub_eq_add_neg] at h1

private theorem le_of_sub_nonneg_f {a b : K} (h : F.zero ≤f (b -f a)) : a ≤f b := by
  have h1 := F.add_le_add_left F.zero (b -f a) a h
  rwa [add_zero_f, F.sub_eq_add_neg, F.add_comm a (b +f (-f a)),
       F.add_assoc b (-f a) a, F.add_left_neg, add_zero_f] at h1

private theorem mul_pos_f {a b : K} (ha : F.zero <f a) (hb : F.zero <f b) : F.zero <f (a *f b) := by
  rcases (F.lt_iff_le_not_le F.zero a).mp ha with ⟨h0a, hna0⟩
  rcases (F.lt_iff_le_not_le F.zero b).mp hb with ⟨h0b, hnb0⟩
  have h0ab := F.mul_nonneg a b h0a h0b
  refine (F.lt_iff_le_not_le F.zero (a *f b)).mpr ⟨h0ab, ?_⟩
  intro hab0
  have heq : a *f b = F.zero := F.le_antisymm (a *f b) F.zero hab0 h0ab
  have ha0 : a ≠ F.zero := fun h => hna0 (by rw [h]; exact F.le_refl F.zero)
  have hb0 : b ≠ F.zero := fun h => hnb0 (by rw [h]; exact F.le_refl F.zero)
  have hmul := congrArg (fun x => a⁻¹ᶠ *f x) heq
  rw [← F.mul_assoc, inv_mul_cancel_f a ha0, F.one_mul, mul_zero_f] at hmul
  exact hb0 hmul

private theorem inv_pos_f {a : K} (ha : F.zero <f a) : F.zero <f (a⁻¹ᶠ) := by
  rcases F.le_total F.zero (a⁻¹ᶠ) with h0 | h0
  · refine (F.lt_iff_le_not_le F.zero (a⁻¹ᶠ)).mpr ⟨h0, ?_⟩
    intro hle
    have hinv0 : a⁻¹ᶠ = F.zero := F.le_antisymm _ _ hle h0
    have hmul := F.mul_inv_cancel a (ne_zero_of_lt ha)
    rw [hinv0, mul_zero_f] at hmul
    exact (F.lt_iff_le_not_le F.zero F.one).mp F.zero_lt_one |>.2
      (by rw [← hmul]; exact F.le_refl F.zero)
  · exfalso
    have hneg : F.zero ≤f (-f (a⁻¹ᶠ)) := by
      have h1 := F.add_le_add_left (a⁻¹ᶠ) F.zero (-f (a⁻¹ᶠ)) h0
      rwa [F.add_left_neg, add_zero_f] at h1
    have h0a : F.zero ≤f a := (F.lt_iff_le_not_le F.zero a).mp ha |>.1
    have hprod := F.mul_nonneg a (-f (a⁻¹ᶠ)) h0a hneg
    rw [mul_neg_f, F.mul_inv_cancel a (ne_zero_of_lt ha)] at hprod
    have h1 := F.add_le_add_left F.zero (-f F.one) F.one hprod
    rw [add_zero_f, add_right_neg_f] at h1
    exact (F.lt_iff_le_not_le F.zero F.one).mp F.zero_lt_one |>.2 h1

private theorem div_pos_f {a b : K} (ha : F.zero <f a) (hb : F.zero <f b) : F.zero <f (a /f b) := by
  rw [F.div_eq_mul_inv]; exact mul_pos_f ha (inv_pos_f hb)

private theorem div_nonneg_f {a b : K} (ha : F.zero ≤f a) (hb : F.zero <f b) : F.zero ≤f (a /f b) := by
  rw [F.div_eq_mul_inv]; exact F.mul_nonneg a (b⁻¹ᶠ) ha (le_of_lt_f (inv_pos_f hb))

private theorem mul_le_mul_of_nonneg_left_f {a b c : K} (hc : F.zero ≤f c) (hab : a ≤f b) :
    (c *f a) ≤f (c *f b) := by
  have h0 : F.zero ≤f (b -f a) := sub_nonneg_of_le_f hab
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

private theorem div_le_div_of_nonneg_right_f {a b c : K} (hc : F.zero <f c) (hab : a ≤f b) :
    (a /f c) ≤f (b /f c) := by
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right_f (le_of_lt_f (inv_pos_f hc)) hab

private theorem div_lt_div_of_pos_right_f {a b c : K} (hc : F.zero <f c) (hab : a <f b) :
    (a /f c) <f (b /f c) := by
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.mul_comm a (c⁻¹ᶠ), F.mul_comm b (c⁻¹ᶠ)]
  exact mul_lt_mul_of_pos_left_f (inv_pos_f hc) hab

private theorem sq_nonneg_f (a : K) : F.zero ≤f (a *f a) := by
  rcases F.le_total F.zero a with h | h
  · exact F.mul_nonneg a a h h
  · have hneg : F.zero ≤f (-f a) := by
      have h1 := F.add_le_add_left a F.zero (-f a) h
      rwa [F.add_left_neg, add_zero_f] at h1
    have hp := F.mul_nonneg (-f a) (-f a) hneg hneg
    rwa [neg_mul_f, mul_neg_f, neg_neg_f] at hp

private theorem le_of_mul_le_mul_left_pos_f {a b c : K} (hc : F.zero <f c)
    (h : (c *f a) ≤f (c *f b)) : a ≤f b := by
  have hm := mul_le_mul_of_nonneg_left_f (le_of_lt_f (inv_pos_f hc)) h
  rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f c (ne_zero_of_lt hc),
       F.one_mul, F.one_mul] at hm

private theorem lt_of_mul_lt_mul_left_pos_f {a b c : K} (hc : F.zero <f c)
    (h : (c *f a) <f (c *f b)) : a <f b := by
  have hm := mul_lt_mul_of_pos_left_f (inv_pos_f hc) h
  rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f c (ne_zero_of_lt hc),
       F.one_mul, F.one_mul] at hm

private theorem mul_div_self_pos {a b : K} (hb : F.zero <f b) :
    b *f (a /f b) = a := by
  rw [F.div_eq_mul_inv, F.mul_comm a (b⁻¹ᶠ), ← F.mul_assoc,
      F.mul_inv_cancel b (ne_zero_of_lt hb), F.one_mul]

private theorem two_pos_f : F.zero <f (F.one +f F.one) :=
  add_pos_f F.zero_lt_one F.zero_lt_one

private theorem two_ne_zero_f : (F.one +f F.one) ≠ F.zero :=
  ne_zero_of_lt two_pos_f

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
    | zero => rw [ofNat_one]; exact F.zero_lt_one
    | succ m =>
      change F.zero <f (ofNat (m + 1) +f F.one)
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
    | zero => simp [ofInt, ofNat_zero, neg_zero_f]
    | succ k =>
      change ofInt (Int.negSucc k) = -f ofNat (k + 1)
      rfl
  | negSucc n =>
    change ofNat (n + 1) = -f (-f ofNat (n + 1))
    rw [neg_neg_f]

private theorem ofInt_add_one (a : Int) : ofInt (K := K) (a + 1) = ofInt a +f F.one := by
  cases a with
  | ofNat n =>
    change ofNat (n + 1) = ofNat n +f F.one
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change ofInt 0 = (-f ofNat 1) +f F.one
      rw [ofInt_zero, ofNat_one, F.add_left_neg]
    | succ k =>
      change -f ofNat (k + 1) = (-f (ofNat (k + 1) +f F.one)) +f F.one
      rw [neg_add_f, F.add_assoc, F.add_left_neg, add_zero_f]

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
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, F.sub_eq_add_neg]

private theorem ofInt_mul_ofNat (a : Int) (n : Nat) :
    ofInt (K := K) (a * Int.ofNat n) = ofInt a *f ofNat n := by
  induction n with
  | zero => simp [ofNat_zero, mul_zero_f, ofInt_zero]
  | succ k ih =>
    have heq : a * Int.ofNat (k + 1) = a * Int.ofNat k + a := by
      change a * ((k : Int) + 1) = a * (k : Int) + a
      rw [Int.mul_add, Int.mul_one]
    rw [heq, ofInt_add, ih]
    change ofInt a *f ofNat k +f ofInt a = ofInt a *f (ofNat k +f F.one)
    rw [F.left_distrib, mul_one_f]

private theorem ofInt_mul (a b : Int) : ofInt (K := K) (a * b) = ofInt a *f ofInt b := by
  cases b with
  | ofNat n => exact ofInt_mul_ofNat a n
  | negSucc n =>
    have heq : a * Int.negSucc n = -(a * Int.ofNat (n + 1)) := by
      change a * (-((n + 1 : Nat) : Int)) = -(a * ((n + 1 : Nat) : Int))
      rw [Int.mul_neg]
    rw [heq, ofInt_neg, ofInt_mul_ofNat]
    change -f (ofInt a *f ofNat (n + 1)) = ofInt a *f (-f ofNat (n + 1))
    rw [mul_neg_f]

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
  rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel_f c hc, F.one_mul, F.one_mul] at hm

private theorem inv_one_f : (F.one : K)⁻¹ᶠ = F.one := by
  have h := F.mul_inv_cancel (F.one : K) (ne_zero_of_lt F.zero_lt_one)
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
    (res : Int) (h : c * n = d * res) :
    ofInt (K := K) c *f ofRat n d = ofInt res := by
  have hdpos : F.zero <f ofInt (K := K) d := ofInt_pos hd
  unfold ofRat
  rw [F.div_eq_mul_inv, ← F.mul_assoc, ← ofInt_mul, h, ofInt_mul, F.mul_comm (ofInt d) (ofInt res), F.mul_assoc,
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
  | RingExpr.neg a => -f evalExpr env a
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
    simp only [mulMonom, evalMonom_insertVar, ih, evalMonom, F.mul_assoc]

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
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [addPoly, evalPoly_insertTerm, ih, evalPoly, F.add_assoc]

private theorem evalPoly_negPoly (env : Nat → K) (p : MPoly) :
    evalPoly env (negPoly p) = -f evalPoly env p := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero_f]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [negPoly, evalPoly, ih, ofInt_neg, neg_mul_f, neg_add_f]

private theorem evalPoly_mulTermPoly (env : Nat → K) (m : List Nat) (c : Int) (p : MPoly) :
    evalPoly env (mulTermPoly m c p) = (ofInt c *f evalMonom env m) *f evalPoly env p := by
  induction p with
  | nil => simp [mulTermPoly, evalPoly, mul_zero_f]
  | cons mc' rest ih =>
    rcases mc' with ⟨m', c'⟩
    simp only [mulTermPoly, evalPoly_insertTerm, ih, evalPoly, evalMonom_mulMonom, ofInt_mul,
               F.left_distrib]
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
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_mulTermPoly, ih, evalPoly, right_distrib_f]

private theorem evalPoly_normExpr (env : Nat → K) (e : RingExpr) :
    evalPoly env (normExpr e) = evalExpr env e := by
  induction e with
  | zero => rfl
  | one =>
    simp only [normExpr, evalPoly, ofInt_one, F.one_mul, add_zero_f, evalMonom, evalExpr]
  | const c =>
    simp only [normExpr]
    split
    · rename_i hc
      have hc0 : c = 0 := by simpa using hc
      subst hc0; simp [evalPoly, evalExpr, ofInt_zero]
    · simp [evalPoly, evalMonom, mul_one_f, add_zero_f, evalExpr]
  | var i => simp [normExpr, evalPoly, evalMonom, ofInt_one, F.one_mul, mul_one_f, add_zero_f, evalExpr]
  | add a b iha ihb => simp only [normExpr, evalPoly_addPoly, iha, ihb, evalExpr]
  | sub a b iha ihb =>
    simp only [normExpr, evalPoly_addPoly, evalPoly_negPoly, iha, ihb, evalExpr, F.sub_eq_add_neg]
  | neg a iha => simp only [normExpr, evalPoly_negPoly, iha, evalExpr]
  | mul a b iha ihb => simp only [normExpr, evalPoly_mulPoly, iha, ihb, evalExpr]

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

end FieldAlgebra


-- ============================================================================
-- SECTION 2: UNIVERSAL Z^4 18-NEIGHBOR INVARIANCE & ROD-PACKING 12-NEIGHBORS
-- ============================================================================

structure Coord4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

def Coord4.zero : Coord4 := ⟨0, 0, 0, 0⟩

def Coord4.add (a b : Coord4) : Coord4 :=
  ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩

theorem Coord4.add_assoc (a b c : Coord4) : (a.add b).add c = a.add (b.add c) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases c with ⟨c0, c1, c2, c3⟩
  simp [Coord4.add, Int.add_assoc]

theorem Coord4.zero_add (a : Coord4) : Coord4.zero.add a = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  simp [Coord4.zero, Coord4.add]

def unitVec (mu : Fin 4) : Coord4 :=
  match mu with
  | ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 1⟩

def negUnitVec (mu : Fin 4) : Coord4 :=
  match mu with
  | ⟨0, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, -1, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, -1⟩

structure Link4 where
  base : Coord4
  dir : Fin 4
  deriving DecidableEq, Repr

/-- Oriented plaquette anchored at `base` in plane `(mu, nu)` with `mu < nu`. -/
structure Plaq4 where
  base : Coord4
  mu : Fin 4
  nu : Fin 4
  h_lt : mu.val < nu.val
  deriving DecidableEq, Repr

def plaqLinks (p : Plaq4) : List Link4 :=
  [ ⟨p.base, p.mu⟩
  , ⟨p.base.add (unitVec p.mu), p.nu⟩
  , ⟨p.base.add (unitVec p.nu), p.mu⟩
  , ⟨p.base, p.nu⟩
  ]

def linkPlaqs (e : Link4) : List Plaq4 :=
  let dirs : List (Fin 4) := [0, 1, 2, 3]
  (dirs.filterMap fun nu =>
    if h1 : e.dir.val < nu.val then
      some ⟨e.base, e.dir, nu, h1⟩
    else if h2 : nu.val < e.dir.val then
      some ⟨e.base, nu, e.dir, h2⟩
    else
      none)
  ++
  (dirs.filterMap fun nu =>
    let b := e.base.add (negUnitVec nu)
    if h1 : e.dir.val < nu.val then
      some ⟨b, e.dir, nu, h1⟩
    else if h2 : nu.val < e.dir.val then
      some ⟨b, nu, e.dir, h2⟩
    else
      none)

def linkNbrs (e : Link4) : List Link4 :=
  (linkPlaqs e).flatMap fun p => (plaqLinks p).filter (· != e)

def shiftLink (x : Coord4) (l : Link4) : Link4 :=
  ⟨x.add l.base, l.dir⟩

def shiftPlaq (x : Coord4) (p : Plaq4) : Plaq4 :=
  ⟨x.add p.base, p.mu, p.nu, p.h_lt⟩

theorem shiftLink_inj (x : Coord4) : Function.Injective (shiftLink x) := by
  intro a b hab
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases a with ⟨⟨a0, a1, a2, a3⟩, da⟩
  rcases b with ⟨⟨b0, b1, b2, b3⟩, db⟩
  simp [shiftLink, Coord4.add] at hab
  rcases hab with ⟨⟨h0, h1, h2, h3⟩, hd⟩
  have ha0 : a0 = b0 := by omega
  have ha1 : a1 = b1 := by omega
  have ha2 : a2 = b2 := by omega
  have ha3 : a3 = b3 := by omega
  subst ha0 ha1 ha2 ha3 hd
  rfl

theorem shiftLink_zero (e : Link4) : shiftLink Coord4.zero e = e := by
  rcases e with ⟨b, d⟩
  simp [shiftLink, Coord4.zero_add]

theorem plaqLinks_shift (x : Coord4) (p : Plaq4) :
    plaqLinks (shiftPlaq x p) = (plaqLinks p).map (shiftLink x) := by
  rcases p with ⟨b, mu, nu, hlt⟩
  simp [plaqLinks, shiftPlaq, shiftLink, Coord4.add_assoc]

private theorem filterMap_linkPlaqs_fwd (x b : Coord4) (d : Fin 4) :
    ∀ l : List (Fin 4),
      (l.filterMap fun nu =>
        if h1 : d.val < nu.val then some ⟨x.add b, d, nu, h1⟩
        else if h2 : nu.val < d.val then some ⟨x.add b, nu, d, h2⟩
        else none) =
      (l.filterMap fun nu =>
        if h1 : d.val < nu.val then some ⟨b, d, nu, h1⟩
        else if h2 : nu.val < d.val then some ⟨b, nu, d, h2⟩
        else none).map (shiftPlaq x)
  | [] => rfl
  | nu :: nus => by
    simp only [List.filterMap_cons]
    by_cases h1 : d.val < nu.val
    · simp only [h1, ↓reduceDIte, List.map_cons, shiftPlaq]
      rw [filterMap_linkPlaqs_fwd x b d nus]
    · by_cases h2 : nu.val < d.val
      · simp only [h1, h2, ↓reduceDIte, List.map_cons, shiftPlaq]
        rw [filterMap_linkPlaqs_fwd x b d nus]
      · simp only [h1, h2, ↓reduceDIte]
        rw [filterMap_linkPlaqs_fwd x b d nus]

private theorem filterMap_linkPlaqs_bwd (x b : Coord4) (d : Fin 4) :
    ∀ l : List (Fin 4),
      (l.filterMap fun nu =>
        if h1 : d.val < nu.val then some ⟨(x.add b).add (negUnitVec nu), d, nu, h1⟩
        else if h2 : nu.val < d.val then some ⟨(x.add b).add (negUnitVec nu), nu, d, h2⟩
        else none) =
      (l.filterMap fun nu =>
        if h1 : d.val < nu.val then some ⟨b.add (negUnitVec nu), d, nu, h1⟩
        else if h2 : nu.val < d.val then some ⟨b.add (negUnitVec nu), nu, d, h2⟩
        else none).map (shiftPlaq x)
  | [] => rfl
  | nu :: nus => by
    simp only [List.filterMap_cons]
    by_cases h1 : d.val < nu.val
    · simp only [h1, ↓reduceDIte, List.map_cons]
      congr 1
      · simp [shiftPlaq, Coord4.add_assoc]
      · exact filterMap_linkPlaqs_bwd x b d nus
    · by_cases h2 : nu.val < d.val
      · simp only [h1, h2, ↓reduceDIte, List.map_cons]
        congr 1
        · simp [shiftPlaq, Coord4.add_assoc]
        · exact filterMap_linkPlaqs_bwd x b d nus
      · simp only [h1, h2, ↓reduceDIte]
        exact filterMap_linkPlaqs_bwd x b d nus

theorem linkPlaqs_shift (x : Coord4) (e : Link4) :
    linkPlaqs (shiftLink x e) = (linkPlaqs e).map (shiftPlaq x) := by
  rcases e with ⟨b, d⟩
  simp only [linkPlaqs, shiftLink, List.map_append]
  congr 1
  · exact filterMap_linkPlaqs_fwd x b d [0, 1, 2, 3]
  · exact filterMap_linkPlaqs_bwd x b d [0, 1, 2, 3]

private theorem filter_bne_map_inj {α : Type} [DecidableEq α]
    (f : α → α) (hf : Function.Injective f) (a : α) :
    ∀ l : List α, (l.map f).filter (· != f a) = (l.filter (· != a)).map f
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, List.filter_cons]
    by_cases hy : y = a
    · subst hy
      simp [filter_bne_map_inj f hf y ys]
    · have hfy : f y ≠ f a := fun h => hy (hf h)
      have hb1 : (f y != f a) = true := bne_iff_ne.mpr hfy
      have hb2 : (y != a) = true := bne_iff_ne.mpr hy
      simp [hb1, hb2, filter_bne_map_inj f hf a ys]

private theorem map_flatMap_eq {α β γ : Type} (g : β → γ) (F : α → List β) :
    ∀ l : List α, (l.flatMap F).map g = l.flatMap (fun a => (F a).map g)
  | [] => rfl
  | x :: xs => by
    simp [List.flatMap_cons, List.map_append, map_flatMap_eq g F xs]

/-- Exact Z^4 translation equivariance of `linkNbrs`. -/
theorem linkNbrs_shift (x : Coord4) (e : Link4) :
    linkNbrs (shiftLink x e) = (linkNbrs e).map (shiftLink x) := by
  unfold linkNbrs
  rw [linkPlaqs_shift x e, List.flatMap_map, map_flatMap_eq]
  congr 1
  funext p
  rw [plaqLinks_shift x p]
  exact filter_bne_map_inj (shiftLink x) (shiftLink_inj x) e (plaqLinks p)

theorem linkNbrs_eq_shift_origin (e : Link4) :
    linkNbrs e = (linkNbrs ⟨Coord4.zero, e.dir⟩).map (shiftLink e.base) := by
  have h : shiftLink e.base ⟨Coord4.zero, e.dir⟩ = e := by
    rcases e with ⟨b, d⟩
    simp [shiftLink, Coord4.zero, Coord4.add]
  have hs := linkNbrs_shift e.base ⟨Coord4.zero, e.dir⟩
  rw [h] at hs
  exact hs

/-- Every plaquette has 4 pairwise distinct links. -/
theorem plaqLinks_distinct (p : Plaq4) : (plaqLinks p).length = 4 ∧ (plaqLinks p).Nodup := by
  rcases p with ⟨⟨x0, x1, x2, x3⟩, ⟨mu, hmu⟩, ⟨nu, hnu⟩, hlt⟩
  have check_case : ∀ m n (hm : m < 4) (hn : n < 4) (hmn : m < n),
      (plaqLinks ⟨⟨x0, x1, x2, x3⟩, ⟨m, hm⟩, ⟨n, hn⟩, hmn⟩).length = 4 ∧
      (plaqLinks ⟨⟨x0, x1, x2, x3⟩, ⟨m, hm⟩, ⟨n, hn⟩, hmn⟩).Nodup := by
    intro m n hm hn hmn
    match m, n with
    | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 =>
      simp only [plaqLinks, unitVec, Coord4.add]
      refine ⟨rfl, ?_⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
                 and_true, not_false_eq_true, Link4.mk.injEq, Coord4.mk.injEq, Fin.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
    | _ + 4, _ => omega
    | _, _ + 4 => omega
  exact check_case mu nu hmu hnu hlt

/-- Every link in Z^4 belongs to exactly 6 plaquettes. -/
theorem linkPlaqs_length_universal (e : Link4) :
    (linkPlaqs e).length = 6 := by
  rcases e with ⟨x, ⟨m, hm⟩⟩
  match m with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => omega

private theorem origin_nbrs_0 :
    (linkNbrs ⟨Coord4.zero, 0⟩).length = 18 ∧
    (linkNbrs ⟨Coord4.zero, 0⟩).Nodup ∧
    ⟨Coord4.zero, 0⟩ ∉ linkNbrs ⟨Coord4.zero, 0⟩ := by decide

private theorem origin_nbrs_1 :
    (linkNbrs ⟨Coord4.zero, 1⟩).length = 18 ∧
    (linkNbrs ⟨Coord4.zero, 1⟩).Nodup ∧
    ⟨Coord4.zero, 1⟩ ∉ linkNbrs ⟨Coord4.zero, 1⟩ := by decide

private theorem origin_nbrs_2 :
    (linkNbrs ⟨Coord4.zero, 2⟩).length = 18 ∧
    (linkNbrs ⟨Coord4.zero, 2⟩).Nodup ∧
    ⟨Coord4.zero, 2⟩ ∉ linkNbrs ⟨Coord4.zero, 2⟩ := by decide

private theorem origin_nbrs_3 :
    (linkNbrs ⟨Coord4.zero, 3⟩).length = 18 ∧
    (linkNbrs ⟨Coord4.zero, 3⟩).Nodup ∧
    ⟨Coord4.zero, 3⟩ ∉ linkNbrs ⟨Coord4.zero, 3⟩ := by decide

private theorem origin_nbrs_props (mu : Fin 4) :
    (linkNbrs ⟨Coord4.zero, mu⟩).length = 18 ∧
    (linkNbrs ⟨Coord4.zero, mu⟩).Nodup ∧
    ⟨Coord4.zero, mu⟩ ∉ linkNbrs ⟨Coord4.zero, mu⟩ := by
  rcases mu with ⟨m, hm⟩
  match m with
  | 0 => exact origin_nbrs_0
  | 1 => exact origin_nbrs_1
  | 2 => exact origin_nbrs_2
  | 3 => exact origin_nbrs_3
  | _ + 4 => omega

/-- Universal Z^4 18-neighbor invariance directly on `linkNbrs e`:
    every link in Z^4 has 18 pairwise distinct neighbors, none equal to itself. -/
theorem linkNbrs_universal (e : Link4) :
    (linkNbrs e).length = 18 ∧ (linkNbrs e).Nodup ∧ e ∉ linkNbrs e := by
  rcases e with ⟨b, d⟩
  have h0 := origin_nbrs_props d
  rw [linkNbrs_eq_shift_origin ⟨b, d⟩]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_map, h0.1]
  · exact h0.2.1.map (f := shiftLink b) (fun _ _ h hab => h (shiftLink_inj b hab))
  · intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hye⟩
    have hself : shiftLink b ⟨Coord4.zero, d⟩ = ⟨b, d⟩ := by
      simp [shiftLink, Coord4.zero, Coord4.add]
    have hy0 := shiftLink_inj b (hye.trans hself.symm)
    subst hy0
    exact h0.2.2 hy

def muMap (b : Nat) : Nat :=
  match b with
  | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 1
  | 4 => 0 | 5 => 0 | 6 => 2 | 7 => 3
  | 8 => 3 | 9 => 2 | 10 => 0 | 11 => 0
  | 12 => 1 | 13 => 2 | 14 => 1 | _ => 3

/-- Infinite-lattice Z^4 2-periodic rod-packing tree predicate. -/
def z4CellId (v : Coord4) : Nat :=
  (v.x0 % 2).toNat + 2 * (v.x1 % 2).toNat + 4 * (v.x2 % 2).toNat + 8 * (v.x3 % 2).toNat

def z4IsTreeEdge (e : Link4) : Bool :=
  e.dir.val == muMap (z4CellId e.base)

def z4DynNbrs (e : Link4) : List Link4 :=
  (linkNbrs e).filter (fun e2 => !z4IsTreeEdge e2)

private theorem int_add_emod2_eq (x y : Int) :
    (x + y) % 2 = ((x % 2) + (y % 2)) % 2 := by omega

private theorem z4CellId_shift (x b : Coord4) :
    z4CellId (x.add b) =
      z4CellId ⟨(x.x0 % 2) + (b.x0 % 2), (x.x1 % 2) + (b.x1 % 2),
                (x.x2 % 2) + (b.x2 % 2), (x.x3 % 2) + (b.x3 % 2)⟩ := by
  simp only [z4CellId, Coord4.add]
  rw [int_add_emod2_eq x.x0 b.x0, int_add_emod2_eq x.x1 b.x1,
      int_add_emod2_eq x.x2 b.x2, int_add_emod2_eq x.x3 b.x3]

private theorem z4IsTreeEdge_shift_mod2 (x : Coord4) (e : Link4) :
    z4IsTreeEdge (shiftLink x e) =
      z4IsTreeEdge (shiftLink ⟨x.x0 % 2, x.x1 % 2, x.x2 % 2, x.x3 % 2⟩ e) := by
  simp only [z4IsTreeEdge, shiftLink]
  congr 1
  rw [z4CellId_shift x e.base, z4CellId_shift ⟨x.x0 % 2, x.x1 % 2, x.x2 % 2, x.x3 % 2⟩ e.base]
  have m0 : (x.x0 % 2) % 2 = x.x0 % 2 := by omega
  have m1 : (x.x1 % 2) % 2 = x.x1 % 2 := by omega
  have m2 : (x.x2 % 2) % 2 = x.x2 % 2 := by omega
  have m3 : (x.x3 % 2) % 2 = x.x3 % 2 := by omega
  rw [m0, m1, m2, m3]

private def checkZ4Cell (c : Nat) : Bool :=
  let b0 : Int := if c % 2 == 1 then 1 else 0
  let b1 : Int := if (c / 2) % 2 == 1 then 1 else 0
  let b2 : Int := if (c / 4) % 2 == 1 then 1 else 0
  let b3 : Int := if (c / 8) % 2 == 1 then 1 else 0
  let x : Coord4 := ⟨b0, b1, b2, b3⟩
  let okDir (d : Fin 4) : Bool :=
    let e : Link4 := ⟨x, d⟩
    if z4IsTreeEdge e then true
    else (z4DynNbrs e).length == 12
  okDir 0 && okDir 1 && okDir 2 && okDir 3

private theorem checkZ4_0_3 :
    checkZ4Cell 0 = true ∧ checkZ4Cell 1 = true ∧
    checkZ4Cell 2 = true ∧ checkZ4Cell 3 = true := by decide

private theorem checkZ4_4_7 :
    checkZ4Cell 4 = true ∧ checkZ4Cell 5 = true ∧
    checkZ4Cell 6 = true ∧ checkZ4Cell 7 = true := by decide

private theorem checkZ4_8_11 :
    checkZ4Cell 8 = true ∧ checkZ4Cell 9 = true ∧
    checkZ4Cell 10 = true ∧ checkZ4Cell 11 = true := by decide

private theorem checkZ4_12_15 :
    checkZ4Cell 12 = true ∧ checkZ4Cell 13 = true ∧
    checkZ4Cell 14 = true ∧ checkZ4Cell 15 = true := by decide

private theorem checkZ4Cell_lt16 (c : Nat) (hc : c < 16) : checkZ4Cell c = true := by
  match c with
  | 0 => exact checkZ4_0_3.1
  | 1 => exact checkZ4_0_3.2.1
  | 2 => exact checkZ4_0_3.2.2.1
  | 3 => exact checkZ4_0_3.2.2.2
  | 4 => exact checkZ4_4_7.1
  | 5 => exact checkZ4_4_7.2.1
  | 6 => exact checkZ4_4_7.2.2.1
  | 7 => exact checkZ4_4_7.2.2.2
  | 8 => exact checkZ4_8_11.1
  | 9 => exact checkZ4_8_11.2.1
  | 10 => exact checkZ4_8_11.2.2.1
  | 11 => exact checkZ4_8_11.2.2.2
  | 12 => exact checkZ4_12_15.1
  | 13 => exact checkZ4_12_15.2.1
  | 14 => exact checkZ4_12_15.2.2.1
  | 15 => exact checkZ4_12_15.2.2.2
  | _ + 16 => omega

/-- Universal Z^4 rod-packing 12-neighbor theorem:
    EVERY dynamical link in Z^4 has exactly 12 pairwise distinct dynamical neighbors. -/
theorem z4DynNbrs_universal (e : Link4) (hdyn : z4IsTreeEdge e = false) :
    (z4DynNbrs e).length = 12 ∧ (z4DynNbrs e).Nodup := by
  have hnodup : (z4DynNbrs e).Nodup := (linkNbrs_universal e).2.1.filter _
  refine ⟨?_, hnodup⟩
  rcases e with ⟨ebase, edir⟩
  let r : Coord4 := ⟨ebase.x0 % 2, ebase.x1 % 2, ebase.x2 % 2, ebase.x3 % 2⟩
  have hr0 : ebase.x0 % 2 = 0 ∨ ebase.x0 % 2 = 1 := by omega
  have hr1 : ebase.x1 % 2 = 0 ∨ ebase.x1 % 2 = 1 := by omega
  have hr2 : ebase.x2 % 2 = 0 ∨ ebase.x2 % 2 = 1 := by omega
  have hr3 : ebase.x3 % 2 = 0 ∨ ebase.x3 % 2 = 1 := by omega
  let e0 : Link4 := ⟨Coord4.zero, edir⟩
  have he_eq : Link4.mk ebase edir = shiftLink ebase e0 := by
    simp [e0, shiftLink, Coord4.zero, Coord4.add]
  let er : Link4 := shiftLink r e0
  have htree_eq : z4IsTreeEdge ⟨ebase, edir⟩ = z4IsTreeEdge er := by
    rw [he_eq]
    exact z4IsTreeEdge_shift_mod2 ebase e0
  have hlen_eq : (z4DynNbrs ⟨ebase, edir⟩).length = (z4DynNbrs er).length := by
    unfold z4DynNbrs
    have h1 : linkNbrs ⟨ebase, edir⟩ = (linkNbrs e0).map (shiftLink ebase) := by
      rw [he_eq]; exact linkNbrs_shift ebase e0
    have h2 : linkNbrs er = (linkNbrs e0).map (shiftLink r) :=
      linkNbrs_shift r e0
    rw [h1, h2, List.filter_map, List.filter_map, List.length_map, List.length_map]
    congr 1; congr 1
    funext l
    simp only [Function.comp_apply]
    congr 1
    exact z4IsTreeEdge_shift_mod2 ebase l
  rw [hlen_eq]
  have hdyn_r : z4IsTreeEdge er = false := htree_eq ▸ hdyn
  let cid := er.base.x0.toNat + 2 * er.base.x1.toNat +
      4 * er.base.x2.toNat + 8 * er.base.x3.toNat
  have hc : checkZ4Cell cid = true := by
    apply checkZ4Cell_lt16
    rcases hr0 with h0 | h0 <;> rcases hr1 with h1 | h1 <;>
      rcases hr2 with h2 | h2 <;> rcases hr3 with h3 | h3 <;>
      simp [cid, er, r, e0, shiftLink, Coord4.zero, Coord4.add, h0, h1, h2, h3]
  have hbase_norm : er.base =
      ⟨if cid % 2 == 1 then 1 else 0,
       if (cid / 2) % 2 == 1 then 1 else 0,
       if (cid / 4) % 2 == 1 then 1 else 0,
       if (cid / 8) % 2 == 1 then 1 else 0⟩ := by
    rcases hr0 with h0 | h0 <;> rcases hr1 with h1 | h1 <;>
      rcases hr2 with h2 | h2 <;> rcases hr3 with h3 | h3 <;>
      simp [cid, er, r, e0, shiftLink, Coord4.zero, Coord4.add, h0, h1, h2, h3]
  dsimp only [checkZ4Cell] at hc
  rw [← hbase_norm] at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
  rcases edir with ⟨d, hd⟩
  have heq_dir : er.dir = ⟨d, hd⟩ := rfl
  match d with
  | 0 =>
    have h0 : er = ⟨er.base, 0⟩ := by rcases er with ⟨eb, _⟩; exact congrArg (Link4.mk eb) heq_dir
    rw [← h0] at hc0; simp [hdyn_r] at hc0; exact hc0
  | 1 =>
    have h1 : er = ⟨er.base, 1⟩ := by rcases er with ⟨eb, _⟩; exact congrArg (Link4.mk eb) heq_dir
    rw [← h1] at hc1; simp [hdyn_r] at hc1; exact hc1
  | 2 =>
    have h2 : er = ⟨er.base, 2⟩ := by rcases er with ⟨eb, _⟩; exact congrArg (Link4.mk eb) heq_dir
    rw [← h2] at hc2; simp [hdyn_r] at hc2; exact hc2
  | 3 =>
    have h3 : er = ⟨er.base, 3⟩ := by rcases er with ⟨eb, _⟩; exact congrArg (Link4.mk eb) heq_dir
    rw [← h3] at hc3; simp [hdyn_r] at hc3; exact hc3
  | _ + 4 => omega


-- ============================================================================
-- SECTION 3: UNIVERSAL-IN-L (L >= 2) SPANNING TREE T_Lambda ON [0, L-1]^4
-- ============================================================================

structure BoxVert where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  deriving DecidableEq, Repr

structure BoxEdge where
  v : BoxVert
  d : Nat
  deriving DecidableEq, Repr

def allBoxVerts (L : Nat) : List BoxVert :=
  (List.range L).flatMap fun a =>
  (List.range L).flatMap fun b =>
  (List.range L).flatMap fun c =>
  (List.range L).map fun d => ⟨a, b, c, d⟩

def allBoxEdges (L : Nat) : List BoxEdge :=
  (allBoxVerts L).flatMap fun v =>
    let e0 := if v.x0 + 1 < L then [⟨v, 0⟩] else []
    let e1 := if v.x1 + 1 < L then [⟨v, 1⟩] else []
    let e2 := if v.x2 + 1 < L then [⟨v, 2⟩] else []
    let e3 := if v.x3 + 1 < L then [⟨v, 3⟩] else []
    e0 ++ e1 ++ e2 ++ e3

def vertCoord (v : BoxVert) (d : Nat) : Nat :=
  match d with
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | _ => v.x3

def stepVert (v : BoxVert) (d : Nat) : BoxVert :=
  match d with
  | 0 => ⟨v.x0 + 1, v.x1, v.x2, v.x3⟩
  | 1 => ⟨v.x0, v.x1 + 1, v.x2, v.x3⟩
  | 2 => ⟨v.x0, v.x1, v.x2 + 1, v.x3⟩
  | _ => ⟨v.x0, v.x1, v.x2, v.x3 + 1⟩

def decVert (v : BoxVert) (d : Nat) : BoxVert :=
  match d with
  | 0 => ⟨v.x0 - 1, v.x1, v.x2, v.x3⟩
  | 1 => ⟨v.x0, v.x1 - 1, v.x2, v.x3⟩
  | 2 => ⟨v.x0, v.x1, v.x2 - 1, v.x3⟩
  | _ => ⟨v.x0, v.x1, v.x2, v.x3 - 1⟩

def rodTreeEdge? (L : Nat) (v : BoxVert) : Option BoxEdge :=
  if v.x0 = L - 1 ∧ v.x1 = L - 1 ∧ v.x2 = L - 1 ∧ v.x3 = L - 1 then
    none
  else
    let b := (v.x0 % 2) + 2 * (v.x1 % 2) + 4 * (v.x2 % 2) + 8 * (v.x3 % 2)
    let d := muMap b
    if vertCoord v d + 1 < L then
      some ⟨v, d⟩
    else
      if v.x0 + 1 < L then some ⟨v, 0⟩
      else if v.x1 + 1 < L then some ⟨v, 1⟩
      else if v.x2 + 1 < L then some ⟨v, 2⟩
      else if v.x3 + 1 < L then some ⟨v, 3⟩
      else none

def isTreeEdge (L : Nat) (e : BoxEdge) : Bool :=
  rodTreeEdge? L e.v == some e

def rodTree (L : Nat) : List BoxEdge :=
  (allBoxVerts L).filterMap (rodTreeEdge? L)

def inBox (L : Nat) (v : BoxVert) : Prop :=
  v.x0 < L ∧ v.x1 < L ∧ v.x2 < L ∧ v.x3 < L

def isBoxEdge (L : Nat) (e : BoxEdge) : Prop :=
  inBox L e.v ∧ e.d < 4 ∧ vertCoord e.v e.d + 1 < L

def boxTop (L : Nat) : BoxVert :=
  ⟨L - 1, L - 1, L - 1, L - 1⟩

def sumCoords (v : BoxVert) : Nat :=
  v.x0 + v.x1 + v.x2 + v.x3

def edgeTarget (e : BoxEdge) : BoxVert :=
  stepVert e.v e.d

theorem mem_allBoxVerts (L : Nat) (v : BoxVert) :
    v ∈ allBoxVerts L ↔ inBox L v := by
  rcases v with ⟨a, b, c, d⟩
  simp only [allBoxVerts, inBox, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, d', hd, h⟩
    cases h
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩

private theorem nodup_flatMap_disjoint {α β : Type} (f : α → List β)
    (hf : ∀ a, (f a).Nodup)
    (hdisj : ∀ a₁ a₂ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) :
    ∀ l : List α, l.Nodup → (l.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x, nodup_flatMap_disjoint f hf hdisj xs hnd.2, ?_⟩
    intro b hb1 b2 hb2
    rw [List.mem_flatMap] at hb2
    rcases hb2 with ⟨y, hy, hby⟩
    intro hbeq
    subst hbeq
    have hxy := hdisj x y b hb1 hby
    subst hxy
    exact hnd.1 hy

theorem allBoxVerts_nodup (L : Nat) : (allBoxVerts L).Nodup := by
  unfold allBoxVerts
  apply nodup_flatMap_disjoint
  · intro a
    apply nodup_flatMap_disjoint
    · intro b
      apply nodup_flatMap_disjoint
      · intro c
        exact List.nodup_range.map (f := fun d => BoxVert.mk a b c d)
          (fun d1 d2 h hab => by cases hab; exact h rfl)
      · intro c₁ c₂ v hv₁ hv₂
        simp [List.mem_map] at hv₁ hv₂
        rcases hv₁ with ⟨d₁, _, h₁⟩
        rcases hv₂ with ⟨d₂, _, h₂⟩
        rw [← h₁] at h₂
        cases h₂; rfl
      · exact List.nodup_range
    · intro b₁ b₂ v hv₁ hv₂
      simp [List.mem_flatMap, List.mem_map] at hv₁ hv₂
      rcases hv₁ with ⟨c₁, _, d₁, _, h₁⟩
      rcases hv₂ with ⟨c₂, _, d₂, _, h₂⟩
      rw [← h₁] at h₂
      cases h₂; rfl
    · exact List.nodup_range
  · intro a₁ a₂ v hv₁ hv₂
    simp [List.mem_flatMap, List.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨b₁, _, c₁, _, d₁, _, h₁⟩
    rcases hv₂ with ⟨b₂, _, c₂, _, d₂, _, h₂⟩
    rw [← h₁] at h₂
    cases h₂; rfl
  · exact List.nodup_range

private theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat)
    (hk : ∀ a, (f a).length = k) :
    ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | x :: xs => by
    simp [List.flatMap_cons, List.length_append, hk x, length_flatMap_const f k hk xs,
          Nat.succ_mul, Nat.add_comm]

theorem allBoxVerts_length (L : Nat) : (allBoxVerts L).length = L ^ 4 := by
  unfold allBoxVerts
  rw [length_flatMap_const _ (L * (L * L))]
  · rw [List.length_range]
    have hp : L ^ 4 = L * (L * (L * L)) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hp]
  · intro a
    rw [length_flatMap_const _ (L * L)]
    · rw [List.length_range]
    · intro b
      rw [length_flatMap_const _ L]
      · rw [List.length_range]
      · intro c
        simp [List.length_map, List.length_range]

theorem mem_allBoxEdges (L : Nat) (e : BoxEdge) :
    e ∈ allBoxEdges L ↔ isBoxEdge L e := by
  rcases e with ⟨v, d⟩
  simp only [allBoxEdges, List.mem_flatMap, mem_allBoxVerts, isBoxEdge]
  constructor
  · rintro ⟨u, hu, heu⟩
    simp only [List.mem_append] at heu
    rcases heu with ((h0 | h1) | h2) | h3
    · split at h0 <;> simp at h0; rcases h0 with ⟨rfl, rfl⟩; exact ⟨hu, by omega, by simpa [vertCoord]⟩
    · split at h1 <;> simp at h1; rcases h1 with ⟨rfl, rfl⟩; exact ⟨hu, by omega, by simpa [vertCoord]⟩
    · split at h2 <;> simp at h2; rcases h2 with ⟨rfl, rfl⟩; exact ⟨hu, by omega, by simpa [vertCoord]⟩
    · split at h3 <;> simp at h3; rcases h3 with ⟨rfl, rfl⟩; exact ⟨hu, by omega, by simpa [vertCoord]⟩
  · rintro ⟨hv, hd, hlt⟩
    refine ⟨v, hv, ?_⟩
    simp only [List.mem_append]
    match d with
    | 0 => left; left; left; simp [vertCoord] at hlt; simp [hlt]
    | 1 => left; left; right; simp [vertCoord] at hlt; simp [hlt]
    | 2 => left; right; simp [vertCoord] at hlt; simp [hlt]
    | 3 => right; simp [vertCoord] at hlt; simp [hlt]
    | _ + 4 => omega

theorem allBoxEdges_nodup (L : Nat) : (allBoxEdges L).Nodup := by
  unfold allBoxEdges
  apply nodup_flatMap_disjoint
  · intro v
    have h0 : (if v.x0 + 1 < L then [BoxEdge.mk v 0] else []).Nodup := by split <;> simp
    have h1 : (if v.x1 + 1 < L then [BoxEdge.mk v 1] else []).Nodup := by split <;> simp
    have h2 : (if v.x2 + 1 < L then [BoxEdge.mk v 2] else []).Nodup := by split <;> simp
    have h3 : (if v.x3 + 1 < L then [BoxEdge.mk v 3] else []).Nodup := by split <;> simp
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨h0, h1, ?_⟩, h2, ?_⟩, h3, ?_⟩
    · intro x hx1 y hy2; split at hx1 <;> split at hy2 <;> simp at hx1 hy2; subst hx1 hy2; simp
    · intro x hx12 y hy3
      simp only [List.mem_append] at hx12
      rcases hx12 with hx0 | hx1
      · split at hx0 <;> split at hy3 <;> simp at hx0 hy3; subst hx0 hy3; simp
      · split at hx1 <;> split at hy3 <;> simp at hx1 hy3; subst hx1 hy3; simp
    · intro x hx123 y hy3
      simp only [List.mem_append] at hx123
      rcases hx123 with (hx0 | hx1) | hx2
      · split at hx0 <;> split at hy3 <;> simp at hx0 hy3; subst hx0 hy3; simp
      · split at hx1 <;> split at hy3 <;> simp at hx1 hy3; subst hx1 hy3; simp
      · split at hx2 <;> split at hy3 <;> simp at hx2 hy3; subst hx2 hy3; simp
  · intro v₁ v₂ e he₁ he₂
    simp only [List.mem_append] at he₁ he₂
    have hv₁ : e.v = v₁ := by
      rcases he₁ with ((h | h) | h) | h <;> split at h <;> simp at h <;> subst h <;> rfl
    have hv₂ : e.v = v₂ := by
      rcases he₂ with ((h | h) | h) | h <;> split at h <;> simp at h <;> subst h <;> rfl
    rw [← hv₁, ← hv₂]
  · exact allBoxVerts_nodup L

private theorem muMap_lt_4 (b : Nat) : muMap b < 4 := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => simp [muMap]
  | _ + 15 => simp [muMap]

theorem rodTreeEdge_props (L : Nat) (v : BoxVert) (e : BoxEdge)
    (h : rodTreeEdge? L v = some e) :
    e.v = v ∧ e.d < 4 ∧ vertCoord v e.d + 1 < L := by
  unfold rodTreeEdge? at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · rename_i hlt; injection h with he; cases he; exact ⟨rfl, muMap_lt_4 _, hlt⟩
    · split at h
      · rename_i h0; injection h with he; cases he; exact ⟨rfl, by simp, by simpa [vertCoord]⟩
      · split at h
        · rename_i h1; injection h with he; cases he; exact ⟨rfl, by simp, by simpa [vertCoord]⟩
        · split at h
          · rename_i h2; injection h with he; cases he; exact ⟨rfl, by simp, by simpa [vertCoord]⟩
          · split at h
            · rename_i h3; injection h with he; cases he; exact ⟨rfl, by simp, by simpa [vertCoord]⟩
            · contradiction

theorem rodTreeEdge_eq_none_iff (L : Nat) (_hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v) :
    rodTreeEdge? L v = none ↔ v = boxTop L := by
  rcases v with ⟨x0, x1, x2, x3⟩
  rcases hv with ⟨hx0, hx1, hx2, hx3⟩
  dsimp only [inBox] at hx0 hx1 hx2 hx3
  unfold rodTreeEdge? boxTop
  split
  · rename_i htop; dsimp only at htop; simp [htop]
  · rename_i hntop
    dsimp only at hntop ⊢
    constructor
    · intro hnone
      split at hnone
      · contradiction
      · split at hnone
        · contradiction
        · split at hnone
          · contradiction
          · split at hnone
            · contradiction
            · split at hnone
              · contradiction
              · exfalso; apply hntop; exact ⟨by omega, by omega, by omega, by omega⟩
    · intro htop; cases htop; exfalso; apply hntop; simp

theorem mem_rodTree (L : Nat) (e : BoxEdge) :
    e ∈ rodTree L ↔ isBoxEdge L e ∧ isTreeEdge L e = true := by
  unfold rodTree isTreeEdge
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, hve⟩
    have hv_box := (mem_allBoxVerts L v).mp hv
    have hprops := rodTreeEdge_props L v e hve
    have hev : e.v = v := hprops.1
    subst hev
    exact ⟨⟨hv_box, hprops.2.1, hprops.2.2⟩, by simp [hve]⟩
  · rintro ⟨⟨hv_box, _, _⟩, htree⟩
    simp only [beq_iff_eq] at htree
    exact ⟨e.v, (mem_allBoxVerts L e.v).mpr hv_box, htree⟩

theorem rodTree_subset_allBoxEdges (L : Nat) (e : BoxEdge) (he : e ∈ rodTree L) :
    e ∈ allBoxEdges L := by
  rw [mem_allBoxEdges]
  exact ((mem_rodTree L e).mp he).1

private theorem filterMap_nodup_of_inj {L : Nat} :
    ∀ l : List BoxVert, l.Nodup → (l.filterMap (rodTreeEdge? L)).Nodup
  | [], _ => List.nodup_nil
  | v :: vs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases h : rodTreeEdge? L v with
    | none => exact filterMap_nodup_of_inj vs hnd.2
    | some e =>
      rw [List.nodup_cons]
      refine ⟨?_, filterMap_nodup_of_inj vs hnd.2⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨u, hu, hue⟩
      have hv := (rodTreeEdge_props L v e h).1
      have hu2 := (rodTreeEdge_props L u e hue).1
      rw [← hv, hu2] at hnd
      exact hnd.1 hu

theorem rodTree_nodup (L : Nat) : (rodTree L).Nodup :=
  filterMap_nodup_of_inj (allBoxVerts L) (allBoxVerts_nodup L)

private theorem filterMap_length_eq_filter {α β : Type} (f : α → Option β) (p : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome = p a) →
      (l.filterMap f).length = (l.filter p).length
  | [], _ => rfl
  | x :: xs, hx => by
    have hx0 := hx x List.mem_cons_self
    have hxs := filterMap_length_eq_filter f p xs (fun a ha => hx a (List.mem_cons_of_mem x ha))
    simp only [List.filterMap_cons, List.filter_cons]
    cases hfx : f x with
    | none => rw [hfx] at hx0; simp only [Option.isSome_none] at hx0; rw [← hx0]; exact hxs
    | some b => rw [hfx] at hx0; simp only [Option.isSome_some] at hx0; rw [← hx0]; simp [hxs]

private theorem filter_neq_length {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, l.Nodup → a ∈ l → (l.filter (· != a)).length = l.length - 1
  | [], _, ha => by simp at ha
  | x :: xs, hnd, ha => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hnot : x ∉ xs := hnd.1
      have hfilt : xs.filter (· != x) = xs := by
        clear hnd ha
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hyx : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
          have hys : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
          simp [hyx, ihy hys]
      simp [hfilt]
    · have hne : (x != a) = true := bne_iff_ne.mpr hxa
      have haxs : a ∈ xs := by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      have ih := filter_neq_length a xs hnd.2 haxs
      have hpos : 0 < xs.length := by
        cases xs with
        | nil => simp at haxs
        | cons _ _ => simp
      simp only [hne, ↓reduceIte, List.length_cons]
      omega

/-- Exact cardinality of `rodTree L`: `L^4 - 1` for every `L >= 1`. -/
theorem rodTree_length (L : Nat) (hL : 1 ≤ L) :
    (rodTree L).length = L ^ 4 - 1 := by
  unfold rodTree
  have hfm : ((allBoxVerts L).filterMap (rodTreeEdge? L)).length =
      ((allBoxVerts L).filter (fun v => v != boxTop L)).length := by
    apply filterMap_length_eq_filter
    intro v hv
    have hv_box := (mem_allBoxVerts L v).mp hv
    cases h : rodTreeEdge? L v with
    | none =>
      have htop := (rodTreeEdge_eq_none_iff L hL v hv_box).mp h
      subst htop; simp
    | some e =>
      have hntop : v ≠ boxTop L := by
        intro htop
        have hnone := (rodTreeEdge_eq_none_iff L hL v hv_box).mpr htop
        rw [hnone] at h; contradiction
      simp [hntop]
  rw [hfm]
  have htop_mem : boxTop L ∈ allBoxVerts L := by
    rw [mem_allBoxVerts]; simp only [boxTop, inBox]; omega
  rw [filter_neq_length (boxTop L) (allBoxVerts L) (allBoxVerts_nodup L) htop_mem, allBoxVerts_length]

/-- Every box edge strictly advances `sumCoords` by 1 and keeps target in `[0, L-1]^4`. -/
theorem stepVert_inBox_and_sum (L : Nat) (e : BoxEdge) (he : isBoxEdge L e) :
    inBox L (edgeTarget e) ∧ sumCoords (edgeTarget e) = sumCoords e.v + 1 := by
  rcases e with ⟨⟨x0, x1, x2, x3⟩, d⟩
  rcases he with ⟨⟨h0, h1, h2, h3⟩, hd, hlt⟩
  dsimp only [inBox, vertCoord] at h0 h1 h2 h3 hlt
  revert hd hlt
  match d with
  | 0 => intro _ hlt; simp only [edgeTarget, stepVert, inBox, sumCoords]; exact ⟨⟨by omega, h1, h2, h3⟩, by omega⟩
  | 1 => intro _ hlt; simp only [edgeTarget, stepVert, inBox, sumCoords]; exact ⟨⟨h0, by omega, h2, h3⟩, by omega⟩
  | 2 => intro _ hlt; simp only [edgeTarget, stepVert, inBox, sumCoords]; exact ⟨⟨h0, h1, by omega, h3⟩, by omega⟩
  | 3 => intro _ hlt; simp only [edgeTarget, stepVert, inBox, sumCoords]; exact ⟨⟨h0, h1, h2, by omega⟩, by omega⟩
  | _ + 4 => intro hd _; dsimp only at hd; omega

def edgeConnects (e : BoxEdge) (u w : BoxVert) : Prop :=
  (e.v = u ∧ edgeTarget e = w) ∨ (e.v = w ∧ edgeTarget e = u)

inductive TreeWalk (L : Nat) : BoxVert → BoxVert → List BoxEdge → Prop where
  | nil (u : BoxVert) : TreeWalk L u u []
  | cons {u m w : BoxVert} {e : BoxEdge} {es : List BoxEdge} :
      e ∈ rodTree L → edgeConnects e u m → TreeWalk L m w es → TreeWalk L u w (e :: es)

theorem TreeWalk.append {L : Nat} {u m w : BoxVert} {es₁ es₂ : List BoxEdge}
    (h1 : TreeWalk L u m es₁) (h2 : TreeWalk L m w es₂) :
    TreeWalk L u w (es₁ ++ es₂) := by
  induction h1 with
  | nil _ => exact h2
  | cons he hconn _ ih => exact TreeWalk.cons he hconn (ih h2)

theorem TreeWalk.reverse {L : Nat} {u w : BoxVert} {es : List BoxEdge}
    (h : TreeWalk L u w es) : TreeWalk L w u es.reverse := by
  induction h with
  | nil _ => exact TreeWalk.nil _
  | @cons u' m' _ e' _ he hconn _ ih =>
    simp only [List.reverse_cons]
    have hconn_rev : edgeConnects e' m' u' := by
      rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩
      · left; exact ⟨h1, h2⟩
    exact TreeWalk.append ih (TreeWalk.cons he hconn_rev (TreeWalk.nil _))

private theorem sumCoords_le_top (L : Nat) (_hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v) :
    sumCoords v ≤ 4 * (L - 1) := by
  rcases hv with ⟨h0, h1, h2, h3⟩
  simp only [sumCoords]; omega

private theorem exists_walk_to_top_aux (L : Nat) (hL : 1 ≤ L) :
    ∀ k : Nat, ∀ v : BoxVert, inBox L v → 4 * (L - 1) - sumCoords v = k →
      ∃ es : List BoxEdge, TreeWalk L v (boxTop L) es
  | 0, v, hv, hk => by
    have hle := sumCoords_le_top L hL v hv
    rcases v with ⟨x0, x1, x2, x3⟩
    rcases hv with ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2 h3
    simp only [sumCoords] at hle hk
    have htop : BoxVert.mk x0 x1 x2 x3 = boxTop L := by
      simp only [boxTop]
      have : x0 = L - 1 ∧ x1 = L - 1 ∧ x2 = L - 1 ∧ x3 = L - 1 := by omega
      simp [this]
    rw [htop]
    exact ⟨[], TreeWalk.nil _⟩
  | k + 1, v, hv, hk => by
    have hntop : v ≠ boxTop L := by
      intro htop; rw [htop] at hk; simp [boxTop, sumCoords] at hk; omega
    cases hopt : rodTreeEdge? L v with
    | none => exact absurd ((rodTreeEdge_eq_none_iff L hL v hv).mp hopt) hntop
    | some e =>
      have hprops := rodTreeEdge_props L v e hopt
      have he_mem : e ∈ rodTree L := by
        rw [mem_rodTree]
        have hev := hprops.1
        refine ⟨⟨hev ▸ hv, hprops.2.1, hev ▸ hprops.2.2⟩, ?_⟩
        simp [isTreeEdge, hev, hopt]
      have hbox_e : isBoxEdge L e := ((mem_rodTree L e).mp he_mem).1
      have hstep := stepVert_inBox_and_sum L e hbox_e
      have hev : e.v = v := hprops.1
      have hk_next : 4 * (L - 1) - sumCoords (edgeTarget e) = k := by
        rw [hstep.2, hev]; omega
      rcases exists_walk_to_top_aux L hL k (edgeTarget e) hstep.1 hk_next with ⟨es, hwalk⟩
      exact ⟨e :: es, TreeWalk.cons he_mem (Or.inl ⟨hev, rfl⟩) hwalk⟩

/-- Universal spanning theorem: for ALL `L >= 2`, any two vertices in `[0, L-1]^4`
    are connected by a walk in `rodTree L`. -/
theorem rodTree_spans_all_vertices (L : Nat) (hL : 2 ≤ L) (u w : BoxVert)
    (hu : inBox L u) (hw : inBox L w) :
    ∃ es : List BoxEdge, TreeWalk L u w es := by
  have hL1 : 1 ≤ L := by omega
  rcases exists_walk_to_top_aux L hL1 (4 * (L - 1) - sumCoords u) u hu rfl with ⟨es1, hw1⟩
  rcases exists_walk_to_top_aux L hL1 (4 * (L - 1) - sumCoords w) w hw rfl with ⟨es2, hw2⟩
  exact ⟨es1 ++ es2.reverse, TreeWalk.append hw1 (TreeWalk.reverse hw2)⟩

inductive NonBacktrackingWalk (L : Nat) : BoxVert → BoxVert → List BoxEdge → Prop where
  | nil (u : BoxVert) : NonBacktrackingWalk L u u []
  | single {u w : BoxVert} {e : BoxEdge} :
      e ∈ rodTree L → edgeConnects e u w → NonBacktrackingWalk L u w [e]
  | step {u m w : BoxVert} {e₁ e₂ : BoxEdge} {es : List BoxEdge} :
      e₁ ∈ rodTree L → edgeConnects e₁ u m → e₁ ≠ e₂ →
      NonBacktrackingWalk L m w (e₂ :: es) →
      NonBacktrackingWalk L u w (e₁ :: e₂ :: es)

def CyclicallyNonBacktrackingClosedWalk (L : Nat) (v : BoxVert) (es : List BoxEdge) : Prop :=
  match es with
  | [] => False
  | e₀ :: rest =>
    NonBacktrackingWalk L v v (e₀ :: rest) ∧ e₀ ≠ (e₀ :: rest).getLast (by simp)

def SimpleCycle (L : Nat) (v : BoxVert) (es : List BoxEdge) : Prop :=
  3 ≤ es.length ∧ CyclicallyNonBacktrackingClosedWalk L v es

private theorem rodTree_edge_sum_step (L : Nat) (e : BoxEdge) (he : e ∈ rodTree L) :
    sumCoords (edgeTarget e) = sumCoords e.v + 1 :=
  (stepVert_inBox_and_sum L e ((mem_rodTree L e).mp he).1).2

private theorem rodTree_unique_outgoing (L : Nat) (e₁ e₂ : BoxEdge)
    (h1 : e₁ ∈ rodTree L) (h2 : e₂ ∈ rodTree L) (hv : e₁.v = e₂.v) :
    e₁ = e₂ := by
  rw [mem_rodTree] at h1 h2
  have h1t : rodTreeEdge? L e₁.v = some e₁ := by simpa [isTreeEdge] using h1.2
  have h2t : rodTreeEdge? L e₂.v = some e₂ := by simpa [isTreeEdge] using h2.2
  rw [hv, h2t] at h1t
  injection h1t with val_eq
  exact val_eq.symm

private theorem edgeConnects_sum_ge (L : Nat) (e : BoxEdge) (he : e ∈ rodTree L)
    (u w : BoxVert) (hc : edgeConnects e u w) (hle : sumCoords u ≤ sumCoords w) :
    e.v = u ∧ edgeTarget e = w := by
  have hsum := rodTree_edge_sum_step L e he
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exfalso; subst h1 h2; omega

private theorem nb_walk_downward_monotone_aux (L : Nat) :
    ∀ {u w : BoxVert} {es' : List BoxEdge},
      NonBacktrackingWalk L u w es' →
      ∀ e₀ es, es' = e₀ :: es → sumCoords w ≥ sumCoords u →
      ∃ m, edgeConnects e₀ u m ∧ e₀.v = u := by
  intro u w es' hwalk
  induction hwalk with
  | nil _ => intro _ _ heq _; cases heq
  | @single u w e he hc =>
    intro e₀ es heq hle
    cases heq
    exact ⟨w, hc, (edgeConnects_sum_ge L e he u w hc hle).1⟩
  | @step u m w e₁ e₂ rest he₁ hc₁ hne hrest ih =>
    intro e₀ es heq hle
    cases heq
    have hsum1 := rodTree_edge_sum_step L e₁ he₁
    rcases hc₁ with ⟨hu, hm⟩ | ⟨hm, hu⟩
    · exact ⟨m, Or.inl ⟨hu, hm⟩, hu⟩
    · have hge_m : sumCoords w ≥ sumCoords m := by subst hu hm; omega
      rcases ih e₂ rest rfl hge_m with ⟨_, _, he₂v⟩
      have heq2 := rodTree_unique_outgoing L e₁ e₂ he₁ (by
        cases hrest with
        | single he2 _ => exact he2
        | step he2 _ _ _ => exact he2) (hm.trans he₂v.symm)
      exact absurd heq2 hne

private theorem nb_walk_downward_monotone (L : Nat) {u w : BoxVert} {e₀ : BoxEdge} {es : List BoxEdge}
    (hwalk : NonBacktrackingWalk L u w (e₀ :: es)) (hle : sumCoords w ≥ sumCoords u) :
    ∃ m, edgeConnects e₀ u m ∧ e₀.v = u :=
  nb_walk_downward_monotone_aux L hwalk e₀ es rfl hle

private theorem nb_walk_last_outgoing_aux (L : Nat) :
    ∀ {u w : BoxVert} {es' : List BoxEdge},
      NonBacktrackingWalk L u w es' →
      ∀ (e : BoxEdge) (r : List BoxEdge), es' = e :: r → sumCoords u ≥ sumCoords w →
        ((e :: r).getLast (by simp)).v = w := by
  intro u w es' hw
  induction hw with
  | nil _ => intro _ _ heq _; cases heq
  | @single u w e he hc =>
    intro e₀ r heq hge2
    cases heq
    simp only [List.getLast_singleton]
    exact (edgeConnects_sum_ge L e he w u (Or.elim hc (fun h => Or.inr h) (fun h => Or.inl h)) hge2).1
  | @step u m w e₁ e₂ rs he₁ hc₁ hne hrest ih2 =>
    intro e₀ r heq hge2
    cases heq
    have hget : (e₁ :: e₂ :: rs).getLast (by simp) = (e₂ :: rs).getLast (by simp) := rfl
    rw [hget]
    by_cases hmge : sumCoords m ≥ sumCoords w
    · exact ih2 e₂ rs rfl hmge
    · have hlt : sumCoords m < sumCoords w := by omega
      have hsum1 := rodTree_edge_sum_step L e₁ he₁
      rcases hc₁ with ⟨hu, hm⟩ | ⟨hm, hu⟩
      · exfalso; subst hu hm; omega
      · rcases nb_walk_downward_monotone L hrest (by omega) with ⟨_, _, he₂v⟩
        have he₂_mem : e₂ ∈ rodTree L := by
          cases hrest with
          | single he2 _ => exact he2
          | step he2 _ _ _ => exact he2
        exact absurd (rodTree_unique_outgoing L e₁ e₂ he₁ he₂_mem (hm.trans he₂v.symm)) hne

/-- Universal acyclicity theorem: for ALL `L >= 2`, `rodTree L` contains NO
    cyclically non-backtracking closed walk. -/
theorem rodTree_acyclic (L : Nat) (_hL : 2 ≤ L) (v : BoxVert) (es : List BoxEdge) :
    ¬ CyclicallyNonBacktrackingClosedWalk L v es := by
  intro hcyc
  cases es with
  | nil => exact hcyc
  | cons e₀ rest =>
    rcases hcyc with ⟨hwalk, hwrap⟩
    have hge : sumCoords v ≥ sumCoords v := Nat.le_refl _
    rcases nb_walk_downward_monotone L hwalk hge with ⟨_, _, he0v⟩
    have hlastv := nb_walk_last_outgoing_aux L hwalk e₀ rest rfl hge
    have he0_mem : e₀ ∈ rodTree L := by
      cases hwalk with
      | single he _ => exact he
      | step he _ _ _ => exact he
    have hlast_mem : (e₀ :: rest).getLast (by simp) ∈ rodTree L := by
      clear hwrap he0v hlastv hge he0_mem
      have aux : ∀ {u w : BoxVert} {es' : List BoxEdge},
          NonBacktrackingWalk L u w es' → ∀ (e : BoxEdge) (r : List BoxEdge),
            es' = e :: r → (e :: r).getLast (by simp) ∈ rodTree L := by
        intro u w es' hw
        induction hw with
        | nil _ => intro _ _ h; cases h
        | single he _ => intro _ _ h; cases h; simpa using he
        | @step _ _ _ _ e₂ rs _ _ _ _ ih =>
          intro e r h; cases h; exact ih e₂ rs rfl
      exact aux hwalk e₀ rest rfl
    have heq := rodTree_unique_outgoing L e₀ ((e₀ :: rest).getLast (by simp))
      he0_mem hlast_mem (he0v.trans hlastv.symm)
    exact hwrap heq

theorem rodTree_no_simple_cycle (L : Nat) (hL : 2 ≤ L) (v : BoxVert) (es : List BoxEdge) :
    ¬ SimpleCycle L v es := by
  intro hsc
  exact rodTree_acyclic L hL v es hsc.2

/-- Master universal spanning-tree theorem for `T_Lambda` on `[0, L-1]^4` for ALL `L >= 2`. -/
theorem rodTree_is_spanning_tree (L : Nat) (hL : 2 ≤ L) :
    (rodTree L).Nodup ∧
    (rodTree L).length = L ^ 4 - 1 ∧
    (∀ e ∈ rodTree L, e ∈ allBoxEdges L) ∧
    (∀ u w, inBox L u → inBox L w → ∃ es, TreeWalk L u w es) ∧
    (∀ v es, ¬ CyclicallyNonBacktrackingClosedWalk L v es) :=
  ⟨ rodTree_nodup L
  , rodTree_length L (by omega)
  , rodTree_subset_allBoxEdges L
  , rodTree_spans_all_vertices L hL
  , rodTree_acyclic L hL
  ⟩


-- ============================================================================
-- SECTION 4: UNIVERSAL-IN-L (L >= 2) <= 12 DYNAMICAL NEIGHBORS THEOREM
-- ============================================================================

def boxPlaqLinks (v : BoxVert) (a b : Nat) : List BoxEdge :=
  [⟨v, a⟩, ⟨stepVert v a, b⟩, ⟨stepVert v b, a⟩, ⟨v, b⟩]

def boxLinkNbrs (L : Nat) (e : BoxEdge) : List BoxEdge :=
  let dirs : List Nat := [0, 1, 2, 3]
  dirs.flatMap fun nu =>
    if nu == e.d then []
    else
      let (a, b) := if e.d < nu then (e.d, nu) else (nu, e.d)
      let fwd :=
        if vertCoord e.v nu + 1 < L then
          (boxPlaqLinks e.v a b).filter (· != e)
        else []
      let bwd :=
        if vertCoord e.v nu > 0 then
          (boxPlaqLinks (decVert e.v nu) a b).filter (· != e)
        else []
      fwd ++ bwd

def maxDynamicalNbrs (L : Nat) : Nat :=
  let dyn := (allBoxEdges L).filter (fun e => !isTreeEdge L e)
  dyn.foldl (fun mx e =>
    let cnt := (boxLinkNbrs L e).foldl (fun c e2 => if !isTreeEdge L e2 then c + 1 else c) 0
    if cnt > mx then cnt else mx
  ) 0

inductive Bnd where
  | top
  | pen
  | int
  deriving DecidableEq

private def bLt1 : Bnd → Bool | .top => false | _ => true
private def bLt2 : Bnd → Bool | .int => true  | _ => false

private def classifyBnd (L x : Nat) : Bnd :=
  if x + 2 < L then .int
  else if x + 1 < L then .pen
  else .top

private theorem bLt1_classify (L x : Nat) :
    bLt1 (classifyBnd L x) = decide (x + 1 < L) := by
  unfold classifyBnd
  by_cases h2 : x + 2 < L
  · have h1 : x + 1 < L := by omega
    simp [h2, bLt1, h1]
  · by_cases h1 : x + 1 < L <;> simp [h2, h1, bLt1]

private theorem bLt2_classify (L x : Nat) :
    bLt2 (classifyBnd L x) = decide (x + 2 < L) := by
  unfold classifyBnd
  by_cases h2 : x + 2 < L
  · simp [h2, bLt2]
  · by_cases h1 : x + 1 < L <;> simp [h2, h1, bLt2]

private def absTreeDir (p0 p1 p2 p3 : Bool) (l0 l1 l2 l3 : Bool) : Option Nat :=
  if !l0 && !l1 && !l2 && !l3 then none
  else
    let b := (if p0 then 1 else 0) + (if p1 then 2 else 0) +
             (if p2 then 4 else 0) + (if p3 then 8 else 0)
    let d := muMap b
    let ld := match d with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3
    if ld then some d
    else if l0 then some 0
    else if l1 then some 1
    else if l2 then some 2
    else if l3 then some 3
    else none

private def absIsTree (p0 p1 p2 p3 l0 l1 l2 l3 : Bool) (d : Nat) : Bool :=
  absTreeDir p0 p1 p2 p3 l0 l1 l2 l3 == some d

/-- Fast Bool-only equivalent of `absIsTree` for rapid kernel evaluation. -/
private def muMapBool (p0 p1 p2 p3 : Bool) : Nat :=
  match p0, p1, p2, p3 with
  | false, false, false, false => 3
  | true,  false, false, false => 1
  | false, true,  false, false => 2
  | true,  true,  false, false => 1
  | false, false, true,  false => 0
  | true,  false, true,  false => 0
  | false, true,  true,  false => 2
  | true,  true,  true,  false => 3
  | false, false, false, true  => 3
  | true,  false, false, true  => 2
  | false, true,  false, true  => 0
  | true,  true,  false, true  => 0
  | false, false, true,  true  => 1
  | true,  false, true,  true  => 2
  | false, true,  true,  true  => 1
  | true,  true,  true,  true  => 3

private theorem muMapBool_eq (p0 p1 p2 p3 : Bool) :
    muMapBool p0 p1 p2 p3 =
      muMap ((if p0 then 1 else 0) + (if p1 then 2 else 0) +
             (if p2 then 4 else 0) + (if p3 then 8 else 0)) := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl

private def isTree0 (p0 p1 p2 p3 l0 l1 l2 l3 : Bool) : Bool :=
  match l0 with
  | false => false
  | true => match muMapBool p0 p1 p2 p3 with
    | 0 => true | 1 => !l1 | 2 => !l2 | _ => !l3

private def isTree1 (p0 p1 p2 p3 l0 l1 l2 l3 : Bool) : Bool :=
  match l1 with
  | false => false
  | true => match muMapBool p0 p1 p2 p3 with
    | 0 => !l0 | 1 => true | 2 => !l0 && !l2 | _ => !l0 && !l3

private def isTree2 (p0 p1 p2 p3 l0 l1 l2 l3 : Bool) : Bool :=
  match l2 with
  | false => false
  | true =>
    let not01 := !l0 && !l1
    match muMapBool p0 p1 p2 p3 with
    | 0 => not01 | 1 => not01 | 2 => true | _ => not01 && !l3

private def isTree3 (p0 p1 p2 p3 l0 l1 l2 l3 : Bool) : Bool :=
  match l3 with
  | false => false
  | true =>
    let not012 := !l0 && !l1 && !l2
    match muMapBool p0 p1 p2 p3 with
    | 0 => not012 | 1 => not012 | 2 => not012 | _ => true

private def fastIsTree (p0 p1 p2 p3 l0 l1 l2 l3 : Bool) (d : Nat) : Bool :=
  match d with
  | 0 => isTree0 p0 p1 p2 p3 l0 l1 l2 l3
  | 1 => isTree1 p0 p1 p2 p3 l0 l1 l2 l3
  | 2 => isTree2 p0 p1 p2 p3 l0 l1 l2 l3
  | _ => isTree3 p0 p1 p2 p3 l0 l1 l2 l3

private theorem fastIsTree_eq_absIsTree (p0 p1 p2 p3 l0 l1 l2 l3 : Bool) (d : Nat) (hd : d < 4) :
    fastIsTree p0 p1 p2 p3 l0 l1 l2 l3 d = absIsTree p0 p1 p2 p3 l0 l1 l2 l3 d := by
  unfold fastIsTree isTree0 isTree1 isTree2 isTree3 absIsTree absTreeDir
  dsimp only
  rw [← muMapBool_eq p0 p1 p2 p3]
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;> rfl

private def b2n (b : Bool) : Nat :=
  match b with | true => 0 | false => 1

private def flipAt (k i : Nat) (b : Bool) : Bool :=
  match k, i with | 0, 0 | 1, 1 | 2, 2 | 3, 3 => !b | _, _ => b

private def setAt (k i : Nat) (v b : Bool) : Bool :=
  match k, i with | 0, 0 | 1, 1 | 2, 2 | 3, 3 => v | _, _ => b

private def getB4 (i : Nat) (a0 a1 a2 a3 : Bool) : Bool :=
  match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private def checkNu (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) (d nu : Nat) : Nat :=
  match Nat.beq nu d with
  | true => 0
  | false =>
    let l0 := bLt1 b0; let l1 := bLt1 b1; let l2 := bLt1 b2; let l3 := bLt1 b3
    let lnu := if nu == 0 then l0 else if nu == 1 then l1 else if nu == 2 then l2 else l3
    let gd := getB4 d (bLt2 b0) (bLt2 b1) (bLt2 b2) (bLt2 b3)
    let gnu := getB4 nu (bLt2 b0) (bLt2 b1) (bLt2 b2) (bLt2 b3)
    let fwd :=
      match lnu with
      | false => 0
      | true =>
        let c1 := b2n (fastIsTree p0 p1 p2 p3 l0 l1 l2 l3 nu)
        let c2 := b2n (fastIsTree (flipAt 0 d p0) (flipAt 1 d p1) (flipAt 2 d p2) (flipAt 3 d p3)
          (setAt 0 d gd l0) (setAt 1 d gd l1) (setAt 2 d gd l2) (setAt 3 d gd l3) nu)
        let c3 := b2n (fastIsTree (flipAt 0 nu p0) (flipAt 1 nu p1) (flipAt 2 nu p2) (flipAt 3 nu p3)
          (setAt 0 nu gnu l0) (setAt 1 nu gnu l1) (setAt 2 nu gnu l2) (setAt 3 nu gnu l3) d)
        c1 + c2 + c3
    let pm0 := flipAt 0 nu p0; let pm1 := flipAt 1 nu p1; let pm2 := flipAt 2 nu p2; let pm3 := flipAt 3 nu p3
    let lm0 := setAt 0 nu true l0; let lm1 := setAt 1 nu true l1; let lm2 := setAt 2 nu true l2; let lm3 := setAt 3 nu true l3
    let b1 := b2n (fastIsTree pm0 pm1 pm2 pm3 lm0 lm1 lm2 lm3 nu)
    let b2 := b2n (fastIsTree pm0 pm1 pm2 pm3 lm0 lm1 lm2 lm3 d)
    let b3 := b2n (fastIsTree (flipAt 0 d pm0) (flipAt 1 d pm1) (flipAt 2 d pm2) (flipAt 3 d pm3)
      (setAt 0 d gd lm0) (setAt 1 d gd lm1) (setAt 2 d gd lm2) (setAt 3 d gd lm3) nu)
    fwd + b1 + b2 + b3

private def absDynNbrCount (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) (d : Nat) : Nat :=
  checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 0 + checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 1 +
  checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 2 + checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 3

private def checkBnds (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) : Bool :=
  let l0 := bLt1 b0; let l1 := bLt1 b1; let l2 := bLt1 b2; let l3 := bLt1 b3
  let okD (d : Nat) (ld : Bool) : Bool :=
    match ld with
    | false => true
    | true =>
      match fastIsTree p0 p1 p2 p3 l0 l1 l2 l3 d with
      | true => true
      | false => Nat.ble (absDynNbrCount p0 p1 p2 p3 b0 b1 b2 b3 d) 12
  okD 0 l0 && okD 1 l1 && okD 2 l2 && okD 3 l3

private def pairScore (lNu tNu cDN cND b1 b2 b3 : Bool) : Nat :=
  (match lNu with
   | false => 0
   | true => b2n tNu + b2n cDN + b2n cND) + b2n b1 + b2n b2 + b2n b3

private def fastCheckBnds (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) : Bool :=
  let l0 := bLt1 b0; let l1 := bLt1 b1; let l2 := bLt1 b2; let l3 := bLt1 b3
  let g0 := bLt2 b0; let g1 := bLt2 b1; let g2 := bLt2 b2; let g3 := bLt2 b3
  let ok0 :=
    match l0 with
    | false => true
    | true =>
      match isTree0 p0 p1 p2 p3 l0 l1 l2 l3 with
      | true => true
      | false =>
        let n1 := pairScore l1 (isTree1 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree1 (!p0) p1 p2 p3 g0 l1 l2 l3) (isTree0 p0 (!p1) p2 p3 l0 g1 l2 l3)
          (isTree1 p0 (!p1) p2 p3 l0 true l2 l3) (isTree0 p0 (!p1) p2 p3 l0 true l2 l3)
          (isTree1 (!p0) (!p1) p2 p3 g0 true l2 l3)
        let n2 := pairScore l2 (isTree2 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree2 (!p0) p1 p2 p3 g0 l1 l2 l3) (isTree0 p0 p1 (!p2) p3 l0 l1 g2 l3)
          (isTree2 p0 p1 (!p2) p3 l0 l1 true l3) (isTree0 p0 p1 (!p2) p3 l0 l1 true l3)
          (isTree2 (!p0) p1 (!p2) p3 g0 l1 true l3)
        let n3 := pairScore l3 (isTree3 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree3 (!p0) p1 p2 p3 g0 l1 l2 l3) (isTree0 p0 p1 p2 (!p3) l0 l1 l2 g3)
          (isTree3 p0 p1 p2 (!p3) l0 l1 l2 true) (isTree0 p0 p1 p2 (!p3) l0 l1 l2 true)
          (isTree3 (!p0) p1 p2 (!p3) g0 l1 l2 true)
        Nat.ble (n1 + n2 + n3) 12
  let ok1 :=
    match l1 with
    | false => true
    | true =>
      match isTree1 p0 p1 p2 p3 l0 l1 l2 l3 with
      | true => true
      | false =>
        let n0 := pairScore l0 (isTree0 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree0 p0 (!p1) p2 p3 l0 g1 l2 l3) (isTree1 (!p0) p1 p2 p3 g0 l1 l2 l3)
          (isTree0 (!p0) p1 p2 p3 true l1 l2 l3) (isTree1 (!p0) p1 p2 p3 true l1 l2 l3)
          (isTree0 (!p0) (!p1) p2 p3 true g1 l2 l3)
        let n2 := pairScore l2 (isTree2 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree2 p0 (!p1) p2 p3 l0 g1 l2 l3) (isTree1 p0 p1 (!p2) p3 l0 l1 g2 l3)
          (isTree2 p0 p1 (!p2) p3 l0 l1 true l3) (isTree1 p0 p1 (!p2) p3 l0 l1 true l3)
          (isTree2 p0 (!p1) (!p2) p3 l0 g1 true l3)
        let n3 := pairScore l3 (isTree3 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree3 p0 (!p1) p2 p3 l0 g1 l2 l3) (isTree1 p0 p1 p2 (!p3) l0 l1 l2 g3)
          (isTree3 p0 p1 p2 (!p3) l0 l1 l2 true) (isTree1 p0 p1 p2 (!p3) l0 l1 l2 true)
          (isTree3 p0 (!p1) p2 (!p3) l0 g1 l2 true)
        Nat.ble (n0 + n2 + n3) 12
  let ok2 :=
    match l2 with
    | false => true
    | true =>
      match isTree2 p0 p1 p2 p3 l0 l1 l2 l3 with
      | true => true
      | false =>
        let n0 := pairScore l0 (isTree0 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree0 p0 p1 (!p2) p3 l0 l1 g2 l3) (isTree2 (!p0) p1 p2 p3 g0 l1 l2 l3)
          (isTree0 (!p0) p1 p2 p3 true l1 l2 l3) (isTree2 (!p0) p1 p2 p3 true l1 l2 l3)
          (isTree0 (!p0) p1 (!p2) p3 true l1 g2 l3)
        let n1 := pairScore l1 (isTree1 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree1 p0 p1 (!p2) p3 l0 l1 g2 l3) (isTree2 p0 (!p1) p2 p3 l0 g1 l2 l3)
          (isTree1 p0 (!p1) p2 p3 l0 true l2 l3) (isTree2 p0 (!p1) p2 p3 l0 true l2 l3)
          (isTree1 p0 (!p1) (!p2) p3 l0 true g2 l3)
        let n3 := pairScore l3 (isTree3 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree3 p0 p1 (!p2) p3 l0 l1 g2 l3) (isTree2 p0 p1 p2 (!p3) l0 l1 l2 g3)
          (isTree3 p0 p1 p2 (!p3) l0 l1 l2 true) (isTree2 p0 p1 p2 (!p3) l0 l1 l2 true)
          (isTree3 p0 p1 (!p2) (!p3) l0 l1 g2 true)
        Nat.ble (n0 + n1 + n3) 12
  let ok3 :=
    match l3 with
    | false => true
    | true =>
      match isTree3 p0 p1 p2 p3 l0 l1 l2 l3 with
      | true => true
      | false =>
        let n0 := pairScore l0 (isTree0 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree0 p0 p1 p2 (!p3) l0 l1 l2 g3) (isTree3 (!p0) p1 p2 p3 g0 l1 l2 l3)
          (isTree0 (!p0) p1 p2 p3 true l1 l2 l3) (isTree3 (!p0) p1 p2 p3 true l1 l2 l3)
          (isTree0 (!p0) p1 p2 (!p3) true l1 l2 g3)
        let n1 := pairScore l1 (isTree1 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree1 p0 p1 p2 (!p3) l0 l1 l2 g3) (isTree3 p0 (!p1) p2 p3 l0 g1 l2 l3)
          (isTree1 p0 (!p1) p2 p3 l0 true l2 l3) (isTree3 p0 (!p1) p2 p3 l0 true l2 l3)
          (isTree1 p0 (!p1) p2 (!p3) l0 true l2 g3)
        let n2 := pairScore l2 (isTree2 p0 p1 p2 p3 l0 l1 l2 l3)
          (isTree2 p0 p1 p2 (!p3) l0 l1 l2 g3) (isTree3 p0 p1 (!p2) p3 l0 l1 g2 l3)
          (isTree2 p0 p1 (!p2) p3 l0 l1 true l3) (isTree3 p0 p1 (!p2) p3 l0 l1 true l3)
          (isTree2 p0 p1 (!p2) (!p3) l0 l1 true g3)
        Nat.ble (n0 + n1 + n2) 12
  ok0 && ok1 && ok2 && ok3

private theorem fastCheckBnds_eq (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) :
    fastCheckBnds p0 p1 p2 p3 b0 b1 b2 b3 = checkBnds p0 p1 p2 p3 b0 b1 b2 b3 := by
  dsimp only [fastCheckBnds, checkBnds, absDynNbrCount, checkNu, pairScore, fastIsTree, flipAt, setAt, getB4]
  simp only [Nat.zero_add, Nat.add_zero]
  rfl

private def allBnd3 (f : Bnd → Bool) : Bool :=
  f .top && f .pen && f .int

private def checkForParity (p0 p1 p2 p3 : Bool) : Bool :=
  allBnd3 fun b0 =>
  allBnd3 fun b1 =>
  allBnd3 fun b2 =>
  allBnd3 fun b3 =>
    fastCheckBnds p0 p1 p2 p3 b0 b1 b2 b3

private theorem p0000 : checkForParity false false false false = true := rfl
private theorem p1000 : checkForParity true  false false false = true := rfl
private theorem p0100 : checkForParity false true  false false = true := rfl
private theorem p1100 : checkForParity true  true  false false = true := rfl
private theorem p0010 : checkForParity false false true  false = true := rfl
private theorem p1010 : checkForParity true  false true  false = true := rfl
private theorem p0110 : checkForParity false true  true  false = true := rfl
private theorem p1110 : checkForParity true  true  true  false = true := rfl
private theorem p0001 : checkForParity false false false true  = true := rfl
private theorem p1001 : checkForParity true  false false true  = true := rfl
private theorem p0101 : checkForParity false true  false true  = true := rfl
private theorem p1101 : checkForParity true  true  false true  = true := rfl
private theorem p0011 : checkForParity false false true  true  = true := rfl
private theorem p1011 : checkForParity true  false true  true  = true := rfl
private theorem p0111 : checkForParity false true  true  true  = true := rfl
private theorem p1111 : checkForParity true  true  true  true  = true := rfl

private theorem allBnd3_true {f : Bnd → Bool} (h : allBnd3 f = true) (b : Bnd) : f b = true := by
  unfold allBnd3 at h
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private theorem checkBnds_all (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) :
    checkBnds p0 p1 p2 p3 b0 b1 b2 b3 = true := by
  have hp : checkForParity p0 p1 p2 p3 = true := by
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3
    · exact p0000
    · exact p0001
    · exact p0010
    · exact p0011
    · exact p0100
    · exact p0101
    · exact p0110
    · exact p0111
    · exact p1000
    · exact p1001
    · exact p1010
    · exact p1011
    · exact p1100
    · exact p1101
    · exact p1110
    · exact p1111
  rw [← fastCheckBnds_eq]
  exact allBnd3_true (allBnd3_true (allBnd3_true (allBnd3_true hp b0) b1) b2) b3

private theorem absDynNbrCount_le_12 (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) (d : Nat)
    (hd : d < 4)
    (hl : (if d == 0 then bLt1 b0 else if d == 1 then bLt1 b1 else if d == 2 then bLt1 b2 else bLt1 b3) = true)
    (hnt : absIsTree p0 p1 p2 p3 (bLt1 b0) (bLt1 b1) (bLt1 b2) (bLt1 b3) d = false) :
    absDynNbrCount p0 p1 p2 p3 b0 b1 b2 b3 d ≤ 12 := by
  rw [← fastIsTree_eq_absIsTree p0 p1 p2 p3 (bLt1 b0) (bLt1 b1) (bLt1 b2) (bLt1 b3) d hd] at hnt
  have h := checkBnds_all p0 p1 p2 p3 b0 b1 b2 b3
  dsimp only [checkBnds] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · simp at hl; rw [hl] at hnt; simp [hl, hnt] at h0; exact h0
  · simp at hl; rw [hl] at hnt; simp [hl, hnt] at h1; exact h1
  · simp at hl; rw [hl] at hnt; simp [hl, hnt] at h2; exact h2
  · simp at hl; rw [hl] at hnt; simp [hl, hnt] at h3; exact h3

private theorem rodTree_eq_absTreeDir (L : Nat) (hL : 1 ≤ L) (u : BoxVert) (hu : inBox L u) :
    (rodTreeEdge? L u).map (·.d) =
      absTreeDir (decide (u.x0 % 2 = 1)) (decide (u.x1 % 2 = 1))
                 (decide (u.x2 % 2 = 1)) (decide (u.x3 % 2 = 1))
                 (decide (u.x0 + 1 < L)) (decide (u.x1 + 1 < L))
                 (decide (u.x2 + 1 < L)) (decide (u.x3 + 1 < L)) := by
  rcases hu with ⟨h0, h1, h2, h3⟩
  unfold rodTreeEdge? absTreeDir
  have ht : (u.x0 = L - 1 ∧ u.x1 = L - 1 ∧ u.x2 = L - 1 ∧ u.x3 = L - 1) ↔
      (!decide (u.x0 + 1 < L) && !decide (u.x1 + 1 < L) &&
       !decide (u.x2 + 1 < L) && !decide (u.x3 + 1 < L)) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
  split
  · rename_i htop; have htop2 := ht.mp htop; simp [htop2]
  · rename_i hntop
    have hntop2 : (!decide (u.x0 + 1 < L) && !decide (u.x1 + 1 < L) &&
        !decide (u.x2 + 1 < L) && !decide (u.x3 + 1 < L)) = false := by
      cases hc : (!decide (u.x0 + 1 < L) && !decide (u.x1 + 1 < L) &&
          !decide (u.x2 + 1 < L) && !decide (u.x3 + 1 < L))
      · rfl
      · exact absurd (ht.mpr hc) hntop
    simp only [hntop2, Bool.false_eq_true, ↓reduceIte]
    have hb_eq : (if decide (u.x0 % 2 = 1) then 1 else 0) +
        (if decide (u.x1 % 2 = 1) then 2 else 0) +
        (if decide (u.x2 % 2 = 1) then 4 else 0) +
        (if decide (u.x3 % 2 = 1) then 8 else 0) =
        u.x0 % 2 + 2 * (u.x1 % 2) + 4 * (u.x2 % 2) + 8 * (u.x3 % 2) := by
      by_cases c0 : u.x0 % 2 = 1 <;> by_cases c1 : u.x1 % 2 = 1 <;>
        by_cases c2 : u.x2 % 2 = 1 <;> by_cases c3 : u.x3 % 2 = 1 <;>
        simp [c0, c1, c2, c3] <;> omega
    rw [hb_eq]
    let b := u.x0 % 2 + 2 * (u.x1 % 2) + 4 * (u.x2 % 2) + 8 * (u.x3 % 2)
    have hld : (match muMap b with
      | 0 => decide (u.x0 + 1 < L)
      | 1 => decide (u.x1 + 1 < L)
      | 2 => decide (u.x2 + 1 < L)
      | _ => decide (u.x3 + 1 < L)) = decide (vertCoord u (muMap b) + 1 < L) := by
      have hm := muMap_lt_4 b
      match hmu : muMap b with
      | 0 => simp [vertCoord]
      | 1 => simp [vertCoord]
      | 2 => simp [vertCoord]
      | 3 => simp [vertCoord]
      | _ + 4 => rw [hmu] at hm; omega
    change Option.map (fun (x : BoxEdge) => x.d)
        (if vertCoord u (muMap b) + 1 < L then some (BoxEdge.mk u (muMap b))
         else if u.x0 + 1 < L then some (BoxEdge.mk u 0)
         else if u.x1 + 1 < L then some (BoxEdge.mk u 1)
         else if u.x2 + 1 < L then some (BoxEdge.mk u 2)
         else if u.x3 + 1 < L then some (BoxEdge.mk u 3)
         else none) =
      if (match muMap b with
          | 0 => decide (u.x0 + 1 < L) | 1 => decide (u.x1 + 1 < L)
          | 2 => decide (u.x2 + 1 < L) | _ => decide (u.x3 + 1 < L)) then some (muMap b)
      else if decide (u.x0 + 1 < L) then some 0
      else if decide (u.x1 + 1 < L) then some 1
      else if decide (u.x2 + 1 < L) then some 2
      else if decide (u.x3 + 1 < L) then some 3
      else none
    rw [hld]
    by_cases hm : vertCoord u (muMap b) + 1 < L
    · simp [hm]
    · by_cases hu0 : u.x0 + 1 < L
      · simp [hm, hu0]
      · by_cases hu1 : u.x1 + 1 < L
        · simp [hm, hu0, hu1]
        · by_cases hu2 : u.x2 + 1 < L
          · simp [hm, hu0, hu1, hu2]
          · by_cases hu3 : u.x3 + 1 < L <;> simp [hm, hu0, hu1, hu2, hu3]

private theorem isTreeEdge_eq_absIsTree (L : Nat) (hL : 1 ≤ L) (u : BoxVert) (hu : inBox L u)
    (k : Nat) (_hk : k < 4) :
    isTreeEdge L ⟨u, k⟩ =
      absIsTree (decide (u.x0 % 2 = 1)) (decide (u.x1 % 2 = 1))
                (decide (u.x2 % 2 = 1)) (decide (u.x3 % 2 = 1))
                (decide (u.x0 + 1 < L)) (decide (u.x1 + 1 < L))
                (decide (u.x2 + 1 < L)) (decide (u.x3 + 1 < L)) k := by
  unfold isTreeEdge absIsTree
  rw [← rodTree_eq_absTreeDir L hL u hu]
  cases h : rodTreeEdge? L u with
  | none => simp
  | some e =>
    have hev := (rodTreeEdge_props L u e h).1
    rcases e with ⟨ev, ed⟩
    simp only at hev
    subst hev
    simp only [Option.map_some]
    by_cases hdk : ed = k
    · subst hdk; simp
    · have hne : (some (BoxEdge.mk ev ed) : Option BoxEdge) ≠ some (BoxEdge.mk ev k) :=
        fun h => hdk (by cases h; rfl)
      have hne2 : (some ed : Option Nat) ≠ some k := fun h => hdk (by cases h; rfl)
      rw [beq_false_of_ne hne, beq_false_of_ne hne2]

private theorem mod2_succ_decide (x : Nat) :
    decide ((x + 1) % 2 = 1) = !decide (x % 2 = 1) := by
  by_cases h : x % 2 = 1
  · have h1 : (x + 1) % 2 ≠ 1 := by omega
    simp [h, h1]
  · have h1 : (x + 1) % 2 = 1 := by omega
    simp [h, h1]

private theorem mod2_pred_decide (x : Nat) (hx : 0 < x) :
    decide ((x - 1) % 2 = 1) = !decide (x % 2 = 1) := by
  by_cases h : x % 2 = 1
  · have h1 : (x - 1) % 2 ≠ 1 := by omega
    simp [h, h1]
  · have h1 : (x - 1) % 2 = 1 := by omega
    simp [h, h1]

private def step_plaq_fwd (v : BoxVert) (d nu : Nat) : List BoxEdge :=
  [⟨v, nu⟩, ⟨stepVert v d, nu⟩, ⟨stepVert v nu, d⟩]

private def step_plaq_bwd (v : BoxVert) (d nu : Nat) : List BoxEdge :=
  [⟨decVert v nu, nu⟩, ⟨decVert v nu, d⟩, ⟨stepVert (decVert v nu) d, nu⟩]

private theorem filter_three_count (a b c : BoxEdge) (q : BoxEdge → Bool) :
    ([a, b, c].filter q).length =
      (if q a then 1 else 0) + (if q b then 1 else 0) + (if q c then 1 else 0) := by
  simp only [List.filter_cons, List.filter_nil]
  cases q a <;> cases q b <;> cases q c <;> simp

private theorem fwd_filter_length (v : BoxVert) (d nu : Nat) (hd : d < 4) (hnu : nu < 4)
    (hne : nu ≠ d) (q : BoxEdge → Bool) :
    let (a, b) := if d < nu then (d, nu) else (nu, d)
    ((boxPlaqLinks v a b).filter (· != ⟨v, d⟩) |>.filter q).length =
      ((step_plaq_fwd v d nu).filter q).length := by
  dsimp only
  rcases v with ⟨x0, x1, x2, x3⟩
  revert hd hnu hne
  match d, nu with
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 =>
    intro _ _ _
    simp [boxPlaqLinks, step_plaq_fwd, stepVert, bne]
    simp only [filter_three_count]; omega
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => intro _ _ hne; exact absurd rfl hne
  | _ + 4, _ => intro hd _ _; omega
  | _, _ + 4 => intro _ hnu _; omega

private theorem bwd_filter_length (v : BoxVert) (d nu : Nat) (hd : d < 4) (hnu : nu < 4)
    (hne : nu ≠ d) (hgt : vertCoord v nu > 0) (q : BoxEdge → Bool) :
    let (a, b) := if d < nu then (d, nu) else (nu, d)
    ((boxPlaqLinks (decVert v nu) a b).filter (· != ⟨v, d⟩) |>.filter q).length =
      ((step_plaq_bwd v d nu).filter q).length := by
  dsimp only
  rcases v with ⟨x0, x1, x2, x3⟩
  revert hd hnu hne hgt
  match d, nu with
  | 1, 0 | 2, 0 | 3, 0 =>
    intro _ _ _ hgt; simp only [vertCoord] at hgt
    have hn0 : x0 - 1 ≠ x0 := by omega
    have ha0 : x0 - 1 + 1 = x0 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn0, ha0]
    simp only [filter_three_count]; omega
  | 0, 1 | 2, 1 | 3, 1 =>
    intro _ _ _ hgt; simp only [vertCoord] at hgt
    have hn1 : x1 - 1 ≠ x1 := by omega
    have ha1 : x1 - 1 + 1 = x1 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn1, ha1]
    simp only [filter_three_count]; omega
  | 0, 2 | 1, 2 | 3, 2 =>
    intro _ _ _ hgt; simp only [vertCoord] at hgt
    have hn2 : x2 - 1 ≠ x2 := by omega
    have ha2 : x2 - 1 + 1 = x2 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn2, ha2]
    simp only [filter_three_count]; omega
  | 0, 3 | 1, 3 | 2, 3 =>
    intro _ _ _ hgt; simp only [vertCoord] at hgt
    have hn3 : x3 - 1 ≠ x3 := by omega
    have ha3 : x3 - 1 + 1 = x3 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn3, ha3]
    simp only [filter_three_count]; omega
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => intro _ _ hne _; exact absurd rfl hne
  | _ + 4, _ => intro hd _ _ _; omega
  | _, _ + 4 => intro _ hnu _ _; omega

private theorem stepVert_inBox_coord (L : Nat) (v : BoxVert) (hv : inBox L v) (k : Nat)
    (hk : k < 4) (hlt : vertCoord v k + 1 < L) :
    inBox L (stepVert v k) := by
  rcases hv with ⟨h0, h1, h2, h3⟩
  match k with
  | 0 => simp [vertCoord] at hlt; simp [stepVert, inBox]; omega
  | 1 => simp [vertCoord] at hlt; simp [stepVert, inBox]; omega
  | 2 => simp [vertCoord] at hlt; simp [stepVert, inBox]; omega
  | 3 => simp [vertCoord] at hlt; simp [stepVert, inBox]; omega
  | _ + 4 => omega

private theorem decVert_inBox_coord (L : Nat) (v : BoxVert) (hv : inBox L v) (k : Nat) (hk : k < 4) :
    inBox L (decVert v k) := by
  rcases hv with ⟨h0, h1, h2, h3⟩
  match k with
  | 0 => simp [decVert, inBox]; omega
  | 1 => simp [decVert, inBox]; omega
  | 2 => simp [decVert, inBox]; omega
  | 3 => simp [decVert, inBox]; omega
  | _ + 4 => omega

private theorem step_dec_inBox_coord (L : Nat) (v : BoxVert) (hv : inBox L v)
    (d nu : Nat) (hd : d < 4) (hnu : nu < 4) (hne : nu ≠ d) (hlt : vertCoord v d + 1 < L) :
    inBox L (stepVert (decVert v nu) d) := by
  have hdec := decVert_inBox_coord L v hv nu hnu
  have hlt2 : vertCoord (decVert v nu) d + 1 < L := by
    match d, nu with
    | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 =>
      simpa [decVert, vertCoord] using hlt
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hne
    | _ + 4, _ => omega
    | _, _ + 4 => omega
  exact stepVert_inBox_coord L (decVert v nu) hdec d hd hlt2

private theorem isTreeEdge_step_eq (L : Nat) (hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v)
    (d k : Nat) (hd : d < 4) (hk : k < 4) (hltd : vertCoord v d + 1 < L) :
    let p0 := decide (v.x0 % 2 = 1); let p1 := decide (v.x1 % 2 = 1)
    let p2 := decide (v.x2 % 2 = 1); let p3 := decide (v.x3 % 2 = 1)
    let l0 := bLt1 (classifyBnd L v.x0); let l1 := bLt1 (classifyBnd L v.x1)
    let l2 := bLt1 (classifyBnd L v.x2); let l3 := bLt1 (classifyBnd L v.x3)
    let gd := getB4 d (bLt2 (classifyBnd L v.x0)) (bLt2 (classifyBnd L v.x1))
      (bLt2 (classifyBnd L v.x2)) (bLt2 (classifyBnd L v.x3))
    isTreeEdge L ⟨stepVert v d, k⟩ =
      fastIsTree (flipAt 0 d p0) (flipAt 1 d p1) (flipAt 2 d p2) (flipAt 3 d p3)
                 (setAt 0 d gd l0) (setAt 1 d gd l1) (setAt 2 d gd l2) (setAt 3 d gd l3) k := by
  have hs := stepVert_inBox_coord L v hv d hd hltd
  rw [isTreeEdge_eq_absIsTree L hL (stepVert v d) hs k hk,
      ← fastIsTree_eq_absIsTree _ _ _ _ _ _ _ _ k hk]
  revert hd hltd
  match d with
  | 0 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify, flipAt, setAt, getB4]
  | 1 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify, flipAt, setAt, getB4]
  | 2 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify, flipAt, setAt, getB4]
  | 3 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify, flipAt, setAt, getB4]
  | _ + 4 => intro hd _; omega

private theorem isTreeEdge_dec_eq (L : Nat) (hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v)
    (nu k : Nat) (hnu : nu < 4) (hk : k < 4) (hgt : vertCoord v nu > 0) :
    let p0 := decide (v.x0 % 2 = 1); let p1 := decide (v.x1 % 2 = 1)
    let p2 := decide (v.x2 % 2 = 1); let p3 := decide (v.x3 % 2 = 1)
    let l0 := bLt1 (classifyBnd L v.x0); let l1 := bLt1 (classifyBnd L v.x1)
    let l2 := bLt1 (classifyBnd L v.x2); let l3 := bLt1 (classifyBnd L v.x3)
    isTreeEdge L ⟨decVert v nu, k⟩ =
      fastIsTree (flipAt 0 nu p0) (flipAt 1 nu p1) (flipAt 2 nu p2) (flipAt 3 nu p3)
                 (setAt 0 nu true l0) (setAt 1 nu true l1) (setAt 2 nu true l2) (setAt 3 nu true l3) k := by
  have hdec := decVert_inBox_coord L v hv nu hnu
  rw [isTreeEdge_eq_absIsTree L hL (decVert v nu) hdec k hk,
      ← fastIsTree_eq_absIsTree _ _ _ _ _ _ _ _ k hk]
  rcases hv with ⟨h0, h1, h2, h3⟩
  revert hnu hgt
  match nu with
  | 0 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x0 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x0 hgt, hx, bLt1_classify, flipAt, setAt]
  | 1 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x1 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x1 hgt, hx, bLt1_classify, flipAt, setAt]
  | 2 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x2 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x2 hgt, hx, bLt1_classify, flipAt, setAt]
  | 3 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x3 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x3 hgt, hx, bLt1_classify, flipAt, setAt]
  | _ + 4 => intro hnu _; omega

private theorem isTreeEdge_step_dec_eq (L : Nat) (hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v)
    (d nu : Nat) (hd : d < 4) (hnu : nu < 4) (hne : nu ≠ d)
    (hltd : vertCoord v d + 1 < L) (hgt : vertCoord v nu > 0) :
    let p0 := decide (v.x0 % 2 = 1); let p1 := decide (v.x1 % 2 = 1)
    let p2 := decide (v.x2 % 2 = 1); let p3 := decide (v.x3 % 2 = 1)
    let l0 := bLt1 (classifyBnd L v.x0); let l1 := bLt1 (classifyBnd L v.x1)
    let l2 := bLt1 (classifyBnd L v.x2); let l3 := bLt1 (classifyBnd L v.x3)
    let gd := getB4 d (bLt2 (classifyBnd L v.x0)) (bLt2 (classifyBnd L v.x1))
      (bLt2 (classifyBnd L v.x2)) (bLt2 (classifyBnd L v.x3))
    let pm0 := flipAt 0 nu p0; let pm1 := flipAt 1 nu p1
    let pm2 := flipAt 2 nu p2; let pm3 := flipAt 3 nu p3
    let lm0 := setAt 0 nu true l0; let lm1 := setAt 1 nu true l1
    let lm2 := setAt 2 nu true l2; let lm3 := setAt 3 nu true l3
    isTreeEdge L ⟨stepVert (decVert v nu) d, nu⟩ =
      fastIsTree (flipAt 0 d pm0) (flipAt 1 d pm1) (flipAt 2 d pm2) (flipAt 3 d pm3)
                 (setAt 0 d gd lm0) (setAt 1 d gd lm1) (setAt 2 d gd lm2) (setAt 3 d gd lm3) nu := by
  have hsd := step_dec_inBox_coord L v hv d nu hd hnu hne hltd
  rw [isTreeEdge_eq_absIsTree L hL (stepVert (decVert v nu) d) hsd nu hnu,
      ← fastIsTree_eq_absIsTree _ _ _ _ _ _ _ _ nu hnu]
  rcases hv with ⟨h0, h1, h2, h3⟩
  revert hd hnu hne hltd hgt
  match d, nu with
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 =>
    intro _ _ _ _ hgt
    simp [vertCoord] at hgt
    have hx0 : decide (v.x0 - 1 + 1 < L) = true := by simp; omega
    have hx1 : decide (v.x1 - 1 + 1 < L) = true := by simp; omega
    have hx2 : decide (v.x2 - 1 + 1 < L) = true := by simp; omega
    have hx3 : decide (v.x3 - 1 + 1 < L) = true := by simp; omega
    simp [stepVert, decVert, mod2_succ_decide, mod2_pred_decide, hgt,
          hx0, hx1, hx2, hx3, bLt1_classify, bLt2_classify, flipAt, setAt, getB4]
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => intro _ _ hne _ _; exact absurd rfl hne
  | _ + 4, _ => intro hd _ _ _ _; omega
  | _, _ + 4 => intro _ hnu _ _ _; omega

private def nuNbrs (L : Nat) (v : BoxVert) (d nu : Nat) : List BoxEdge :=
  if nu == d then []
  else
    let (a, b) := if d < nu then (d, nu) else (nu, d)
    let fwd := if vertCoord v nu + 1 < L then (boxPlaqLinks v a b).filter (· != ⟨v, d⟩) else []
    let bwd := if vertCoord v nu > 0 then (boxPlaqLinks (decVert v nu) a b).filter (· != ⟨v, d⟩) else []
    fwd ++ bwd

private theorem nuNbrs_eq (L : Nat) (v : BoxVert) (d nu : Nat) (hne : nu ≠ d) :
    nuNbrs L v d nu =
      (if vertCoord v nu + 1 < L then
        (boxPlaqLinks v (if d < nu then d else nu) (if d < nu then nu else d)).filter (· != ⟨v, d⟩) else []) ++
      (if vertCoord v nu > 0 then
        (boxPlaqLinks (decVert v nu) (if d < nu then d else nu) (if d < nu then nu else d)).filter (· != ⟨v, d⟩) else []) := by
  unfold nuNbrs
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : d < nu <;> simp [hlt]

private theorem if4_bLt1_eq (L : Nat) (v : BoxVert) (nu : Nat) (hnu : nu < 4) :
    (match nu with
     | 0 => bLt1 (classifyBnd L v.x0)
     | 1 => bLt1 (classifyBnd L v.x1)
     | 2 => bLt1 (classifyBnd L v.x2)
     | _ => bLt1 (classifyBnd L v.x3)) =
      decide (vertCoord v nu + 1 < L) := by
  rcases (by omega : nu = 0 ∨ nu = 1 ∨ nu = 2 ∨ nu = 3) with rfl | rfl | rfl | rfl <;>
    simp [vertCoord, bLt1_classify]

private theorem if4_if_bLt1_eq (L : Nat) (v : BoxVert) (nu : Nat) (hnu : nu < 4) :
    (if nu == 0 then bLt1 (classifyBnd L v.x0)
     else if nu == 1 then bLt1 (classifyBnd L v.x1)
     else if nu == 2 then bLt1 (classifyBnd L v.x2)
     else bLt1 (classifyBnd L v.x3)) =
      decide (vertCoord v nu + 1 < L) := by
  rcases (by omega : nu = 0 ∨ nu = 1 ∨ nu = 2 ∨ nu = 3) with rfl | rfl | rfl | rfl <;>
    simp [vertCoord, bLt1_classify]

private theorem filter_nu_le_checkNu (L : Nat) (hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v)
    (d nu : Nat) (hd : d < 4) (hnu : nu < 4) (hltd : vertCoord v d + 1 < L) :
    let p0 := decide (v.x0 % 2 = 1); let p1 := decide (v.x1 % 2 = 1)
    let p2 := decide (v.x2 % 2 = 1); let p3 := decide (v.x3 % 2 = 1)
    let b0 := classifyBnd L v.x0; let b1 := classifyBnd L v.x1
    let b2 := classifyBnd L v.x2; let b3 := classifyBnd L v.x3
    ((nuNbrs L v d nu).filter (fun e2 => !isTreeEdge L e2)).length ≤
      checkNu p0 p1 p2 p3 b0 b1 b2 b3 d nu := by
  dsimp only
  by_cases hne : nu = d
  · subst hne; unfold checkNu; simp [nuNbrs]
  · have hbeq_f : Nat.beq nu d = false := by
      cases h : Nat.beq nu d with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hne
    rw [nuNbrs_eq L v d nu hne]
    simp only [List.filter_append, List.length_append]
    unfold checkNu
    dsimp only
    rw [hbeq_f]
    dsimp only
    have hltnu_eq := if4_if_bLt1_eq L v nu hnu
    simp only [hltnu_eq]
    have h_assoc : ∀ a b c e : Nat, a + b + c + e = a + (b + c + e) := fun _ _ _ _ => by omega
    rw [h_assoc]
    apply Nat.add_le_add
    · by_cases hltnu : vertCoord v nu + 1 < L
      · simp only [hltnu, decide_true]
        have hc1 : isTreeEdge L ⟨v, nu⟩ =
            fastIsTree (decide (v.x0 % 2 = 1)) (decide (v.x1 % 2 = 1))
                       (decide (v.x2 % 2 = 1)) (decide (v.x3 % 2 = 1))
                       (bLt1 (classifyBnd L v.x0)) (bLt1 (classifyBnd L v.x1))
                       (bLt1 (classifyBnd L v.x2)) (bLt1 (classifyBnd L v.x3)) nu := by
          rw [isTreeEdge_eq_absIsTree L hL v hv nu hnu,
              ← fastIsTree_eq_absIsTree _ _ _ _ _ _ _ _ nu hnu,
              bLt1_classify, bLt1_classify, bLt1_classify, bLt1_classify]
        have hc2 := isTreeEdge_step_eq L hL v hv d nu hd hnu hltd
        have hc3 := isTreeEdge_step_eq L hL v hv nu d hnu hd hltnu
        dsimp only at hc2 hc3
        have hfl := fwd_filter_length v d nu hd hnu hne (fun e2 => !isTreeEdge L e2)
        dsimp only at hfl
        by_cases hlt : d < nu <;> simp only [hlt, ↓reduceIte] at hfl ⊢ <;>
          (rw [hfl]; unfold step_plaq_fwd; rw [filter_three_count, hc1, hc2, hc3];
           unfold b2n;
           cases fastIsTree (decide (v.x0 % 2 = 1)) _ _ _ _ _ _ _ nu <;>
           cases fastIsTree _ _ _ _ _ _ _ _ nu <;>
           cases fastIsTree _ _ _ _ _ _ _ _ d <;> simp)
      · simp [hltnu]
    · by_cases hgt : vertCoord v nu > 0
      · simp only [hgt, ↓reduceIte]
        have hbl := bwd_filter_length v d nu hd hnu hne hgt (fun e2 => !isTreeEdge L e2)
        dsimp only at hbl
        have hd1 := isTreeEdge_dec_eq L hL v hv nu nu hnu hnu hgt
        have hd2 := isTreeEdge_dec_eq L hL v hv nu d hnu hd hgt
        have hd3 := isTreeEdge_step_dec_eq L hL v hv d nu hd hnu hne hltd hgt
        dsimp only at hd1 hd2 hd3
        by_cases hlt : d < nu <;> simp only [hlt, ↓reduceIte] at hbl ⊢ <;>
          (rw [hbl]; unfold step_plaq_bwd; rw [filter_three_count, hd1, hd2, hd3];
           unfold b2n;
           cases fastIsTree _ _ _ _ _ _ _ _ nu <;>
           cases fastIsTree _ _ _ _ _ _ _ _ d <;>
           cases fastIsTree _ _ _ _ _ _ _ _ nu <;> simp <;> omega)
      · simp [hgt]

/-- Universal-in-L (`L >= 2`) dynamical neighbor bound:
    Every dynamical edge in `[0, L-1]^4` has `<= 12` dynamical neighbors. -/
theorem boxLinkNbrs_dyn_le_12 (L : Nat) (hL : 2 ≤ L) (e : BoxEdge)
    (he : isBoxEdge L e) (hdyn : isTreeEdge L e = false) :
    ((boxLinkNbrs L e).filter (fun e2 => !isTreeEdge L e2)).length ≤ 12 := by
  have hL1 : 1 ≤ L := by omega
  rcases e with ⟨v, d⟩
  rcases he with ⟨hv, hd, hltd⟩
  unfold boxLinkNbrs
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (((nuNbrs L v d 0 ++ (nuNbrs L v d 1 ++ (nuNbrs L v d 2 ++ nuNbrs L v d 3))).filter
    (fun e2 => !isTreeEdge L e2)).length ≤ 12)
  simp only [List.filter_append, List.length_append]
  have hn0 := filter_nu_le_checkNu L hL1 v hv d 0 hd (by omega) hltd
  have hn1 := filter_nu_le_checkNu L hL1 v hv d 1 hd (by omega) hltd
  have hn2 := filter_nu_le_checkNu L hL1 v hv d 2 hd (by omega) hltd
  have hn3 := filter_nu_le_checkNu L hL1 v hv d 3 hd (by omega) hltd
  dsimp only at hn0 hn1 hn2 hn3
  have hnt_abs : absIsTree (decide (v.x0 % 2 = 1)) (decide (v.x1 % 2 = 1))
      (decide (v.x2 % 2 = 1)) (decide (v.x3 % 2 = 1))
      (bLt1 (classifyBnd L v.x0)) (bLt1 (classifyBnd L v.x1))
      (bLt1 (classifyBnd L v.x2)) (bLt1 (classifyBnd L v.x3)) d = false := by
    rw [bLt1_classify, bLt1_classify, bLt1_classify, bLt1_classify,
        ← isTreeEdge_eq_absIsTree L hL1 v hv d hd]
    exact hdyn
  have hlt_abs : (if d == 0 then bLt1 (classifyBnd L v.x0)
      else if d == 1 then bLt1 (classifyBnd L v.x1)
      else if d == 2 then bLt1 (classifyBnd L v.x2)
      else bLt1 (classifyBnd L v.x3)) = true := by
    rw [if4_if_bLt1_eq L v d hd]
    exact decide_eq_true hltd
  have h12 := absDynNbrCount_le_12
    (decide (v.x0 % 2 = 1)) (decide (v.x1 % 2 = 1))
    (decide (v.x2 % 2 = 1)) (decide (v.x3 % 2 = 1))
    (classifyBnd L v.x0) (classifyBnd L v.x1)
    (classifyBnd L v.x2) (classifyBnd L v.x3) d hd hlt_abs hnt_abs
  unfold absDynNbrCount at h12
  omega

private theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := List.Pairwise.filter p h

private theorem vertCoord_stepVert_self (v : BoxVert) (a : Nat) (ha : a < 4) :
    vertCoord (stepVert v a) a = vertCoord v a + 1 := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    simp [stepVert, vertCoord]

private theorem vertCoord_stepVert_ne (v : BoxVert) (a k : Nat) (ha : a < 4) (hk : k < 4) (hne : k ≠ a) :
    vertCoord (stepVert v a) k = vertCoord v k := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | rfl

private theorem vertCoord_decVert_self (v : BoxVert) (a : Nat) (ha : a < 4) :
    vertCoord (decVert v a) a = vertCoord v a - 1 := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    simp [decVert, vertCoord]

private theorem vertCoord_decVert_ne (v : BoxVert) (a k : Nat) (ha : a < 4) (hk : k < 4) (hne : k ≠ a) :
    vertCoord (decVert v a) k = vertCoord v k := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | rfl

private theorem stepVert_decVert_self (v : BoxVert) (a : Nat) (ha : a < 4) (hgt : vertCoord v a > 0) :
    stepVert (decVert v a) a = v := by
  rcases v with ⟨x0, x1, x2, x3⟩
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    (simp [vertCoord] at hgt; simp [stepVert, decVert]; omega)

private theorem stepVert_ne_self (v : BoxVert) (a : Nat) (ha : a < 4) : stepVert v a ≠ v := by
  intro h
  have h1 := congrArg (fun u => vertCoord u a) h
  rw [vertCoord_stepVert_self v a ha] at h1
  omega

private theorem stepVert_inj_comm (v : BoxVert) (a b : Nat) (ha : a < 4) (hb : b < 4) (hne : a ≠ b) :
    stepVert v a ≠ stepVert v b := by
  intro h
  have h1 := congrArg (fun u => vertCoord u a) h
  rw [vertCoord_stepVert_self v a ha, vertCoord_stepVert_ne v b a hb ha hne] at h1
  omega

private theorem boxPlaqLinks_nodup (u : BoxVert) (a b : Nat) (ha : a < 4) (hb : b < 4) (hne : a ≠ b) :
    (boxPlaqLinks u a b).Nodup := by
  unfold boxPlaqLinks
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
             not_false_eq_true, and_true, not_or]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h; exact stepVert_ne_self u a ha (congrArg BoxEdge.v h).symm
  · intro h; exact stepVert_ne_self u b hb (congrArg BoxEdge.v h).symm
  · intro h; exact hne (congrArg BoxEdge.d h)
  · intro h; exact hne.symm (congrArg BoxEdge.d h)
  · intro h; exact stepVert_ne_self u a ha (congrArg BoxEdge.v h)
  · intro h; exact hne (congrArg BoxEdge.d h)

private theorem boxNbrs_dir (L : Nat) (v : BoxVert) (d0 nu0 : Nat)
    (hd0 : d0 < 4) (hnu0 : nu0 < 4) (hne : nu0 ≠ d0) (f : BoxEdge)
    (hf : f ∈ nuNbrs L v d0 nu0) :
    (f.d = nu0 ∨ (f.d = d0 ∧ vertCoord f.v nu0 ≠ vertCoord v nu0)) ∧
    (∀ k < 4, k ≠ nu0 → k ≠ d0 → vertCoord f.v k = vertCoord v k) := by
  rw [nuNbrs_eq L v d0 nu0 hne, List.mem_append] at hf
  have h_pair : ∀ (a b : Nat), ((a = d0 ∧ b = nu0) ∨ (a = nu0 ∧ b = d0)) →
      ∀ (u : BoxVert), (u = v ∨ (u = decVert v nu0 ∧ vertCoord v nu0 > 0)) →
      f ∈ (boxPlaqLinks u a b).filter (· != ⟨v, d0⟩) →
      (f.d = nu0 ∨ (f.d = d0 ∧ vertCoord f.v nu0 ≠ vertCoord v nu0)) ∧
      (∀ k < 4, k ≠ nu0 → k ≠ d0 → vertCoord f.v k = vertCoord v k) := by
    intro a b hab u hu hmem
    simp only [List.mem_filter, bne_iff_ne, ne_eq, boxPlaqLinks, List.mem_cons,
               List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨hf_m, hf_ne⟩
    have hu_k : ∀ k < 4, k ≠ nu0 → vertCoord u k = vertCoord v k := by
      intro k hk hknu
      rcases hu with hu_eq | ⟨hu_eq, _⟩
      · rw [hu_eq]
      · rw [hu_eq]; exact vertCoord_decVert_ne v nu0 k hnu0 hk hknu
    rcases hf_m with rfl | rfl | rfl | rfl <;> dsimp only
    · refine ⟨?_, fun k hk hknu _ => hu_k k hk hknu⟩
      rcases hab with ⟨ha, _⟩ | ⟨ha, _⟩
      · right; refine ⟨ha, ?_⟩
        rcases hu with hu_eq | ⟨hu_eq, _⟩
        · exact absurd (by rw [hu_eq, ha]) hf_ne
        · rw [hu_eq, vertCoord_decVert_self v nu0 hnu0]; omega
      · left; exact ha
    · refine ⟨?_, fun k hk hknu _ => ?_⟩
      · rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact hb
        · right; refine ⟨hb, ?_⟩
          rcases hu with hu_eq | ⟨hu_eq, hgt⟩
          · rw [hu_eq, ha, vertCoord_stepVert_self v nu0 hnu0]; omega
          · exfalso; apply hf_ne; rw [hu_eq, ha, hb, stepVert_decVert_self v nu0 hnu0 hgt]
      · have ha : a < 4 := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hka : k ≠ a := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        rw [vertCoord_stepVert_ne u a k ha hk hka, hu_k k hk hknu]
    · refine ⟨?_, fun k hk hknu _ => ?_⟩
      · rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · right; refine ⟨ha, ?_⟩
          rcases hu with hu_eq | ⟨hu_eq, hgt⟩
          · rw [hu_eq, hb, vertCoord_stepVert_self v nu0 hnu0]; omega
          · exfalso; apply hf_ne; rw [hu_eq, hb, ha, stepVert_decVert_self v nu0 hnu0 hgt]
        · left; exact ha
      · have hb : b < 4 := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hkb : k ≠ b := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        rw [vertCoord_stepVert_ne u b k hb hk hkb, hu_k k hk hknu]
    · refine ⟨?_, fun k hk hknu _ => hu_k k hk hknu⟩
      rcases hab with ⟨_, hb⟩ | ⟨_, hb⟩
      · left; exact hb
      · right; refine ⟨hb, ?_⟩
        rcases hu with hu_eq | ⟨hu_eq, _⟩
        · exact absurd (by rw [hu_eq, hb]) hf_ne
        · rw [hu_eq, vertCoord_decVert_self v nu0 hnu0]; omega
  have hab : (if d0 < nu0 then d0 else nu0) = d0 ∧ (if d0 < nu0 then nu0 else d0) = nu0 ∨
             (if d0 < nu0 then d0 else nu0) = nu0 ∧ (if d0 < nu0 then nu0 else d0) = d0 := by
    by_cases hlt : d0 < nu0 <;> simp [hlt]
  rcases hf with hf | hf
  · by_cases hcond : vertCoord v nu0 + 1 < L
    · simp only [hcond, ↓reduceIte] at hf
      exact h_pair _ _ hab v (Or.inl rfl) hf
    · simp only [hcond, ↓reduceIte, List.not_mem_nil] at hf
  · by_cases hgt : vertCoord v nu0 > 0
    · simp only [hgt, ↓reduceIte] at hf
      exact h_pair _ _ hab (decVert v nu0) (Or.inr ⟨rfl, hgt⟩) hf
    · simp only [hgt, ↓reduceIte, List.not_mem_nil] at hf

private theorem nuNbrs_nodup (L : Nat) (v : BoxVert) (d nu : Nat) (hd : d < 4) (hnu : nu < 4) :
    (nuNbrs L v d nu).Nodup := by
  by_cases hne : nu = d
  · subst hne; simp [nuNbrs]
  · rw [nuNbrs_eq L v d nu hne, List.nodup_append]
    have h_ab : (if d < nu then d else nu) < 4 ∧ (if d < nu then nu else d) < 4 ∧
        (if d < nu then d else nu) ≠ (if d < nu then nu else d) := by
      by_cases hlt : d < nu <;> simp [hlt, hd, hnu, hne, Ne.symm hne]
    refine ⟨?_, ?_, ?_⟩
    · by_cases h1 : vertCoord v nu + 1 < L
      · simp only [h1, ↓reduceIte]
        exact nodup_filter _ (boxPlaqLinks_nodup v _ _ h_ab.1 h_ab.2.1 h_ab.2.2)
      · simp only [h1, ↓reduceIte, List.nodup_nil]
    · by_cases h2 : vertCoord v nu > 0
      · simp only [h2, ↓reduceIte]
        exact nodup_filter _ (boxPlaqLinks_nodup (decVert v nu) _ _ h_ab.1 h_ab.2.1 h_ab.2.2)
      · simp only [h2, ↓reduceIte, List.nodup_nil]
    · intro f1 hf1 f2 hf2 heq
      subst heq
      by_cases h1 : vertCoord v nu + 1 < L
      · by_cases h2 : vertCoord v nu > 0
        · simp only [h1, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq, boxPlaqLinks,
                     List.mem_cons, List.not_mem_nil, or_false] at hf1
          simp only [h2, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq, boxPlaqLinks,
                     List.mem_cons, List.not_mem_nil, or_false] at hf2
          have hf1_ge : vertCoord f1.v nu ≥ vertCoord v nu := by
            rcases hf1.1 with rfl | rfl | rfl | rfl <;> dsimp only
            · omega
            · by_cases h : (if d < nu then d else nu) = nu
              · rw [h, vertCoord_stepVert_self v nu hnu]; omega
              · rw [vertCoord_stepVert_ne v _ nu h_ab.1 hnu (Ne.symm h)]; omega
            · by_cases h : (if d < nu then nu else d) = nu
              · rw [h, vertCoord_stepVert_self v nu hnu]; omega
              · rw [vertCoord_stepVert_ne v _ nu h_ab.2.1 hnu (Ne.symm h)]; omega
            · omega
          have hf2_lt : vertCoord f1.v nu < vertCoord v nu := by
            have hab : (if d < nu then d else nu) = d ∧ (if d < nu then nu else d) = nu ∨
                       (if d < nu then d else nu) = nu ∧ (if d < nu then nu else d) = d := by
              by_cases hlt : d < nu <;> simp [hlt]
            rcases hf2.1 with h | h | h | h
            · rw [h]; simp only [vertCoord_decVert_self v nu hnu]; omega
            · rw [h]; dsimp only
              rcases hab with ⟨ha, _⟩ | ⟨ha, hb⟩
              · rw [ha, vertCoord_stepVert_ne (decVert v nu) d nu hd hnu hne, vertCoord_decVert_self v nu hnu]; omega
              · rw [ha, hb, stepVert_decVert_self v nu hnu h2] at h; exact absurd h hf2.2
            · rw [h]; dsimp only
              rcases hab with ⟨ha, hb⟩ | ⟨_, hb⟩
              · rw [hb, ha, stepVert_decVert_self v nu hnu h2] at h; exact absurd h hf2.2
              · rw [hb, vertCoord_stepVert_ne (decVert v nu) d nu hd hnu hne, vertCoord_decVert_self v nu hnu]; omega
            · rw [h]; simp only [vertCoord_decVert_self v nu hnu]; omega
          omega
        · simp only [h2, ↓reduceIte, List.not_mem_nil] at hf2
      · simp only [h1, ↓reduceIte, List.not_mem_nil] at hf1

private theorem nuNbrs_disj (L : Nat) (v : BoxVert) (d nu1 nu2 : Nat)
    (hd : d < 4) (hnu1 : nu1 < 4) (hnu2 : nu2 < 4) (hne12 : nu1 ≠ nu2)
    (f : BoxEdge) (hf1 : f ∈ nuNbrs L v d nu1) (hf2 : f ∈ nuNbrs L v d nu2) : False := by
  by_cases h1d : nu1 = d
  · subst h1d; simp [nuNbrs] at hf1
  by_cases h2d : nu2 = d
  · subst h2d; simp [nuNbrs] at hf2
  have p1 := boxNbrs_dir L v d nu1 hd hnu1 h1d f hf1
  have p2 := boxNbrs_dir L v d nu2 hd hnu2 h2d f hf2
  rcases p1.1 with hd1 | ⟨hd1, hc1⟩
  · rcases p2.1 with hd2 | ⟨hd2, _⟩
    · exact hne12 (hd1.symm.trans hd2)
    · exact h1d (hd1.symm.trans hd2)
  · rcases p2.1 with hd2 | ⟨_, _⟩
    · exact h2d (hd2.symm.trans hd1)
    · exact hc1 (p2.2 nu1 hnu1 hne12 h1d)

/-- Universal `Nodup` of `boxLinkNbrs L e` (no neighbor edge is double-counted). -/
theorem boxLinkNbrs_nodup (L : Nat) (e : BoxEdge) (he : isBoxEdge L e) :
    (boxLinkNbrs L e).Nodup := by
  rcases e with ⟨v, d⟩
  rcases he with ⟨_, hd, _⟩
  unfold boxLinkNbrs
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (nuNbrs L v d 0 ++ (nuNbrs L v d 1 ++ (nuNbrs L v d 2 ++ nuNbrs L v d 3))).Nodup
  have h_nodup_23 : (nuNbrs L v d 2 ++ nuNbrs L v d 3).Nodup :=
    List.nodup_append.mpr ⟨nuNbrs_nodup L v d 2 hd (by decide), nuNbrs_nodup L v d 3 hd (by decide),
      fun f1 hf1 f2 hf2 heq => nuNbrs_disj L v d 2 3 hd (by decide) (by decide) (by decide) f1 hf1 (heq ▸ hf2)⟩
  have h_nodup_123 : (nuNbrs L v d 1 ++ (nuNbrs L v d 2 ++ nuNbrs L v d 3)).Nodup := by
    rw [List.nodup_append]
    refine ⟨nuNbrs_nodup L v d 1 hd (by decide), h_nodup_23, ?_⟩
    intro f1 hf1 f2 hf23 heq
    subst heq
    rw [List.mem_append] at hf23
    rcases hf23 with hf2 | hf3
    · exact nuNbrs_disj L v d 1 2 hd (by decide) (by decide) (by decide) f1 hf1 hf2
    · exact nuNbrs_disj L v d 1 3 hd (by decide) (by decide) (by decide) f1 hf1 hf3
  rw [List.nodup_append]
  refine ⟨nuNbrs_nodup L v d 0 hd (by decide), h_nodup_123, ?_⟩
  intro f0 hf0 f2 hf123 heq
  subst heq
  rw [List.mem_append, List.mem_append] at hf123
  rcases hf123 with hf1 | hf2 | hf3
  · exact nuNbrs_disj L v d 0 1 hd (by decide) (by decide) (by decide) f0 hf0 hf1
  · exact nuNbrs_disj L v d 0 2 hd (by decide) (by decide) (by decide) f0 hf0 hf2
  · exact nuNbrs_disj L v d 0 3 hd (by decide) (by decide) (by decide) f0 hf0 hf3

private theorem foldl_count_eq_filter_length {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : Nat),
      l.foldl (fun c x => if p x then c + 1 else c) acc = acc + (l.filter p).length
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    cases h : p x
    · simp [foldl_count_eq_filter_length p xs acc]
    · simp [foldl_count_eq_filter_length p xs (acc + 1)]; omega

private theorem foldl_max_le (bound : Nat) (f : BoxEdge → Nat) :
    ∀ (l : List BoxEdge) (init : Nat),
      init ≤ bound → (∀ e ∈ l, f e ≤ bound) →
      l.foldl (fun mx e => if f e > mx then f e else mx) init ≤ bound
  | [], init, hinit, _ => hinit
  | e :: es, init, hinit, hmem => by
    simp only [List.foldl_cons]
    apply foldl_max_le bound f es _
    · have he := hmem e List.mem_cons_self; split <;> omega
    · intro e2 he2; exact hmem e2 (List.mem_cons_of_mem e he2)

/-- Universal-in-L (`L >= 2`): `maxDynamicalNbrs L <= 12` for ALL `L >= 2`. -/
theorem maxDynamicalNbrs_universal (L : Nat) (hL : 2 ≤ L) :
    maxDynamicalNbrs L ≤ 12 := by
  unfold maxDynamicalNbrs
  apply foldl_max_le 12
  · omega
  · intro e he
    rw [List.mem_filter] at he
    rcases he with ⟨he_box, he_dyn⟩
    simp only [Bool.not_eq_true'] at he_dyn
    rw [mem_allBoxEdges] at he_box
    rw [foldl_count_eq_filter_length (fun e2 => !isTreeEdge L e2) (boxLinkNbrs L e) 0, Nat.zero_add]
    exact boxLinkNbrs_dyn_le_12 L hL e he_box he_dyn


-- ============================================================================
-- SECTION 5: CLOSED-POLYMER Z_2 PARITY & BARTA SPECTRAL GAP (lambda_1 >= 3)
-- ============================================================================

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def countOdd : List Nat → Nat
  | [] => 0
  | x :: xs => (if x % 2 = 1 then 1 else 0) + countOdd xs

theorem sumList_mod2_eq_countOdd_mod2 (l : List Nat) :
    sumList l % 2 = countOdd l % 2 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, countOdd]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with h0 | h1
    · rw [h0]; simp; omega
    · rw [h1]; simp; omega

/-- Any degree sequence summing to 4*n forces an EVEN number of odd-degree links (Z_2 parity). -/
theorem odd_degree_links_even (degs : List Nat) (n : Nat) (hsum : sumList degs = 4 * n) :
    countOdd degs % 2 = 0 := by
  have h1 := sumList_mod2_eq_countOdd_mod2 degs
  rw [hsum] at h1
  omega

/-- Exact algebraic Barta identities for SU(2) m=1 and m=0 sectors:
    `lambda_1(gamma_K) >= 3` for all `K in R^4`. -/
theorem barta_m1_identity (k S C : Int) (_hCS : C * C + S * S = 1) :
    let lp1_num := -3 * k * S * S + 20 * C;
    let lp2_num := -3 * k * C * S * S - 20;
    let V1_num := 200 - 100 * S * S - 150 * k * C * S * S + 25 * k * k * S * S * S * S;
    -(10 * lp2_num + lp1_num * lp1_num) + V1_num =
      300 * S * S + 16 * k * k * S * S * S * S := by
  grind

theorem barta_m0_identity (k S C : Int) (_hCS : C * C + S * S = 1) :
    let lp1_num := -k * S * S + 20 * C;
    let lp2_num := -k * C * S * S - 20;
    let V0_num := 200 - 100 * S * S - 50 * k * C * S * S + 25 * k * k * S * S * S * S;
    -(10 * lp2_num + lp1_num * lp1_num) + V0_num =
      300 * S * S + 24 * k * k * S * S * S * S := by
  grind


-- ============================================================================
-- SECTION 6: BECKMANN BOUNDS, BESSEL CONVERGENTS, & [0, 2.3] BERNSTEIN CERTS
-- ============================================================================

section FieldTheory

variable {K : Type} [F : LinOrderedField K]

local infixl:65 " +f " => F.add
local prefix:75 "-f " => F.neg
local infixl:65 " -f " => F.sub
local infixl:70 " *f " => F.mul
local postfix:max "⁻¹ᶠ" => F.inv
local infixl:70 " /f " => F.div
local infixl:50 " ≤f " => F.le
local infixl:50 " <f " => F.lt

/-- `T_1(x)` upper bound polynomial identity:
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

/-- On `[-1, 1]` with `k >= 0`, `0 <= u <= 1/4`, `m0 = k * u`,
    `k - 4*m0 - k*m0*x <= 5*c_k = k*(1 + m0) - 4*m0 >= 0`. -/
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
  · rw [hck_eq]; exact F.mul_nonneg k _ hk (add_nonneg_f h1m4u hm0)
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

/-- `T_2(x)` exact algebraic identity (cleared of `1 - x^2`). -/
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
          intro h; apply hk; have := congrArg F.neg h; rwa [neg_neg_f, neg_zero_f] at this
        have hnn : F.zero ≤f (-f k) := by
          have := F.add_le_add_left k F.zero (-f k) hle; rwa [F.add_left_neg, add_zero_f] at this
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
  rw [ht1, ht2]; rfl

/-- Sharpness at `kappa = 0`: `B_poly(0, 1/4) = 1/4`. -/
theorem B_at_zero_quarter :
    B_poly (K := K) F.zero (ofRat 1 4) = ofRat 1 4 := by
  have h4q : ofInt (K := K) 4 *f ofRat 1 4 = F.one := ofInt_mul_ofRat_one (K := K) (d := 4) (by omega)
  have h16 : ofInt (K := K) 16 *f (ofRat 1 4 *f ofRat 1 4) = F.one := by
    have h16eq : ofInt (K := K) 16 = ofInt 4 *f ofInt 4 := ofInt_eq_mul_exact 4 4 16 (by omega)
    rw [h16eq]
    have hre : (ofInt (K := K) 4 *f ofInt 4) *f (ofRat 1 4 *f ofRat 1 4) =
        (ofInt 4 *f ofRat 1 4) *f (ofInt 4 *f ofRat 1 4) :=
      ringExpr_sound (env2 (ofInt 4) (ofRat 1 4))
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
    rw [hre, h4q, F.one_mul]
  have h64_14 : ofInt (K := K) 64 *f (ofRat 1 4 *f ofRat 1 4 *f ofRat 1 4) = F.one := by
    have h64eq : ofInt (K := K) 64 = ofInt 4 *f ofInt 4 *f ofInt 4 := by
      rw [ofInt_eq_mul_exact 16 4 64 (by omega), ofInt_eq_mul_exact 4 4 16 (by omega)]
    rw [h64eq]
    have hre : ((ofInt (K := K) 4 *f ofInt 4) *f ofInt 4) *f ((ofRat 1 4 *f ofRat 1 4) *f ofRat 1 4) =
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
        have hre : (ofInt (K := K) 4 *f ofInt 16) *f (ofInt 3 *f (ofRat 1 4 *f ofRat 1 4)) =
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
    unfold t2_poly; rw [h4q, F.sub_eq_add_neg, add_right_neg_f, mul_zero_f, zero_mul_f]
  rw [B_poly, h_t1, h_t2, add_zero_f]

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
        unfold ofRat; rw [F.div_eq_mul_inv, F.div_eq_mul_inv, ← F.mul_assoc, ← ofInt_mul]; rfl
      rwa [h25eq] at hm
    have hu_inner := mul_le_mul_of_nonneg_left_f hu0 (F.le_trans _ _ _ h2u_ge h_inner)
    have h15_25 : ofRat (K := K) 2 25 ≤f (u *f ofRat 2 5) := by
      have hm := mul_le_mul_of_nonneg_right_f (ofRat_nonneg (num := 2) (den := 5) (by omega) (by omega)) hu15
      have hprod : ofRat (K := K) 1 5 *f ofRat 2 5 = ofRat 2 25 := by
        have h25pos : F.zero <f ofInt (K := K) 25 := ofInt_pos (by omega)
        have h25ne := ne_zero_of_lt h25pos
        have h1 : ofInt (K := K) 25 *f (ofRat 1 5 *f ofRat 2 5) = ofInt 2 := by
          have h25eq : ofInt (K := K) 25 = ofInt 5 *f ofInt 5 := ofInt_eq_mul_exact 5 5 25 (by omega)
          have hre : (ofInt (K := K) 5 *f ofInt 5) *f (ofRat 1 5 *f ofRat 2 5) =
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

def u2 (k : K) : K := ofInt 6 /f (ofInt 24 +f k *f k)

def u3 (k : K) : K := (ofInt 48 +f k *f k) /f (ofInt 192 +f ofInt 12 *f (k *f k))

private theorem pos_24_add_sq (k : K) : F.zero <f (ofInt 24 +f k *f k) :=
  add_pos_of_pos_of_nonneg_f (ofInt_pos (by omega)) (sq_nonneg_f k)

private theorem pos_16_add_sq (k : K) : F.zero <f (k *f k +f ofInt 16) :=
  add_pos_of_nonneg_of_pos_f (sq_nonneg_f k) (ofInt_pos (by omega))

private theorem pos_192_add_12sq (k : K) : F.zero <f (ofInt 192 +f ofInt 12 *f (k *f k)) :=
  add_pos_of_pos_of_nonneg_f (ofInt_pos (by omega))
    (F.mul_nonneg (ofInt 12) (k *f k) (ofInt_nonneg (by omega)) (sq_nonneg_f k))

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
        F.mul_comm (ofInt 48 +f k *f k), h_cf_den, F.mul_inv_cancel _ hd_u3]
  have hm := congrArg (fun x => x *f (ofInt 4 +f (k *f k) /f (ofInt 6 +f (k *f k) /f ofInt 8))⁻¹ᶠ) hid
  rw [F.mul_assoc, F.mul_inv_cancel _ hden_cf_ne, mul_one_f, F.one_mul, ← F.one_mul ((_ )⁻¹ᶠ),
      ← F.div_eq_mul_inv] at hm
  exact hm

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
        rw [h12_eq]; unfold u3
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
    have h := sq_nonneg_f (k *f k); rwa [← F.mul_assoc] at h
  exact div_nonneg_f hnum hden

theorem u3_le_quarter (k : K) : u3 k ≤f ofRat 1 4 := by
  apply le_of_sub_nonneg_f
  rw [quarter_sub_u3]
  exact div_nonneg_f (sq_nonneg_f k) (mul_pos_f (ofInt_pos (by omega)) (pos_16_add_sq k))

/-- Upgraded endpoint values and range bounds on `[0, 2.3]` (`kappa in [0, 23/10]`):
    `1/5 < 600/2929 <= u_2(k) <= u_3(k) <= 1/4`, with `u_2(23/10) = 600/2929` and
    `u_3(23/10) = 5329/25548` (strictly tighter than `[0, 2]`). -/
theorem u2_u3_bounds_on_0_23 (k : K) (hk0 : F.zero ≤f k) (hk23 : k ≤f ofRat 23 10) :
    ofRat (K := K) 1 5 <f ofRat 600 2929 ∧
    ofRat 600 2929 ≤f u2 k ∧
    u2 k ≤f u3 k ∧
    u3 k ≤f ofRat 1 4 ∧
    u2 (K := K) (ofRat 23 10) = ofRat 600 2929 ∧
    u3 (K := K) (ofRat 23 10) = ofRat 5329 25548 := by
  have h100pos : F.zero <f ofInt (K := K) 100 := ofInt_pos (by omega)
  have h100ne := ne_zero_of_lt h100pos
  have h23_sq : ofRat (K := K) 23 10 *f ofRat 23 10 = ofRat 529 100 := by
    have h1 : ofInt (K := K) 100 *f (ofRat 23 10 *f ofRat 23 10) = ofInt 529 := by
      have h100eq : ofInt (K := K) 100 = ofInt 10 *f ofInt 10 := ofInt_eq_mul_exact 10 10 100 (by omega)
      have hre : (ofInt (K := K) 10 *f ofInt 10) *f (ofRat 23 10 *f ofRat 23 10) =
          (ofInt 10 *f ofRat 23 10) *f (ofInt 10 *f ofRat 23 10) :=
        ringExpr_sound (env2 (ofInt 10) (ofRat 23 10))
          (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
          (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
      rw [h100eq, hre, ofInt_mul_ofRat_exact (c := 10) (n := 23) (d := 10) (by omega) 23 (by omega),
          ofInt_mul_exact 23 23 529 (by omega)]
    have h2 : ofInt (K := K) 100 *f ofRat 529 100 = ofInt 529 :=
      ofInt_mul_ofRat_exact (c := 100) (n := 529) (d := 100) (by omega) 529 (by omega)
    exact eq_of_mul_left_ne h100ne (h1.trans h2.symm)
  have hk2_sq : k *f k ≤f ofRat 529 100 := by
    have h1 := mul_le_mul_of_nonneg_left_f hk0 hk23
    have h2 := mul_le_mul_of_nonneg_right_f (ofRat_nonneg (num := 23) (den := 10) (by omega) (by omega)) hk23
    rw [h23_sq] at h2
    exact F.le_trans _ _ _ h1 h2
  have h_den_le : ofInt (K := K) 24 +f k *f k ≤f ofRat 2929 100 := by
    have h24_eq : ofInt (K := K) 24 +f ofRat 529 100 = ofRat 2929 100 := by
      have h1 : ofInt (K := K) 100 *f (ofInt 24 +f ofRat 529 100) = ofInt 2929 := by
        rw [F.left_distrib, ofInt_mul_exact 100 24 2400 (by omega),
            ofInt_mul_ofRat_exact (c := 100) (n := 529) (d := 100) (by omega) 529 (by omega),
            ofInt_add_exact 2400 529 2929 (by omega)]
      have h2 : ofInt (K := K) 100 *f ofRat 2929 100 = ofInt 2929 :=
        ofInt_mul_ofRat_exact (c := 100) (n := 2929) (d := 100) (by omega) 2929 (by omega)
      exact eq_of_mul_left_ne h100ne (h1.trans h2.symm)
    rw [← h24_eq]
    exact F.add_le_add_left (k *f k) (ofRat 529 100) (ofInt 24) hk2_sq
  have hu2_ge : ofRat (K := K) 600 2929 ≤f u2 k := by
    have h2929pos : F.zero <f ofInt (K := K) 2929 := ofInt_pos (by omega)
    have h2929ne := ne_zero_of_lt h2929pos
    have hdpos := pos_24_add_sq k
    have h600_eq : ofRat (K := K) 600 2929 = ofInt 6 /f ofRat 2929 100 := by
      have h_d : ofRat (K := K) 2929 100 ≠ F.zero := ne_zero_of_lt (ofRat_pos (by omega) (by omega))
      have h1 : ofRat (K := K) 2929 100 *f ofRat 600 2929 = ofInt 6 := by
        have hmul : ofInt (K := K) 100 *f (ofRat 2929 100 *f ofRat 600 2929) = ofInt 600 := by
          rw [← F.mul_assoc, ofInt_mul_ofRat_exact (c := 100) (n := 2929) (d := 100) (by omega) 2929 (by omega),
              ofInt_mul_ofRat_exact (c := 2929) (n := 600) (d := 2929) (by omega) 600 (by omega)]
        have h2 : ofInt (K := K) 100 *f ofInt 6 = ofInt 600 := ofInt_mul_exact 100 6 600 (by omega)
        exact eq_of_mul_left_ne h100ne (hmul.trans h2.symm)
      have hm := congrArg (fun x => (ofRat (K := K) 2929 100)⁻¹ᶠ *f x) h1
      rwa [← F.mul_assoc, inv_mul_cancel_f _ h_d, F.one_mul, F.mul_comm _ (ofInt 6), ← F.div_eq_mul_inv] at hm
    rw [h600_eq]
    unfold u2
    have hr_pos : F.zero <f ofRat (K := K) 2929 100 := ofRat_pos (by omega) (by omega)
    apply le_of_mul_le_mul_left_pos_f (mul_pos_f hr_pos hdpos)
    have hl : (ofRat 2929 100 *f (ofInt 24 +f k *f k)) *f (ofInt 6 /f ofRat 2929 100) =
        ofInt 6 *f (ofInt 24 +f k *f k) := by
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (ofInt 24 +f k *f k),
          F.mul_assoc (ofInt 6), F.mul_comm ((ofRat 2929 100)⁻¹ᶠ),
          ← F.mul_assoc (ofInt 6) (ofInt 24 +f k *f k),
          ← F.mul_assoc (ofRat 2929 100), F.mul_comm (ofRat 2929 100),
          F.mul_assoc (ofInt 6 *f (ofInt 24 +f k *f k)) (ofRat 2929 100),
          F.mul_inv_cancel _ (ne_zero_of_lt hr_pos), mul_one_f]
    have hr : (ofRat 2929 100 *f (ofInt 24 +f k *f k)) *f (ofInt 6 /f (ofInt 24 +f k *f k)) =
        ofInt 6 *f ofRat 2929 100 := by
      rw [F.div_eq_mul_inv]
      have hre : (ofRat (K := K) 2929 100 *f (ofInt 24 +f k *f k)) *f (ofInt 6 *f ((ofInt 24 +f k *f k)⁻¹ᶠ)) =
          (ofInt 6 *f ofRat 2929 100) *f ((ofInt 24 +f k *f k)⁻¹ᶠ *f (ofInt 24 +f k *f k)) :=
        ringExpr_sound (env3 (ofRat 2929 100) (ofInt 24 +f k *f k) ((ofInt 24 +f k *f k)⁻¹ᶠ))
          (rM (rM (rV 0) (rV 1)) (rM (rC 6) (rV 2)))
          (rM (rM (rC 6) (rV 0)) (rM (rV 2) (rV 1))) (by decide)
      rw [hre, inv_mul_cancel_f _ (ne_zero_of_lt hdpos), mul_one_f]
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega)) h_den_le
  have h15_600 : ofRat (K := K) 1 5 <f ofRat 600 2929 := by
    have hpos : F.zero <f ofInt (K := K) (5 * 2929) := ofInt_pos (by omega)
    apply lt_of_mul_lt_mul_left_pos_f hpos
    rw [ofInt_mul_ofRat_exact (c := 5 * 2929) (n := 1) (d := 5) (by omega) 2929 (by omega),
        ofInt_mul_ofRat_exact (c := 5 * 2929) (n := 600) (d := 2929) (by omega) 3000 (by omega)]
    exact ofInt_lt (by omega)
  have hu2_23 : u2 (K := K) (ofRat 23 10) = ofRat 600 2929 := by
    unfold u2
    rw [h23_sq]
    have hd : ofInt (K := K) 24 +f ofRat 529 100 = ofRat 2929 100 := by
      have h1 : ofInt (K := K) 100 *f (ofInt 24 +f ofRat 529 100) = ofInt 2929 := by
        rw [F.left_distrib, ofInt_mul_exact 100 24 2400 (by omega),
            ofInt_mul_ofRat_exact (c := 100) (n := 529) (d := 100) (by omega) 529 (by omega),
            ofInt_add_exact 2400 529 2929 (by omega)]
      have h2 : ofInt (K := K) 100 *f ofRat 2929 100 = ofInt 2929 :=
        ofInt_mul_ofRat_exact (c := 100) (n := 2929) (d := 100) (by omega) 2929 (by omega)
      exact eq_of_mul_left_ne h100ne (h1.trans h2.symm)
    rw [hd]
    have h2929ne : ofInt (K := K) 2929 ≠ F.zero := ne_zero_of_lt (ofInt_pos (by omega))
    have hd_ne : ofRat (K := K) 2929 100 ≠ F.zero := ne_zero_of_lt (ofRat_pos (by omega) (by omega))
    have h1 : ofRat (K := K) 2929 100 *f ofRat 600 2929 = ofInt 6 := by
      have hmul : ofInt (K := K) 100 *f (ofRat 2929 100 *f ofRat 600 2929) = ofInt 600 := by
        rw [← F.mul_assoc, ofInt_mul_ofRat_exact (c := 100) (n := 2929) (d := 100) (by omega) 2929 (by omega),
            ofInt_mul_ofRat_exact (c := 2929) (n := 600) (d := 2929) (by omega) 600 (by omega)]
      exact eq_of_mul_left_ne h100ne (hmul.trans (ofInt_mul_exact 100 6 600 (by omega)).symm)
    have hm := congrArg (fun x => (ofRat (K := K) 2929 100)⁻¹ᶠ *f x) h1.symm
    rwa [← F.mul_assoc, inv_mul_cancel_f _ hd_ne, F.one_mul,
         F.mul_comm ((ofRat 2929 100)⁻¹ᶠ) (ofInt 6), ← F.div_eq_mul_inv] at hm
  have hu3_23 : u3 (K := K) (ofRat 23 10) = ofRat 5329 25548 := by
    unfold u3
    rw [h23_sq]
    have hn : ofInt (K := K) 48 +f ofRat 529 100 = ofRat 5329 100 := by
      have h1 : ofInt (K := K) 100 *f (ofInt 48 +f ofRat 529 100) = ofInt 5329 := by
        rw [F.left_distrib, ofInt_mul_exact 100 48 4800 (by omega),
            ofInt_mul_ofRat_exact (c := 100) (n := 529) (d := 100) (by omega) 529 (by omega),
            ofInt_add_exact 4800 529 5329 (by omega)]
      exact eq_of_mul_left_ne h100ne (h1.trans (ofInt_mul_ofRat_exact (c := 100) (n := 5329) (d := 100) (by omega) 5329 (by omega)).symm)
    have hd : ofInt (K := K) 192 +f ofInt 12 *f ofRat 529 100 = ofRat 25548 100 := by
      have h1 : ofInt (K := K) 100 *f (ofInt 192 +f ofInt 12 *f ofRat 529 100) = ofInt 25548 := by
        rw [F.left_distrib, ofInt_mul_exact 100 192 19200 (by omega),
            ← F.mul_assoc, F.mul_comm (ofInt 100) (ofInt 12), F.mul_assoc,
            ofInt_mul_ofRat_exact (c := 100) (n := 529) (d := 100) (by omega) 529 (by omega),
            ofInt_mul_exact 12 529 6348 (by omega), ofInt_add_exact 19200 6348 25548 (by omega)]
      exact eq_of_mul_left_ne h100ne (h1.trans (ofInt_mul_ofRat_exact (c := 100) (n := 25548) (d := 100) (by omega) 25548 (by omega)).symm)
    rw [hn, hd]
    have hd_ne : ofRat (K := K) 25548 100 ≠ F.zero := ne_zero_of_lt (ofRat_pos (by omega) (by omega))
    have h1 : ofRat (K := K) 25548 100 *f ofRat 5329 25548 = ofRat 5329 100 := by
      have hmul : ofInt (K := K) 100 *f (ofRat 25548 100 *f ofRat 5329 25548) = ofInt 5329 := by
        rw [← F.mul_assoc, ofInt_mul_ofRat_exact (c := 100) (n := 25548) (d := 100) (by omega) 25548 (by omega),
            ofInt_mul_ofRat_exact (c := 25548) (n := 5329) (d := 25548) (by omega) 5329 (by omega)]
      exact eq_of_mul_left_ne h100ne (hmul.trans (ofInt_mul_ofRat_exact (c := 100) (n := 5329) (d := 100) (by omega) 5329 (by omega)).symm)
    have hm := congrArg (fun x => (ofRat (K := K) 25548 100)⁻¹ᶠ *f x) h1.symm
    rwa [← F.mul_assoc, inv_mul_cancel_f _ hd_ne, F.one_mul,
         F.mul_comm ((ofRat 25548 100)⁻¹ᶠ) (ofRat 5329 100), ← F.div_eq_mul_inv] at hm
  exact ⟨h15_600, hu2_ge, u2_le_u3 k, u3_le_quarter k, hu2_23, hu3_23⟩

/-- Strict concavity numerator sign on `[0, 2.3]`:
    `u_3''(k) = (16/3)*(3*k^2 - 16) / (k^2 + 16)^3 < 0` on ALL of `[0, 23/10]`
    since `3*(23/10)^2 - 16 = -13/100 < 0`. -/
theorem u3_strictly_concave_on_0_23 (k : K) (hk0 : F.zero ≤f k) (hk23 : k ≤f ofRat 23 10) :
    ((ofInt 16 /f ofInt 3) *f (ofInt 3 *f (k *f k) -f ofInt 16)) /f
      ((k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16)) <f F.zero := by
  have h100pos : F.zero <f ofInt (K := K) 100 := ofInt_pos (by omega)
  have h100ne := ne_zero_of_lt h100pos
  have h23_sq : ofRat (K := K) 23 10 *f ofRat 23 10 = ofRat 529 100 := by
    have h1 : ofInt (K := K) 100 *f (ofRat 23 10 *f ofRat 23 10) = ofInt 529 := by
      have h100eq : ofInt (K := K) 100 = ofInt 10 *f ofInt 10 := ofInt_eq_mul_exact 10 10 100 (by omega)
      have hre : (ofInt (K := K) 10 *f ofInt 10) *f (ofRat 23 10 *f ofRat 23 10) =
          (ofInt 10 *f ofRat 23 10) *f (ofInt 10 *f ofRat 23 10) :=
        ringExpr_sound (env2 (ofInt 10) (ofRat 23 10))
          (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
          (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
      rw [h100eq, hre, ofInt_mul_ofRat_exact (c := 10) (n := 23) (d := 10) (by omega) 23 (by omega),
          ofInt_mul_exact 23 23 529 (by omega)]
    exact eq_of_mul_left_ne h100ne (h1.trans (ofInt_mul_ofRat_exact (c := 100) (n := 529) (d := 100) (by omega) 529 (by omega)).symm)
  have hk2 : k *f k ≤f ofRat 529 100 := by
    have h1 := mul_le_mul_of_nonneg_left_f hk0 hk23
    have h2 := mul_le_mul_of_nonneg_right_f (ofRat_nonneg (num := 23) (den := 10) (by omega) (by omega)) hk23
    rw [h23_sq] at h2
    exact F.le_trans _ _ _ h1 h2
  have h3k2 : ofInt 3 *f (k *f k) ≤f ofRat 1587 100 := by
    have hm := mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega : (0 : Int) ≤ 3)) hk2
    have h3_eq : ofInt (K := K) 3 *f ofRat 529 100 = ofRat 1587 100 := by
      have h1 : ofInt (K := K) 100 *f (ofInt 3 *f ofRat 529 100) = ofInt 1587 := by
        rw [← F.mul_assoc, F.mul_comm (ofInt 100) (ofInt 3), F.mul_assoc,
            ofInt_mul_ofRat_exact (c := 100) (n := 529) (d := 100) (by omega) 529 (by omega),
            ofInt_mul_exact 3 529 1587 (by omega)]
      exact eq_of_mul_left_ne h100ne (h1.trans (ofInt_mul_ofRat_exact (c := 100) (n := 1587) (d := 100) (by omega) 1587 (by omega)).symm)
    rwa [h3_eq] at hm
  have hlt16 : (ofInt 3 *f (k *f k)) <f ofInt 16 := by
    have h1587_16 : ofRat (K := K) 1587 100 <f ofInt 16 := by
      apply lt_of_mul_lt_mul_left_pos_f h100pos
      rw [ofInt_mul_ofRat_exact (c := 100) (n := 1587) (d := 100) (by omega) 1587 (by omega),
          ofInt_mul_exact 100 16 1600 (by omega)]
      exact ofInt_lt (by omega)
    exact lt_of_le_of_lt_f h3k2 h1587_16
  have hneg_num : F.zero <f (ofInt 16 -f ofInt 3 *f (k *f k)) := sub_pos_of_lt_f hlt16
  have hqpos := pos_16_add_sq k
  have hden_pos : F.zero <f ((k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16)) :=
    mul_pos_f (mul_pos_f hqpos hqpos) hqpos
  have h163_pos : F.zero <f (ofInt (K := K) 16 /f ofInt 3) :=
    div_pos_f (ofInt_pos (by omega)) (ofInt_pos (by omega))
  have hpos_neg := div_pos_f (mul_pos_f h163_pos hneg_num) hden_pos
  have heq : -f ((((ofInt 16 /f ofInt 3) *f (ofInt 3 *f (k *f k) -f ofInt 16)) /f
      ((k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16)))) =
      ((ofInt 16 /f ofInt 3) *f (ofInt 16 -f ofInt 3 *f (k *f k))) /f
      ((k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16)) := by
    let den := (k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16)
    rw [F.div_eq_mul_inv ((ofInt 16 /f ofInt 3) *f _) den,
        F.div_eq_mul_inv ((ofInt 16 /f ofInt 3) *f _) den,
        ← neg_mul_f, ← mul_neg_f, F.sub_eq_add_neg, F.sub_eq_add_neg,
        neg_add_f, neg_neg_f, F.add_comm]
  have hlt := add_lt_add_left_f F.zero _
    (((ofInt 16 /f ofInt 3) *f (ofInt 3 *f (k *f k) -f ofInt 16)) /f
      ((k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16)))
    (by rw [← heq] at hpos_neg; exact hpos_neg)
  rwa [add_zero_f, add_right_neg_f] at hlt

/-- Bessel three-term recurrence implication: `u_2(k) < I_C(k) < u_3(k) < 1/4` for `k > 0`. -/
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
          congr 1; rw [← F.mul_assoc, F.mul_comm k (ofInt 6), F.mul_assoc]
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

-- ---- UPGRADED [0, 2.3] RATIONAL BERNSTEIN POSITIVITY CERTIFICATES ----

def bern2 (j : Nat) (t : K) : K :=
  match j with
  | 0 => (F.one -f t) *f (F.one -f t)
  | 1 => ofInt 2 *f t *f (F.one -f t)
  | _ => t *f t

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
  let et := rV 0; let es := rS r1 et
  let b0 := rPow es 6
  let b1 := rM (rM (rC 6) et) (rPow es 5)
  let b2 := rM (rM (rC 15) (rPow et 2)) (rPow es 4)
  let b3 := rM (rM (rC 20) (rPow et 3)) (rPow es 3)
  let b4 := rM (rM (rC 15) (rPow et 4)) (rPow es 2)
  let b5 := rM (rM (rC 6) (rPow et 5)) es
  let b6 := rPow et 6
  exact ringExpr_sound (env1 t) (rA (rA (rA (rA (rA (rA b0 b1) b2) b3) b4) b5) b6) r1 (by decide)

def dB_du_25 (k u : K) : K :=
  (-f ofInt 25) +f ofInt 150 *f u +f ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u) -f
    ofInt 12 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u)) +f
    ofInt 6 *f (F.one -f ofInt 4 *f u) *f (k +f F.one) *f (F.one +f (k +f F.one) *f u)

def dB_du (k u : K) : K :=
  dB_du_25 k u /f ofInt 25

/-- Exact rational 2D Bernstein coefficients of `25 * dB/du((23/10)*t, 1/5 + s/20)`
    on `[0, 1]^2` (matching `push_past_035.py`, minimum `11117/250 > 0`). -/
def bern_dB_coeff (j1 j2 : Nat) : K :=
  match j1, j2 with
  | 0, 0 => ofRat 1229 25
  | 0, 1 => ofRat 133 2
  | 0, 2 => ofRat 175 2
  | 1, 0 => ofRat 11117 250
  | 1, 1 => ofRat 11989 200
  | 1, 2 => ofRat 631 8
  | 2, 0 => ofRat 135941 2500
  | 2, 1 => ofRat 70847 1000
  | _, _ => ofRat 145727 1600

def bern_dB_recon (t s : K) : K :=
  let row0 := bern_dB_coeff 0 0 *f bern2 0 s +f bern_dB_coeff 0 1 *f bern2 1 s +f bern_dB_coeff 0 2 *f bern2 2 s
  let row1 := bern_dB_coeff 1 0 *f bern2 0 s +f bern_dB_coeff 1 1 *f bern2 1 s +f bern_dB_coeff 1 2 *f bern2 2 s
  let row2 := bern_dB_coeff 2 0 *f bern2 0 s +f bern_dB_coeff 2 1 *f bern2 1 s +f bern_dB_coeff 2 2 *f bern2 2 s
  bern2 0 t *f row0 +f bern2 1 t *f row1 +f bern2 2 t *f row2

/-- Certificate 1 identity on `[0, 2.3] x [1/5, 1/4]`:
    `25 * dB/du((23/10)*t, 1/5 + s/20) = bern_dB_recon t s`. -/
theorem dB_du_bernstein_identity (t s : K) :
    dB_du_25 (ofRat 23 10 *f t) (ofRat 1 5 +f s /f ofInt 20) = bern_dB_recon t s := by
  have h40000pos : F.zero <f ofInt (K := K) 40000 := ofInt_pos (by omega)
  have h40000ne := ne_zero_of_lt h40000pos
  have h10pos : F.zero <f ofInt (K := K) 10 := ofInt_pos (by omega)
  have h20pos : F.zero <f ofInt (K := K) 20 := ofInt_pos (by omega)
  have h200pos : F.zero <f ofInt (K := K) 200 := ofInt_pos (by omega)
  have h100pos : F.zero <f ofInt (K := K) 100 := ofInt_pos (by omega)
  have h400pos : F.zero <f ofInt (K := K) 400 := ofInt_pos (by omega)
  let k := ofRat (K := K) 23 10 *f t
  let u := ofRat (K := K) 1 5 +f s /f ofInt 20
  let k10 := ofInt (K := K) 23 *f t
  let u20 := ofInt (K := K) 4 +f s
  have h10_k : ofInt (K := K) 10 *f k = k10 := by
    dsimp only [k, k10]
    rw [← F.mul_assoc, ofInt_mul_ofRat_exact (c := 10) (n := 23) (d := 10) (by omega) 23 (by omega)]
  have h20_u : ofInt (K := K) 20 *f u = u20 := by
    dsimp only [u, u20]
    rw [F.left_distrib, ofInt_mul_ofRat_exact (c := 20) (n := 1) (d := 5) (by omega) 4 (by omega),
        mul_div_self_pos h20pos]
  have h100_k2 : ofInt (K := K) 100 *f (k *f k) = k10 *f k10 := by
    rw [ofInt_eq_mul_exact 10 10 100 (by omega)]
    have hre : (ofInt (K := K) 10 *f ofInt 10) *f (k *f k) = (ofInt 10 *f k) *f (ofInt 10 *f k) :=
      ringExpr_sound (env2 (ofInt 10) k)
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
    rw [hre, h10_k]
  have h400_u2 : ofInt (K := K) 400 *f (u *f u) = u20 *f u20 := by
    rw [ofInt_eq_mul_exact 20 20 400 (by omega)]
    have hre : (ofInt (K := K) 20 *f ofInt 20) *f (u *f u) = (ofInt 20 *f u) *f (ofInt 20 *f u) :=
      ringExpr_sound (env2 (ofInt 20) u)
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
    rw [hre, h20_u]
  have h200_term : ofInt (K := K) 200 *f (F.one +f (k +f F.one) *f u) =
      ofInt 200 +f (k10 +f ofInt 10) *f u20 := by
    have h200eq : ofInt (K := K) 200 = ofInt 10 *f ofInt 20 := ofInt_eq_mul_exact 10 20 200 (by omega)
    have h10k1 : ofInt (K := K) 10 *f (k +f F.one) = k10 +f ofInt 10 := by
      rw [F.left_distrib, mul_one_f, h10_k]
    have hre : (ofInt (K := K) 10 *f ofInt 20) *f ((k +f F.one) *f u) =
        (ofInt 10 *f (k +f F.one)) *f (ofInt 20 *f u) :=
      ringExpr_sound (env4 (ofInt 10) (ofInt 20) (k +f F.one) u)
        (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
        (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
    rw [F.left_distrib, mul_one_f, h200eq, hre, h10k1, h20_u, ← h200eq]
  have h20_b : ofInt (K := K) 20 *f (F.one -f ofInt 4 *f u) = ofInt 20 -f ofInt 4 *f u20 := by
    rw [F.sub_eq_add_neg, F.left_distrib, mul_one_f, mul_neg_f,
        ← F.mul_assoc, F.mul_comm (ofInt 20) (ofInt 4), F.mul_assoc, h20_u, ← F.sub_eq_add_neg]
  have h_lhs : ofInt (K := K) 40000 *f dB_du_25 k u =
      (-f ofInt 1000000) +f ofInt 300000 *f u20 +f
      ofInt 75 *f (ofInt 2000 +f k10 *f k10) *f (u20 *f u20) -f
      ofInt 12 *f ((ofInt 200 +f (k10 +f ofInt 10) *f u20) *f (ofInt 200 +f (k10 +f ofInt 10) *f u20)) +f
      ofInt 6 *f (ofInt 20 -f ofInt 4 *f u20) *f (k10 +f ofInt 10) *f (ofInt 200 +f (k10 +f ofInt 10) *f u20) := by
    unfold dB_du_25
    change ofInt 40000 *f ((-f ofInt 25) +f ofInt 150 *f u +f ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u) -f
      ofInt 12 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u)) +f
      ofInt 6 *f (F.one -f ofInt 4 *f u) *f (k +f F.one) *f (F.one +f (k +f F.one) *f u)) = _
    have ht1 : ofInt (K := K) 40000 *f (-f ofInt 25) = -f ofInt 1000000 := by
      rw [mul_neg_f, ofInt_mul_exact 40000 25 1000000 (by omega)]
    have ht2 : ofInt (K := K) 40000 *f (ofInt 150 *f u) = ofInt 300000 *f u20 := by
      have h40k : ofInt (K := K) 40000 = ofInt 2000 *f ofInt 20 := ofInt_eq_mul_exact 2000 20 40000 (by omega)
      have hre : (ofInt (K := K) 2000 *f ofInt 20) *f (ofInt 150 *f u) =
          (ofInt 2000 *f ofInt 150) *f (ofInt 20 *f u) :=
        ringExpr_sound (env4 (ofInt 2000) (ofInt 20) (ofInt 150) u)
          (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
      rw [h40k, hre, h20_u, ofInt_mul_exact 2000 150 300000 (by omega)]
    have ht3 : ofInt (K := K) 40000 *f (ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u)) =
        ofInt 75 *f (ofInt 2000 +f k10 *f k10) *f (u20 *f u20) := by
      have h40k : ofInt (K := K) 40000 = ofInt 100 *f ofInt 400 := ofInt_eq_mul_exact 100 400 40000 (by omega)
      have hre : (ofInt (K := K) 100 *f ofInt 400) *f (ofInt 75 *f (ofInt 20 +f k *f k) *f (u *f u)) =
          ofInt 75 *f (ofInt 100 *f (ofInt 20 +f k *f k)) *f (ofInt 400 *f (u *f u)) :=
        ringExpr_sound (env4 (ofInt 100) (ofInt 400) (ofInt 20 +f k *f k) (u *f u))
          (rM (rM (rV 0) (rV 1)) (rM (rM (rC 75) (rV 2)) (rV 3)))
          (rM (rM (rC 75) (rM (rV 0) (rV 2))) (rM (rV 1) (rV 3))) (by decide)
      rw [h40k, hre, h400_u2, F.left_distrib, ofInt_mul_exact 100 20 2000 (by omega), h100_k2]
    have ht4 : ofInt (K := K) 40000 *f (ofInt 12 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))) =
        ofInt 12 *f ((ofInt 200 +f (k10 +f ofInt 10) *f u20) *f (ofInt 200 +f (k10 +f ofInt 10) *f u20)) := by
      have h40k : ofInt (K := K) 40000 = ofInt 200 *f ofInt 200 := ofInt_eq_mul_exact 200 200 40000 (by omega)
      have hre : (ofInt (K := K) 200 *f ofInt 200) *f
          (ofInt 12 *f ((F.one +f (k +f F.one) *f u) *f (F.one +f (k +f F.one) *f u))) =
          ofInt 12 *f ((ofInt 200 *f (F.one +f (k +f F.one) *f u)) *f (ofInt 200 *f (F.one +f (k +f F.one) *f u))) :=
        ringExpr_sound (env2 (ofInt 200) (F.one +f (k +f F.one) *f u))
          (rM (rM (rV 0) (rV 0)) (rM (rC 12) (rM (rV 1) (rV 1))))
          (rM (rC 12) (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1)))) (by decide)
      rw [h40k, hre, h200_term]
    have ht5 : ofInt (K := K) 40000 *f (ofInt 6 *f (F.one -f ofInt 4 *f u) *f (k +f F.one) *f (F.one +f (k +f F.one) *f u)) =
        ofInt 6 *f (ofInt 20 -f ofInt 4 *f u20) *f (k10 +f ofInt 10) *f (ofInt 200 +f (k10 +f ofInt 10) *f u20) := by
      have h40k : ofInt (K := K) 40000 = (ofInt 20 *f ofInt 10) *f ofInt 200 := by
        rw [ofInt_eq_mul_exact 200 200 40000 (by omega), ofInt_eq_mul_exact 20 10 200 (by omega)]
      have hre : ((ofInt (K := K) 20 *f ofInt 10) *f ofInt 200) *f
          (ofInt 6 *f (F.one -f ofInt 4 *f u) *f (k +f F.one) *f (F.one +f (k +f F.one) *f u)) =
          ofInt 6 *f (ofInt 20 *f (F.one -f ofInt 4 *f u)) *f (ofInt 10 *f (k +f F.one)) *f
            (ofInt 200 *f (F.one +f (k +f F.one) *f u)) :=
        ringExpr_sound
          (env4 (ofInt 20) (ofInt 10) (ofInt 200) (F.one -f ofInt 4 *f u))
          (rM (rM (rM (rV 0) (rV 1)) (rV 2)) (rM (rM (rM (rC 6) (rV 3)) (rV 4)) (rV 5)))
          (rM (rM (rM (rC 6) (rM (rV 0) (rV 3))) (rM (rV 1) (rV 4))) (rM (rV 2) (rV 5))) (by decide) |> fun _ => by
        exact ringExpr_sound
          (fun idx => match idx with
            | 0 => ofInt 20 | 1 => ofInt 10 | 2 => ofInt 200
            | 3 => F.one -f ofInt 4 *f u | 4 => k +f F.one | _ => F.one +f (k +f F.one) *f u)
          (rM (rM (rM (rV 0) (rV 1)) (rV 2)) (rM (rM (rM (rC 6) (rV 3)) (rV 4)) (rV 5)))
          (rM (rM (rM (rC 6) (rM (rV 0) (rV 3))) (rM (rV 1) (rV 4))) (rM (rV 2) (rV 5))) (by decide)
      rw [h40k, hre, h20_b, F.left_distrib (ofInt 10), mul_one_f, h10_k, h200_term]
    rw [F.left_distrib, F.sub_eq_add_neg, F.left_distrib, F.left_distrib, F.left_distrib,
        ht1, ht2, ht3, mul_neg_f, ← F.sub_eq_add_neg, ht4, ht5]
  have h40k_recon : ofInt (K := K) 40000 *f bern_dB_recon t s =
      let b0 := bern2 0 t; let b1 := bern2 1 t; let b2 := bern2 2 t
      let s0 := bern2 0 s; let s1 := bern2 1 s; let s2 := bern2 2 s
      b0 *f (ofInt 1966400 *f s0 +f ofInt 2660000 *f s1 +f ofInt 3500000 *f s2) +f
      b1 *f (ofInt 1778720 *f s0 +f ofInt 2397800 *f s1 +f ofInt 3155000 *f s2) +f
      b2 *f (ofInt 2175056 *f s0 +f ofInt 2833880 *f s1 +f ofInt 3643175 *f s2) := by
    unfold bern_dB_recon
    have c00 : ofInt (K := K) 40000 *f bern_dB_coeff 0 0 = ofInt 1966400 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 1229) (d := 25) (by omega) 1966400 (by omega)
    have c01 : ofInt (K := K) 40000 *f bern_dB_coeff 0 1 = ofInt 2660000 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 133) (d := 2) (by omega) 2660000 (by omega)
    have c02 : ofInt (K := K) 40000 *f bern_dB_coeff 0 2 = ofInt 3500000 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 175) (d := 2) (by omega) 3500000 (by omega)
    have c10 : ofInt (K := K) 40000 *f bern_dB_coeff 1 0 = ofInt 1778720 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 11117) (d := 250) (by omega) 1778720 (by omega)
    have c11 : ofInt (K := K) 40000 *f bern_dB_coeff 1 1 = ofInt 2397800 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 11989) (d := 200) (by omega) 2397800 (by omega)
    have c12 : ofInt (K := K) 40000 *f bern_dB_coeff 1 2 = ofInt 3155000 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 631) (d := 8) (by omega) 3155000 (by omega)
    have c20 : ofInt (K := K) 40000 *f bern_dB_coeff 2 0 = ofInt 2175056 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 135941) (d := 2500) (by omega) 2175056 (by omega)
    have c21 : ofInt (K := K) 40000 *f bern_dB_coeff 2 1 = ofInt 2833880 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 70847) (d := 1000) (by omega) 2833880 (by omega)
    have c22 : ofInt (K := K) 40000 *f bern_dB_coeff 2 2 = ofInt 3643175 :=
      ofInt_mul_ofRat_exact (c := 40000) (n := 145727) (d := 1600) (by omega) 3643175 (by omega)
    have push1 : ∀ b x y z : K,
        ofInt 40000 *f (b *f (x +f y +f z)) =
        b *f ((ofInt 40000 *f x) +f (ofInt 40000 *f y) +f (ofInt 40000 *f z)) := by
      intro b x y z
      exact ringExpr_sound (env5 (ofInt 40000) b x y z)
        (rM (rV 0) (rM (rV 1) (rA (rA (rV 2) (rV 3)) (rV 4))))
        (rM (rV 1) (rA (rA (rM (rV 0) (rV 2)) (rM (rV 0) (rV 3))) (rM (rV 0) (rV 4)))) (by decide)
    have push2 : ∀ a0 a1 a2 s0 s1 s2 : K,
        ofInt 40000 *f (a0 *f s0) +f ofInt 40000 *f (a1 *f s1) +f ofInt 40000 *f (a2 *f s2) =
        (ofInt 40000 *f a0) *f s0 +f (ofInt 40000 *f a1) *f s1 +f (ofInt 40000 *f a2) *f s2 := by
      intro a0 a1 a2 s0 s1 s2
      rw [← F.mul_assoc, ← F.mul_assoc, ← F.mul_assoc]
    rw [F.left_distrib, F.left_distrib, push1, push1, push1, push2, push2, push2,
        c00, c01, c02, c10, c11, c12, c20, c21, c22]
  have h_poly :
      ((-f ofInt 1000000) +f ofInt 300000 *f u20 +f
        ofInt 75 *f (ofInt 2000 +f k10 *f k10) *f (u20 *f u20) -f
        ofInt 12 *f ((ofInt 200 +f (k10 +f ofInt 10) *f u20) *f (ofInt 200 +f (k10 +f ofInt 10) *f u20)) +f
        ofInt 6 *f (ofInt 20 -f ofInt 4 *f u20) *f (k10 +f ofInt 10) *f (ofInt 200 +f (k10 +f ofInt 10) *f u20)) =
      (bern2 0 t *f (ofInt 1966400 *f bern2 0 s +f ofInt 2660000 *f bern2 1 s +f ofInt 3500000 *f bern2 2 s) +f
       bern2 1 t *f (ofInt 1778720 *f bern2 0 s +f ofInt 2397800 *f bern2 1 s +f ofInt 3155000 *f bern2 2 s) +f
       bern2 2 t *f (ofInt 2175056 *f bern2 0 s +f ofInt 2833880 *f bern2 1 s +f ofInt 3643175 *f bern2 2 s)) := by
    dsimp only [k10, u20, bern2]
    let et := rV 0; let es := rV 1
    let ek10 := rM (rC 23) et
    let eu20 := rA (rC 4) es
    let e_lhs := rA (rS (rA (rA (rN (rC 1000000)) (rM (rC 300000) eu20))
                            (rM (rM (rC 75) (rA (rC 2000) (rM ek10 ek10))) (rM eu20 eu20)))
                        (rM (rC 12) (rM (rA (rC 200) (rM (rA ek10 (rC 10)) eu20))
                                        (rA (rC 200) (rM (rA ek10 (rC 10)) eu20)))))
                    (rM (rM (rM (rC 6) (rS (rC 20) (rM (rC 4) eu20))) (rA ek10 (rC 10)))
                        (rA (rC 200) (rM (rA ek10 (rC 10)) eu20)))
    let eb0t := rM (rS r1 et) (rS r1 et)
    let eb1t := rM (rM (rC 2) et) (rS r1 et)
    let eb2t := rM et et
    let eb0s := rM (rS r1 es) (rS r1 es)
    let eb1s := rM (rM (rC 2) es) (rS r1 es)
    let eb2s := rM es es
    let e_rhs :=
      rA (rA (rM eb0t (rA (rA (rM (rC 1966400) eb0s) (rM (rC 2660000) eb1s)) (rM (rC 3500000) eb2s)))
             (rM eb1t (rA (rA (rM (rC 1778720) eb0s) (rM (rC 2397800) eb1s)) (rM (rC 3155000) eb2s))))
         (rM eb2t (rA (rA (rM (rC 2175056) eb0s) (rM (rC 2833880) eb1s)) (rM (rC 3643175) eb2s)))
    exact ringExpr_sound (env2 t s) e_lhs e_rhs (by decide)
  have h_clear : ofInt (K := K) 40000 *f dB_du_25 k u = ofInt 40000 *f bern_dB_recon t s := by
    rw [h_lhs, h40k_recon, h_poly]
  exact eq_of_mul_left_ne h40000ne h_clear

/-- Certificate 1 positivity on `[0, 2.3] x [1/5, 1/4]`:
    `25 * dB/du(k, u) >= 11117/250` and hence `dB/du(k, u) >= 11117/6250 > 0`. -/
theorem dB_du_pos_on_box (k u : K)
    (hk0 : F.zero ≤f k) (hk23 : k ≤f ofRat 23 10)
    (hu15 : ofRat 1 5 ≤f u) (hu14 : u ≤f ofRat 1 4) :
    ofRat 11117 250 ≤f dB_du_25 k u ∧
    ofRat 11117 6250 ≤f dB_du k u ∧
    F.zero <f dB_du k u := by
  let t := k /f ofRat 23 10
  let s := ofInt 20 *f (u -f ofRat 1 5)
  have h23pos : F.zero <f ofRat (K := K) 23 10 := ofRat_pos (by omega) (by omega)
  have h20pos : F.zero <f ofInt (K := K) 20 := ofInt_pos (by omega)
  have ht0 : F.zero ≤f t := div_nonneg_f hk0 h23pos
  have ht1 : t ≤f F.one := by
    have h := div_le_div_of_nonneg_right_f h23pos hk23
    have h1 : ofRat (K := K) 23 10 /f ofRat 23 10 = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel _ (ne_zero_of_lt h23pos)]
    rwa [h1] at h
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
        exact eq_of_mul_left_ne (ne_zero_of_lt h20pos) h20_eq
      rw [← hdiff, F.sub_eq_add_neg, F.sub_eq_add_neg]
      exact add_le_add_f hu14 (F.le_refl _)
    have hm := mul_le_mul_of_nonneg_left_f (le_of_lt_f h20pos) hsub
    rwa [ofInt_mul_ofRat_one (K := K) (d := 20) (by omega)] at hm
  have hk_eq : ofRat 23 10 *f t = k := mul_div_self_pos h23pos
  have hu_eq : ofRat 1 5 +f s /f ofInt 20 = u := by
    have hs_div : s /f ofInt 20 = u -f ofRat 1 5 := by
      dsimp only [s]
      rw [F.div_eq_mul_inv, F.mul_comm (ofInt 20), F.mul_assoc,
          F.mul_inv_cancel (ofInt 20) (ne_zero_of_lt h20pos), mul_one_f]
    rw [hs_div, F.sub_eq_add_neg, F.add_comm u, ← F.add_assoc, add_right_neg_f, F.zero_add]
  have hrecon_eq : dB_du_25 k u = bern_dB_recon t s := by
    have hid := dB_du_bernstein_identity t s
    rwa [hk_eq, hu_eq] at hid
  let cmin := ofRat (K := K) 11117 250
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
    exact hrow _ _ _
      (ofRat_le (by omega) (by omega) (by omega))
      (ofRat_le (by omega) (by omega) (by omega))
      (ofRat_le (by omega) (by omega) (by omega))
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
  have h6250_ge : ofRat (K := K) 11117 6250 ≤f dB_du k u := by
    have h25pos : F.zero <f ofInt (K := K) 25 := ofInt_pos (by omega)
    have hd := div_le_div_of_nonneg_right_f h25pos h25_ge
    have hdiv_eq : cmin /f ofInt 25 = ofRat 11117 6250 := by
      have h6250pos : F.zero <f ofInt (K := K) 6250 := ofInt_pos (by omega)
      have h1 : ofInt (K := K) 6250 *f (cmin /f ofInt 25) = ofInt 11117 := by
        have h6250 : ofInt (K := K) 6250 = ofInt 250 *f ofInt 25 := ofInt_eq_mul_exact 250 25 6250 (by omega)
        rw [h6250, F.mul_assoc, mul_div_self_pos h25pos,
            ofInt_mul_ofRat_exact (c := 250) (n := 11117) (d := 250) (by omega) 11117 (by omega)]
      have h2 : ofInt (K := K) 6250 *f ofRat 11117 6250 = ofInt 11117 :=
        ofInt_mul_ofRat_exact (c := 6250) (n := 11117) (d := 6250) (by omega) 11117 (by omega)
      exact eq_of_mul_left_ne (ne_zero_of_lt h6250pos) (h1.trans h2.symm)
    rwa [hdiv_eq] at hd
  exact ⟨h25_ge, h6250_ge, lt_of_lt_of_le_f (ofRat_pos (by omega) (by omega)) h6250_ge⟩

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
    intro u; unfold B_poly t1_poly t2_poly; rw [F.left_distrib]; congr 1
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
      have hre : (ofInt (K := K) 2 *f ofInt 2) *f (um *f um) = (ofInt 2 *f um) *f (ofInt 2 *f um) :=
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
  exact eq_of_mul_left_ne h600ne h_clear

/-- Quantitative monotonicity of `B_poly(k, u)` for `k in [0, 2.3]` and `1/5 <= u1 <= u2 <= 1/4`. -/
theorem B_poly_mono_on_box (k u1 u2 : K)
    (hk0 : F.zero ≤f k) (hk23 : k ≤f ofRat 23 10)
    (hu1_lo : ofRat 1 5 ≤f u1) (hu2_hi : u2 ≤f ofRat 1 4) (hu12 : u1 ≤f u2) :
    (u2 -f u1) *f ofRat 11117 6250 ≤f (B_poly k u2 -f B_poly k u1) ∧
    B_poly k u1 ≤f B_poly k u2 := by
  have hu1_hi : u1 ≤f ofRat 1 4 := F.le_trans u1 u2 (ofRat 1 4) hu12 hu2_hi
  have hu2_lo : ofRat 1 5 ≤f u2 := F.le_trans (ofRat 1 5) u1 u2 hu1_lo hu12
  have h2pos : F.zero <f ofInt (K := K) 2 := ofInt_pos (by omega)
  have h6pos : F.zero <f ofInt (K := K) 6 := ofInt_pos (by omega)
  let um := (u1 +f u2) /f ofInt 2
  have h2eq_add : (F.one +f F.one : K) = ofInt 2 := by
    change F.one +f F.one = (F.zero +f F.one) +f F.one; rw [F.zero_add]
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
  have hd1 := (dB_du_pos_on_box k u1 hk0 hk23 hu1_lo hu1_hi).2.1
  have hdm := (dB_du_pos_on_box k um hk0 hk23 hum_lo hum_hi).2.1
  have hd2 := (dB_du_pos_on_box k u2 hk0 hk23 hu2_lo hu2_hi).2.1
  let c := ofRat (K := K) 11117 6250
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

/-- Degree-6 polynomial `Q_6(k)` from `push_past_035.py` Certificate 2:
    `u_3(k) - B(k, u_3(k)) = k^2 * Q_6(k) / (43200 * (k^2 + 16)^3)`. -/
def Q6 (k : K) : K :=
  ofInt 1843200 -f
  ofInt 552960 *f k +f
  ofInt 25344 *f (k *f k) -f
  ofInt 41472 *f (k *f k *f k) -f
  ofInt 4160 *f (k *f k *f k *f k) -f
  ofInt 624 *f (k *f k *f k *f k *f k) -f
  ofInt 49 *f (k *f k *f k *f k *f k *f k)

/-- Exact rational degree-6 Bernstein coefficients of `Q_6((23/10)*t)` on `[0, 1]`
    (from `push_past_035.py` Certificate 2, minimum `37041541119 / 1000000 > 0`). -/
def bern_Q6_coeff (j : Nat) : K :=
  match j with
  | 0 => ofInt 1843200
  | 1 => ofInt 1631232
  | 2 => ofRat 178525248 125
  | 3 => ofRat 755550288 625
  | 4 => ofRat 1763019404 1875
  | 5 => ofRat 21560494223 37500
  | _ => ofRat 37041541119 1000000

def bern_Q6_recon (t : K) : K :=
  bern_Q6_coeff 0 *f bern6 0 t +f
  bern_Q6_coeff 1 *f bern6 1 t +f
  bern_Q6_coeff 2 *f bern6 2 t +f
  bern_Q6_coeff 3 *f bern6 3 t +f
  bern_Q6_coeff 4 *f bern6 4 t +f
  bern_Q6_coeff 5 *f bern6 5 t +f
  bern_Q6_coeff 6 *f bern6 6 t

/-- Certificate 2 Bernstein identity on `[0, 2.3]`:
    `Q_6((23/10)*t) = bern_Q6_recon t`. -/
theorem Q6_bernstein_identity (t : K) :
    Q6 (ofRat 23 10 *f t) = bern_Q6_recon t := by
  have h3Mpos : F.zero <f ofInt (K := K) 3000000 := ofInt_pos (by omega)
  have h3Mne := ne_zero_of_lt h3Mpos
  have h10pos : F.zero <f ofInt (K := K) 10 := ofInt_pos (by omega)
  let k := ofRat (K := K) 23 10 *f t
  let k10 := ofInt (K := K) 23 *f t
  have h10_k : ofInt (K := K) 10 *f k = k10 := by
    dsimp only [k, k10]
    rw [← F.mul_assoc, ofInt_mul_ofRat_exact (c := 10) (n := 23) (d := 10) (by omega) 23 (by omega)]
  have h_k2 : ofInt (K := K) 100 *f (k *f k) = k10 *f k10 := by
    rw [ofInt_eq_mul_exact 10 10 100 (by omega)]
    have hre : (ofInt (K := K) 10 *f ofInt 10) *f (k *f k) = (ofInt 10 *f k) *f (ofInt 10 *f k) :=
      ringExpr_sound (env2 (ofInt 10) k)
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
    rw [hre, h10_k]
  have h_k3 : ofInt (K := K) 1000 *f (k *f k *f k) = k10 *f k10 *f k10 := by
    rw [ofInt_eq_mul_exact 100 10 1000 (by omega)]
    have hre : (ofInt (K := K) 100 *f ofInt 10) *f (k *f k *f k) =
        (ofInt 100 *f (k *f k)) *f (ofInt 10 *f k) :=
      ringExpr_sound (env3 (ofInt 100) (ofInt 10) k)
        (rM (rM (rV 0) (rV 1)) (rM (rM (rV 2) (rV 2)) (rV 2)))
        (rM (rM (rV 0) (rM (rV 2) (rV 2))) (rM (rV 1) (rV 2))) (by decide)
    rw [hre, h_k2, h10_k]
  have h_k4 : ofInt (K := K) 10000 *f (k *f k *f k *f k) = k10 *f k10 *f k10 *f k10 := by
    rw [ofInt_eq_mul_exact 1000 10 10000 (by omega)]
    have hre : (ofInt (K := K) 1000 *f ofInt 10) *f (k *f k *f k *f k) =
        (ofInt 1000 *f (k *f k *f k)) *f (ofInt 10 *f k) :=
      ringExpr_sound (env3 (ofInt 1000) (ofInt 10) k)
        (rM (rM (rV 0) (rV 1)) (rM (rM (rM (rV 2) (rV 2)) (rV 2)) (rV 2)))
        (rM (rM (rV 0) (rM (rM (rV 2) (rV 2)) (rV 2))) (rM (rV 1) (rV 2))) (by decide)
    rw [hre, h_k3, h10_k]
  have h_k5 : ofInt (K := K) 100000 *f (k *f k *f k *f k *f k) = k10 *f k10 *f k10 *f k10 *f k10 := by
    rw [ofInt_eq_mul_exact 10000 10 100000 (by omega)]
    have hre : (ofInt (K := K) 10000 *f ofInt 10) *f (k *f k *f k *f k *f k) =
        (ofInt 10000 *f (k *f k *f k *f k)) *f (ofInt 10 *f k) :=
      ringExpr_sound (env3 (ofInt 10000) (ofInt 10) k)
        (rM (rM (rV 0) (rV 1)) (rM (rM (rM (rM (rV 2) (rV 2)) (rV 2)) (rV 2)) (rV 2)))
        (rM (rM (rV 0) (rM (rM (rM (rV 2) (rV 2)) (rV 2)) (rV 2))) (rM (rV 1) (rV 2))) (by decide)
    rw [hre, h_k4, h10_k]
  have h_k6 : ofInt (K := K) 1000000 *f (k *f k *f k *f k *f k *f k) =
      k10 *f k10 *f k10 *f k10 *f k10 *f k10 := by
    rw [ofInt_eq_mul_exact 100000 10 1000000 (by omega)]
    have hre : (ofInt (K := K) 100000 *f ofInt 10) *f (k *f k *f k *f k *f k *f k) =
        (ofInt 100000 *f (k *f k *f k *f k *f k)) *f (ofInt 10 *f k) :=
      ringExpr_sound (env3 (ofInt 100000) (ofInt 10) k)
        (rM (rM (rV 0) (rV 1)) (rM (rM (rM (rM (rM (rV 2) (rV 2)) (rV 2)) (rV 2)) (rV 2)) (rV 2)))
        (rM (rM (rV 0) (rM (rM (rM (rM (rV 2) (rV 2)) (rV 2)) (rV 2)) (rV 2))) (rM (rV 1) (rV 2))) (by decide)
    rw [hre, h_k5, h10_k]
  have h_rhs3M : ofInt (K := K) 3000000 *f bern_Q6_recon t =
      ofInt 5529600000000 *f bern6 0 t +f
      ofInt 4893696000000 *f bern6 1 t +f
      ofInt 4284605952000 *f bern6 2 t +f
      ofInt 3626641382400 *f bern6 3 t +f
      ofInt 2820831046400 *f bern6 4 t +f
      ofInt 1724839537840 *f bern6 5 t +f
      ofInt 111124623357 *f bern6 6 t := by
    unfold bern_Q6_recon
    rw [F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib,
        ← F.mul_assoc (ofInt 3000000), ← F.mul_assoc (ofInt 3000000), ← F.mul_assoc (ofInt 3000000),
        ← F.mul_assoc (ofInt 3000000), ← F.mul_assoc (ofInt 3000000), ← F.mul_assoc (ofInt 3000000),
        ← F.mul_assoc (ofInt 3000000)]
    have c0 : ofInt (K := K) 3000000 *f bern_Q6_coeff 0 = ofInt 5529600000000 :=
      ofInt_mul_exact 3000000 1843200 5529600000000 (by omega)
    have c1 : ofInt (K := K) 3000000 *f bern_Q6_coeff 1 = ofInt 4893696000000 :=
      ofInt_mul_exact 3000000 1631232 4893696000000 (by omega)
    have c2 : ofInt (K := K) 3000000 *f bern_Q6_coeff 2 = ofInt 4284605952000 :=
      ofInt_mul_ofRat_exact (c := 3000000) (n := 178525248) (d := 125) (by omega) 4284605952000 (by omega)
    have c3 : ofInt (K := K) 3000000 *f bern_Q6_coeff 3 = ofInt 3626641382400 :=
      ofInt_mul_ofRat_exact (c := 3000000) (n := 755550288) (d := 625) (by omega) 3626641382400 (by omega)
    have c4 : ofInt (K := K) 3000000 *f bern_Q6_coeff 4 = ofInt 2820831046400 :=
      ofInt_mul_ofRat_exact (c := 3000000) (n := 1763019404) (d := 1875) (by omega) 2820831046400 (by omega)
    have c5 : ofInt (K := K) 3000000 *f bern_Q6_coeff 5 = ofInt 1724839537840 :=
      ofInt_mul_ofRat_exact (c := 3000000) (n := 21560494223) (d := 37500) (by omega) 1724839537840 (by omega)
    have c6 : ofInt (K := K) 3000000 *f bern_Q6_coeff 6 = ofInt 111124623357 :=
      ofInt_mul_ofRat_exact (c := 3000000) (n := 37041541119) (d := 1000000) (by omega) 111124623357 (by omega)
    rw [c0, c1, c2, c3, c4, c5, c6]
  have h_lhs1M : ofInt (K := K) 1000000 *f Q6 k =
      ofInt 1843200000000 -f
      ofInt 55296000000 *f k10 +f
      ofInt 253440000 *f (k10 *f k10) -f
      ofInt 41472000 *f (k10 *f k10 *f k10) -f
      ofInt 416000 *f (k10 *f k10 *f k10 *f k10) -f
      ofInt 6240 *f (k10 *f k10 *f k10 *f k10 *f k10) -f
      ofInt 49 *f (k10 *f k10 *f k10 *f k10 *f k10 *f k10) := by
    unfold Q6
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg,
        F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib,
        mul_neg_f, mul_neg_f, mul_neg_f, mul_neg_f, mul_neg_f]
    have t0 : ofInt (K := K) 1000000 *f ofInt 1843200 = ofInt 1843200000000 :=
      ofInt_mul_exact 1000000 1843200 1843200000000 (by omega)
    have t1 : ofInt (K := K) 1000000 *f (ofInt 552960 *f k) = ofInt 55296000000 *f k10 := by
      rw [ofInt_eq_mul_exact 100000 10 1000000 (by omega)]
      have hre : (ofInt (K := K) 100000 *f ofInt 10) *f (ofInt 552960 *f k) =
          (ofInt 100000 *f ofInt 552960) *f (ofInt 10 *f k) :=
        ringExpr_sound (env4 (ofInt 100000) (ofInt 10) (ofInt 552960) k)
          (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
      rw [hre, h10_k, ofInt_mul_exact 100000 552960 55296000000 (by omega)]
    have t2 : ofInt (K := K) 1000000 *f (ofInt 25344 *f (k *f k)) = ofInt 253440000 *f (k10 *f k10) := by
      rw [ofInt_eq_mul_exact 10000 100 1000000 (by omega)]
      have hre : (ofInt (K := K) 10000 *f ofInt 100) *f (ofInt 25344 *f (k *f k)) =
          (ofInt 10000 *f ofInt 25344) *f (ofInt 100 *f (k *f k)) :=
        ringExpr_sound (env4 (ofInt 10000) (ofInt 100) (ofInt 25344) (k *f k))
          (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
      rw [hre, h_k2, ofInt_mul_exact 10000 25344 253440000 (by omega)]
    have t3 : ofInt (K := K) 1000000 *f (ofInt 41472 *f (k *f k *f k)) = ofInt 41472000 *f (k10 *f k10 *f k10) := by
      rw [ofInt_eq_mul_exact 1000 1000 1000000 (by omega)]
      have hre : (ofInt (K := K) 1000 *f ofInt 1000) *f (ofInt 41472 *f (k *f k *f k)) =
          (ofInt 1000 *f ofInt 41472) *f (ofInt 1000 *f (k *f k *f k)) :=
        ringExpr_sound (env4 (ofInt 1000) (ofInt 1000) (ofInt 41472) (k *f k *f k))
          (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
      rw [hre, h_k3, ofInt_mul_exact 1000 41472 41472000 (by omega)]
    have t4 : ofInt (K := K) 1000000 *f (ofInt 4160 *f (k *f k *f k *f k)) =
        ofInt 416000 *f (k10 *f k10 *f k10 *f k10) := by
      rw [ofInt_eq_mul_exact 100 10000 1000000 (by omega)]
      have hre : (ofInt (K := K) 100 *f ofInt 10000) *f (ofInt 4160 *f (k *f k *f k *f k)) =
          (ofInt 100 *f ofInt 4160) *f (ofInt 10000 *f (k *f k *f k *f k)) :=
        ringExpr_sound (env4 (ofInt 100) (ofInt 10000) (ofInt 4160) (k *f k *f k *f k))
          (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
      rw [hre, h_k4, ofInt_mul_exact 100 4160 416000 (by omega)]
    have t5 : ofInt (K := K) 1000000 *f (ofInt 624 *f (k *f k *f k *f k *f k)) =
        ofInt 6240 *f (k10 *f k10 *f k10 *f k10 *f k10) := by
      rw [ofInt_eq_mul_exact 10 100000 1000000 (by omega)]
      have hre : (ofInt (K := K) 10 *f ofInt 100000) *f (ofInt 624 *f (k *f k *f k *f k *f k)) =
          (ofInt 10 *f ofInt 624) *f (ofInt 100000 *f (k *f k *f k *f k *f k)) :=
        ringExpr_sound (env4 (ofInt 10) (ofInt 100000) (ofInt 624) (k *f k *f k *f k *f k))
          (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
      rw [hre, h_k5, ofInt_mul_exact 10 624 6240 (by omega)]
    have t6 : ofInt (K := K) 1000000 *f (ofInt 49 *f (k *f k *f k *f k *f k *f k)) =
        ofInt 49 *f (k10 *f k10 *f k10 *f k10 *f k10 *f k10) := by
      have hre : ofInt (K := K) 1000000 *f (ofInt 49 *f (k *f k *f k *f k *f k *f k)) =
          ofInt 49 *f (ofInt 1000000 *f (k *f k *f k *f k *f k *f k)) :=
        ringExpr_sound (env3 (ofInt 1000000) (ofInt 49) (k *f k *f k *f k *f k *f k))
          (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 1) (rM (rV 0) (rV 2))) (by decide)
      rw [hre, h_k6]
    rw [t0, t1, t2, t3, t4, t5, t6, ← F.sub_eq_add_neg, ← F.sub_eq_add_neg, ← F.sub_eq_add_neg,
        ← F.sub_eq_add_neg, ← F.sub_eq_add_neg]
  have h_poly : ofInt (K := K) 3 *f (ofInt 1000000 *f Q6 k) =
      ofInt 5529600000000 *f bern6 0 t +f
      ofInt 4893696000000 *f bern6 1 t +f
      ofInt 4284605952000 *f bern6 2 t +f
      ofInt 3626641382400 *f bern6 3 t +f
      ofInt 2820831046400 *f bern6 4 t +f
      ofInt 1724839537840 *f bern6 5 t +f
      ofInt 111124623357 *f bern6 6 t := by
    rw [h_lhs1M]
    dsimp only [k10, bern6]
    let et := rV 0
    let ek10 := rM (rC 23) et
    let es := rS r1 et
    let eQ :=
      rS (rS (rS (rS (rA (rS (rC 1843200000000) (rM (rC 55296000000) ek10))
                             (rM (rC 253440000) (rPow ek10 2)))
                         (rM (rC 41472000) (rPow ek10 3)))
                     (rM (rC 416000) (rPow ek10 4)))
                 (rM (rC 6240) (rPow ek10 5)))
             (rM (rC 49) (rPow ek10 6))
    let eb0 := rPow es 6
    let eb1 := rM (rM (rC 6) et) (rPow es 5)
    let eb2 := rM (rM (rC 15) (rPow et 2)) (rPow es 4)
    let eb3 := rM (rM (rC 20) (rPow et 3)) (rPow es 3)
    let eb4 := rM (rM (rC 15) (rPow et 4)) (rPow es 2)
    let eb5 := rM (rM (rC 6) (rPow et 5)) es
    let eb6 := rPow et 6
    let rhs :=
      rA (rA (rA (rA (rA (rA (rM (rC 5529600000000) eb0) (rM (rC 4893696000000) eb1))
                             (rM (rC 4284605952000) eb2))
                         (rM (rC 3626641382400) eb3))
                     (rM (rC 2820831046400) eb4))
                 (rM (rC 1724839537840) eb5))
             (rM (rC 111124623357) eb6)
    exact ringExpr_sound (env1 t) (rM (rC 3) eQ) rhs (by decide)
  have h_clear : ofInt (K := K) 3000000 *f Q6 k = ofInt 3000000 *f bern_Q6_recon t := by
    rw [ofInt_eq_mul_exact 3 1000000 3000000 (by omega), F.mul_assoc]
    rw [← F.mul_assoc, ← ofInt_eq_mul_exact 3 1000000 3000000 (by omega)] at h_poly
    rw [← F.mul_assoc, ← ofInt_eq_mul_exact 3 1000000 3000000 (by omega)]
    exact h_poly.trans h_rhs3M.symm
  exact eq_of_mul_left_ne h3Mne h_clear

/-- Certificate 2 positivity on `[0, 2.3]`:
    for all `k in [0, 23/10]`, `Q_6(k) >= 37041541119 / 1000000 > 0`. -/
theorem Q6_pos_on_0_23 (k : K) (hk0 : F.zero ≤f k) (hk23 : k ≤f ofRat 23 10) :
    ofRat 37041541119 1000000 ≤f Q6 k ∧ F.zero <f Q6 k := by
  let t := k /f ofRat 23 10
  have h23pos : F.zero <f ofRat (K := K) 23 10 := ofRat_pos (by omega) (by omega)
  have ht0 : F.zero ≤f t := div_nonneg_f hk0 h23pos
  have ht1 : t ≤f F.one := by
    have h := div_le_div_of_nonneg_right_f h23pos hk23
    have h1 : ofRat (K := K) 23 10 /f ofRat 23 10 = F.one := by
      rw [F.div_eq_mul_inv, F.mul_inv_cancel _ (ne_zero_of_lt h23pos)]
    rwa [h1] at h
  have hk_eq : ofRat 23 10 *f t = k := mul_div_self_pos h23pos
  have hrecon : Q6 k = bern_Q6_recon t := by
    have hid := Q6_bernstein_identity t
    rwa [hk_eq] at hid
  let cmin := ofRat (K := K) 37041541119 1000000
  have toRatEq : ∀ m : Int, ofRat (K := K) m 1 = ofInt m := by
    intro m; unfold ofRat; rw [F.div_eq_mul_inv, ofInt_one, inv_one_f, mul_one_f]
  have h0 : cmin ≤f bern_Q6_coeff 0 := by
    change cmin ≤f ofInt 1843200; rw [← toRatEq]; exact ofRat_le (by omega) (by omega) (by omega)
  have h1 : cmin ≤f bern_Q6_coeff 1 := by
    change cmin ≤f ofInt 1631232; rw [← toRatEq]; exact ofRat_le (by omega) (by omega) (by omega)
  have h2 : cmin ≤f bern_Q6_coeff 2 := by
    change cmin ≤f ofRat 178525248 125; exact ofRat_le (by omega) (by omega) (by omega)
  have h3 : cmin ≤f bern_Q6_coeff 3 := by
    change cmin ≤f ofRat 755550288 625; exact ofRat_le (by omega) (by omega) (by omega)
  have h4 : cmin ≤f bern_Q6_coeff 4 := by
    change cmin ≤f ofRat 1763019404 1875; exact ofRat_le (by omega) (by omega) (by omega)
  have h5 : cmin ≤f bern_Q6_coeff 5 := by
    change cmin ≤f ofRat 21560494223 37500; exact ofRat_le (by omega) (by omega) (by omega)
  have h6 : cmin ≤f bern_Q6_coeff 6 := by
    change cmin ≤f ofRat 37041541119 1000000; exact ofRat_le (by omega) (by omega) (by omega)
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
  have hge : cmin ≤f Q6 k := by rwa [hrecon]
  exact ⟨hge, lt_of_lt_of_le_f (ofRat_pos (by omega) (by omega)) hge⟩

/-- Exact rational identity for `u_3(k) - B(k, u_3(k))`:
    `u_3(k) - B(k, u_3(k)) = k^2 * Q_6(k) / (43200 * (k^2 + 16)^3)`. -/
theorem u3_sub_B_u3_identity (k : K) :
    let q := k *f k +f ofInt 16
    u3 k -f B_poly k (u3 k) =
      (k *f k *f Q6 k) /f (ofInt 43200 *f (q *f q *f q)) := by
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
  have h_den_u3 : (ofInt 43200 *f (q *f q *f q)) *f u3 k = ofInt 25 *f (D *f D *f N) := by
    rw [h43200_eq, F.mul_assoc (ofInt 25), F.mul_assoc (D *f D) D (u3 k), hD_u3]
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
        · have h_re : ((D *f D) *f D) *f (ofInt 3 *f (u3 k *f u3 k)) =
              ofInt 3 *f (D *f ((D *f D) *f (u3 k *f u3 k))) :=
            ringExpr_sound (env2 D (u3 k))
              (rM (rM (rM (rV 0) (rV 0)) (rV 0)) (rM (rC 3) (rM (rV 1) (rV 1))))
              (rM (rC 3) (rM (rV 0) (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1))))) (by decide)
          rw [h_re, hD2_u3]
      · have h_re : (D *f D *f D) *f ((ofInt 20 +f k *f k) *f (u3 k *f u3 k *f u3 k)) =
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
  have h_poly :
      ofInt 25 *f (D *f D *f N) -f
      (ofInt 25 *f ((-f (D *f D *f N)) +f ofInt 3 *f (D *f (N *f N)) +f (ofInt 20 +f k *f k) *f (N *f N *f N)) +f
       ofInt 3 *f (D -f ofInt 4 *f N) *f ((D +f (k +f F.one) *f N) *f (D +f (k +f F.one) *f N))) =
      k *f k *f Q6 k := by
    dsimp only [q, D, N, Q6]
    let ek := rV 0
    let eq := rA (rM ek ek) (rC 16)
    let eD := rM (rC 12) eq
    let eN := rA (rC 48) (rM ek ek)
    let e_lhs := rS (rM (rC 25) (rM (rM eD eD) eN))
      (rA (rM (rC 25) (rA (rA (rN (rM (rM eD eD) eN))
                               (rM (rC 3) (rM eD (rM eN eN))))
                           (rM (rA (rC 20) (rM ek ek)) (rM (rM eN eN) eN))))
          (rM (rM (rC 3) (rS eD (rM (rC 4) eN)))
              (rM (rA eD (rM (rA ek r1) eN)) (rA eD (rM (rA ek r1) eN)))))
    let eQ6 :=
      rS (rS (rS (rS (rA (rS (rC 1843200) (rM (rC 552960) ek))
                             (rM (rC 25344) (rPow ek 2)))
                         (rM (rC 41472) (rPow ek 3)))
                     (rM (rC 4160) (rPow ek 4)))
                 (rM (rC 624) (rPow ek 5)))
             (rM (rC 49) (rPow ek 6))
    let e_rhs := rM (rM ek ek) eQ6
    exact ringExpr_sound (env1 k) e_lhs e_rhs (by decide)
  have h_clear : (ofInt 43200 *f (q *f q *f q)) *f (u3 k -f B_poly k (u3 k)) = k *f k *f Q6 k := by
    rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg, h_den_u3, h_den_B, h_poly]
  have hm := congrArg (fun x => (ofInt 43200 *f (q *f q *f q))⁻¹ᶠ *f x) h_clear
  rw [← F.mul_assoc, inv_mul_cancel_f _ hden_ne, F.one_mul, F.mul_comm _ (k *f k *f Q6 k),
      ← F.div_eq_mul_inv] at hm
  exact hm

/-- Certificate 2 conclusion on `[0, 2.3]`:
    `B(k, u_3(k)) <= u_3(k) <= 1/4` for all `k in [0, 23/10]`,
    with strict inequality `<` for `k in (0, 23/10]`. -/
theorem B_u3_le_u3_and_quarter (k : K) (hk0 : F.zero ≤f k) (hk23 : k ≤f ofRat 23 10) :
    B_poly k (u3 k) ≤f u3 k ∧
    u3 k ≤f ofRat 1 4 ∧
    (F.zero <f k → B_poly k (u3 k) <f u3 k ∧ u3 k <f ofRat 1 4) := by
  have hQ6 := Q6_pos_on_0_23 k hk0 hk23
  have hqpos : F.zero <f (k *f k +f ofInt 16) := pos_16_add_sq k
  have hden_pos : F.zero <f (ofInt 43200 *f ((k *f k +f ofInt 16) *f (k *f k +f ofInt 16) *f (k *f k +f ofInt 16))) :=
    mul_pos_f (ofInt_pos (by omega)) (mul_pos_f (mul_pos_f hqpos hqpos) hqpos)
  have hle_u3 : B_poly k (u3 k) ≤f u3 k := by
    apply le_of_sub_nonneg_f
    rw [u3_sub_B_u3_identity k]
    exact div_nonneg_f (F.mul_nonneg (k *f k) (Q6 k) (sq_nonneg_f k) (le_of_lt_f hQ6.2)) hden_pos
  refine ⟨hle_u3, u3_le_quarter k, ?_⟩
  intro hk_pos
  refine ⟨?_, ?_⟩
  · apply lt_of_sub_pos_f
    rw [u3_sub_B_u3_identity k]
    exact div_pos_f (mul_pos_f (mul_pos_f hk_pos hk_pos) hQ6.2) hden_pos
  · apply lt_of_sub_pos_f
    rw [quarter_sub_u3]
    exact div_pos_f (mul_pos_f hk_pos hk_pos) (mul_pos_f (ofInt_pos (by omega)) hqpos)

/-- Main Upgraded `[0, 2.3]` Analytical Beckmann Upper Bound Theorem (`push_past_035.py` Theorem 1):
    For all `kappa in [0, 23/10]`, any `I_C in [u_2(kappa), u_3(kappa)]`, and any averages
    `T1_avg <= t1_poly(kappa, I_C)` and `T2_avg <= t2_poly(kappa, I_C)`,
      `T1_avg + T2_avg <= B(kappa, I_C) <= B(kappa, u_3(kappa)) <= u_3(kappa) <= 1/4`. -/
theorem beckmann_joint_le_u3_and_quarter (k IC T1_avg T2_avg : K)
    (hk0 : F.zero ≤f k) (hk23 : k ≤f ofRat 23 10)
    (hIC_lo : u2 k ≤f IC) (hIC_hi : IC ≤f u3 k)
    (hT1 : T1_avg ≤f t1_poly k IC) (hT2 : T2_avg ≤f t2_poly k IC) :
    T1_avg +f T2_avg ≤f B_poly k IC ∧
    B_poly k IC ≤f B_poly k (u3 k) ∧
    B_poly k (u3 k) ≤f u3 k ∧
    u3 k ≤f ofRat 1 4 ∧
    T1_avg +f T2_avg ≤f u3 k ∧
    T1_avg +f T2_avg ≤f ofRat 1 4 := by
  have hub := u2_u3_bounds_on_0_23 k hk0 hk23
  have h15_u2 : ofRat (K := K) 1 5 ≤f u2 k :=
    F.le_trans _ _ _ (le_of_lt_f hub.1) hub.2.1
  have h15_IC : ofRat (K := K) 1 5 ≤f IC := F.le_trans _ _ _ h15_u2 hIC_lo
  have hB_sum : T1_avg +f T2_avg ≤f B_poly k IC := by
    unfold B_poly; exact add_le_add_f hT1 hT2
  have hB_mono : B_poly k IC ≤f B_poly k (u3 k) :=
    (B_poly_mono_on_box k IC (u3 k) hk0 hk23 h15_IC hub.2.2.2.1 hIC_hi).2
  have hB_u3 := B_u3_le_u3_and_quarter k hk0 hk23
  have h_tot_u3 : T1_avg +f T2_avg ≤f u3 k :=
    F.le_trans _ _ _ hB_sum (F.le_trans _ _ _ hB_mono hB_u3.1)
  have h_tot_q : T1_avg +f T2_avg ≤f ofRat 1 4 :=
    F.le_trans _ _ _ h_tot_u3 hB_u3.2.1
  exact ⟨hB_sum, hB_mono, hB_u3.1, hB_u3.2.1, h_tot_u3, h_tot_q⟩

/-- Sharpness & `kappa = 2.3` endpoint certificate:
    `u_3(23/10) = 5329/25548`,
    `B(23/10, 5329/25548) = 321333512029187/1543998830240000 < 5329/25548 < 1/4`,
    and `B(0, 1/4) = 1/4`. -/
theorem endpoint_kappa_23_sharp :
    u3 (K := K) (ofRat 23 10) = ofRat 5329 25548 ∧
    B_poly (K := K) (ofRat 23 10) (ofRat 5329 25548) = ofRat 321333512029187 1543998830240000 ∧
    ofRat (K := K) 321333512029187 1543998830240000 <f ofRat 5329 25548 ∧
    ofRat (K := K) 5329 25548 <f ofRat 1 4 ∧
    B_poly (K := K) F.zero (ofRat 1 4) = ofRat 1 4 := by
  have hu3_23 : u3 (K := K) (ofRat 23 10) = ofRat 5329 25548 :=
    (u2_u3_bounds_on_0_23 (ofRat 23 10) (ofRat_nonneg (by omega) (by omega)) (F.le_refl _)).2.2.2.2.2
  have hB23 : B_poly (K := K) (ofRat 23 10) (ofRat 5329 25548) =
      ofRat 321333512029187 1543998830240000 := by
    have hC416pos : F.zero <f ofInt (K := K) 41687968416480000 := ofInt_pos (by omega)
    have hC416ne := ne_zero_of_lt hC416pos
    have hu1 : ofInt (K := K) 25548 *f ofRat 5329 25548 = ofInt 5329 :=
      ofInt_mul_ofRat_exact (c := 25548) (n := 5329) (d := 25548) (by omega) 5329 (by omega)
    have hu2 : ofInt (K := K) 652700304 *f (ofRat 5329 25548 *f ofRat 5329 25548) = ofInt 28398241 := by
      rw [ofInt_eq_mul_exact 25548 25548 652700304 (by omega)]
      have hre : (ofInt (K := K) 25548 *f ofInt 25548) *f (ofRat 5329 25548 *f ofRat 5329 25548) =
          (ofInt 25548 *f ofRat 5329 25548) *f (ofInt 25548 *f ofRat 5329 25548) :=
        ringExpr_sound (env2 (ofInt 25548) (ofRat 5329 25548))
          (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
          (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
      rw [hre, hu1, ofInt_mul_exact 5329 5329 28398241 (by omega)]
    have hu3 : ofInt (K := K) 16675187366592 *f (ofRat 5329 25548 *f ofRat 5329 25548 *f ofRat 5329 25548) =
        ofInt 151334226289 := by
      rw [ofInt_eq_mul_exact 25548 652700304 16675187366592 (by omega)]
      have hre : (ofInt (K := K) 25548 *f ofInt 652700304) *f
          ((ofRat 5329 25548 *f ofRat 5329 25548) *f ofRat 5329 25548) =
          (ofInt 25548 *f ofRat 5329 25548) *f (ofInt 652700304 *f (ofRat 5329 25548 *f ofRat 5329 25548)) :=
        ringExpr_sound (env3 (ofInt 25548) (ofInt 652700304) (ofRat 5329 25548))
          (rM (rM (rV 0) (rV 1)) (rM (rM (rV 2) (rV 2)) (rV 2)))
          (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rM (rV 2) (rV 2)))) (by decide)
      rw [hre, hu1, hu2, ofInt_mul_exact 5329 28398241 151334226289 (by omega)]
    have h100_20k2 : ofInt (K := K) 100 *f (ofInt 20 +f ofRat 23 10 *f ofRat 23 10) = ofInt 2529 := by
      have h100_23sq : ofInt (K := K) 100 *f (ofRat 23 10 *f ofRat 23 10) = ofInt 529 := by
        rw [ofInt_eq_mul_exact 10 10 100 (by omega)]
        have hre : (ofInt (K := K) 10 *f ofInt 10) *f (ofRat 23 10 *f ofRat 23 10) =
            (ofInt 10 *f ofRat 23 10) *f (ofInt 10 *f ofRat 23 10) :=
          ringExpr_sound (env2 (ofInt 10) (ofRat 23 10))
            (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
            (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (by decide)
        rw [hre, ofInt_mul_ofRat_exact (c := 10) (n := 23) (d := 10) (by omega) 23 (by omega),
            ofInt_mul_exact 23 23 529 (by omega)]
      rw [F.left_distrib, ofInt_mul_exact 100 20 2000 (by omega), h100_23sq,
          ofInt_add_exact 2000 529 2529 (by omega)]
    have ht1_23 : ofInt (K := K) 1667518736659200 *f t1_poly (ofRat 23 10) (ofRat 5329 25548) =
        ofInt 252555744603681 := by
      unfold t1_poly
      rw [F.left_distrib, F.left_distrib, mul_neg_f]
      have ha : ofInt (K := K) 1667518736659200 *f ofRat 5329 25548 = ofInt 347823992001600 :=
        ofInt_mul_ofRat_exact (c := 1667518736659200) (n := 5329) (d := 25548) (by omega)
          347823992001600 (by omega)
      have hb : ofInt (K := K) 1667518736659200 *f (ofInt 3 *f (ofRat 5329 25548 *f ofRat 5329 25548)) =
          ofInt 217655478320400 := by
        have heq : ofInt (K := K) 1667518736659200 = ofInt 2554800 *f ofInt 652700304 :=
          ofInt_eq_mul_exact 2554800 652700304 1667518736659200 (by omega)
        have hre : (ofInt (K := K) 2554800 *f ofInt 652700304) *f
            (ofInt 3 *f (ofRat 5329 25548 *f ofRat 5329 25548)) =
            (ofInt 2554800 *f ofInt 3) *f (ofInt 652700304 *f (ofRat 5329 25548 *f ofRat 5329 25548)) :=
          ringExpr_sound (env4 (ofInt 2554800) (ofInt 652700304) (ofInt 3) (ofRat 5329 25548 *f ofRat 5329 25548))
            (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
            (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
        rw [heq, hre, hu2, ofInt_mul_exact 2554800 3 7664400 (by omega),
            ofInt_mul_exact 7664400 28398241 217655478320400 (by omega)]
      have hc : ofInt (K := K) 1667518736659200 *f
          ((ofInt 20 +f ofRat 23 10 *f ofRat 23 10) *f
            (ofRat 5329 25548 *f ofRat 5329 25548 *f ofRat 5329 25548)) =
          ofInt 382724258284881 := by
        have heq : ofInt (K := K) 1667518736659200 = ofInt 100 *f ofInt 16675187366592 :=
          ofInt_eq_mul_exact 100 16675187366592 1667518736659200 (by omega)
        have hre : (ofInt (K := K) 100 *f ofInt 16675187366592) *f
            ((ofInt 20 +f ofRat 23 10 *f ofRat 23 10) *f
              (ofRat 5329 25548 *f ofRat 5329 25548 *f ofRat 5329 25548)) =
            (ofInt 100 *f (ofInt 20 +f ofRat 23 10 *f ofRat 23 10)) *f
              (ofInt 16675187366592 *f (ofRat 5329 25548 *f ofRat 5329 25548 *f ofRat 5329 25548)) :=
          ringExpr_sound
            (env4 (ofInt 100) (ofInt 16675187366592)
              (ofInt 20 +f ofRat 23 10 *f ofRat 23 10)
              (ofRat 5329 25548 *f ofRat 5329 25548 *f ofRat 5329 25548))
            (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
            (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
        rw [heq, hre, h100_20k2, hu3, ofInt_mul_exact 2529 151334226289 382724258284881 (by omega)]
      rw [ha, hb, hc, ← ofInt_neg,
          ofInt_add_exact (-347823992001600) 217655478320400 (-130168513681200) (by omega),
          ofInt_add_exact (-130168513681200) 382724258284881 252555744603681 (by omega)]
    have ht2_23 : ofInt (K := K) 41687968416480000 *f t2_poly (ofRat 23 10) (ofRat 5329 25548) =
        ofInt 2362111209696024 := by
      unfold t2_poly
      have hC_eq : ofInt (K := K) 41687968416480000 =
          ofInt 25 *f (ofInt 25548 *f (ofInt 255480 *f ofInt 255480)) := by
        rw [ofInt_mul_exact 255480 255480 65270030400 (by omega),
            ofInt_mul_exact 25548 65270030400 1667518736659200 (by omega),
            ofInt_mul_exact 25 1667518736659200 41687968416480000 (by omega)]
      have h25_325 : ofInt (K := K) 25 *f ofRat 3 25 = ofInt 3 :=
        ofInt_mul_ofRat_exact (c := 25) (n := 3) (d := 25) (by omega) 3 (by omega)
      have h_a : ofInt (K := K) 25548 *f (F.one -f ofInt 4 *f ofRat 5329 25548) = ofInt 4232 := by
        rw [F.sub_eq_add_neg, F.left_distrib, mul_one_f, mul_neg_f,
            ← F.mul_assoc, F.mul_comm (ofInt 25548) (ofInt 4), F.mul_assoc, hu1,
            ofInt_mul_exact 4 5329 21316 (by omega), ← ofInt_neg,
            ofInt_add_exact 25548 (-21316) 4232 (by omega)]
      have h_b : ofInt (K := K) 255480 *f (F.one +f (ofRat 23 10 +f F.one) *f ofRat 5329 25548) =
          ofInt 431337 := by
        have h10_k1 : ofInt (K := K) 10 *f (ofRat 23 10 +f F.one) = ofInt 33 := by
          rw [F.left_distrib, mul_one_f,
              ofInt_mul_ofRat_exact (c := 10) (n := 23) (d := 10) (by omega) 23 (by omega),
              ofInt_add_exact 23 10 33 (by omega)]
        have h255480eq : ofInt (K := K) 255480 = ofInt 10 *f ofInt 25548 :=
          ofInt_eq_mul_exact 10 25548 255480 (by omega)
        have hre : (ofInt (K := K) 10 *f ofInt 25548) *f ((ofRat 23 10 +f F.one) *f ofRat 5329 25548) =
            (ofInt 10 *f (ofRat 23 10 +f F.one)) *f (ofInt 25548 *f ofRat 5329 25548) :=
          ringExpr_sound (env4 (ofInt 10) (ofInt 25548) (ofRat 23 10 +f F.one) (ofRat 5329 25548))
            (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
            (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) (by decide)
        rw [F.left_distrib, mul_one_f, h255480eq, hre, h10_k1, hu1,
            ofInt_mul_exact 33 5329 175857 (by omega),
            ofInt_mul_exact 10 25548 255480 (by omega),
            ofInt_add_exact 255480 175857 431337 (by omega)]
      have h_re :
          (ofInt (K := K) 25 *f (ofInt 25548 *f (ofInt 255480 *f ofInt 255480))) *f
            ((ofRat 3 25 *f (F.one -f ofInt 4 *f ofRat 5329 25548)) *f
              ((F.one +f (ofRat 23 10 +f F.one) *f ofRat 5329 25548) *f
               (F.one +f (ofRat 23 10 +f F.one) *f ofRat 5329 25548))) =
          ((ofInt 25 *f ofRat 3 25) *f (ofInt 25548 *f (F.one -f ofInt 4 *f ofRat 5329 25548))) *f
            ((ofInt 255480 *f (F.one +f (ofRat 23 10 +f F.one) *f ofRat 5329 25548)) *f
             (ofInt 255480 *f (F.one +f (ofRat 23 10 +f F.one) *f ofRat 5329 25548))) :=
        ringExpr_sound
          (fun idx : Nat => (match idx with
            | 0 => ofInt (K := K) 25 | 1 => ofInt 25548 | 2 => ofInt 255480 | 3 => ofRat 3 25
            | 4 => F.one -f ofInt 4 *f ofRat 5329 25548
            | _ => F.one +f (ofRat 23 10 +f F.one) *f ofRat 5329 25548 : K))
          (rM (rM (rV 0) (rM (rV 1) (rM (rV 2) (rV 2)))) (rM (rM (rV 3) (rV 4)) (rM (rV 5) (rV 5))))
          (rM (rM (rM (rV 0) (rV 3)) (rM (rV 1) (rV 4))) (rM (rM (rV 2) (rV 5)) (rM (rV 2) (rV 5))))
          (by decide)
      rw [hC_eq, h_re, h25_325, h_a, h_b,
          ofInt_mul_exact 3 4232 12696 (by omega),
          ofInt_mul_exact 431337 431337 186051607569 (by omega),
          ofInt_mul_exact 12696 186051607569 2362111209696024 (by omega)]
    have hC_B : ofInt (K := K) 41687968416480000 *f B_poly (ofRat 23 10) (ofRat 5329 25548) =
        ofInt 8676004824788049 := by
      unfold B_poly
      rw [F.left_distrib]
      have hC_t1 : ofInt (K := K) 41687968416480000 *f t1_poly (ofRat 23 10) (ofRat 5329 25548) =
          ofInt 6313893615092025 := by
        have heq : ofInt (K := K) 41687968416480000 = ofInt 25 *f ofInt 1667518736659200 :=
          ofInt_eq_mul_exact 25 1667518736659200 41687968416480000 (by omega)
        rw [heq, F.mul_assoc, ht1_23,
            ofInt_mul_exact 25 252555744603681 6313893615092025 (by omega)]
      rw [hC_t1, ht2_23]
      exact ofInt_add_exact 6313893615092025 2362111209696024 8676004824788049 (by omega)
    have hC_rhs : ofInt (K := K) 41687968416480000 *f ofRat 321333512029187 1543998830240000 =
        ofInt 8676004824788049 :=
      ofInt_mul_ofRat_exact (c := 41687968416480000) (n := 321333512029187)
        (d := 1543998830240000) (by omega) 8676004824788049 (by omega)
    exact eq_of_mul_left_ne hC416ne (hC_B.trans hC_rhs.symm)
  have hlt1 : ofRat (K := K) 321333512029187 1543998830240000 <f ofRat 5329 25548 := by
    apply lt_of_sub_pos_f
    have hpos : F.zero <f ofInt (K := K) (1543998830240000 * 25548) := ofInt_pos (by omega)
    apply lt_of_mul_lt_mul_left_pos_f hpos
    rw [mul_zero_f, F.sub_eq_add_neg, F.left_distrib, mul_neg_f,
        ofInt_mul_ofRat_exact (c := 1543998830240000 * 25548) (n := 5329) (d := 25548) (by omega)
          (5329 * 1543998830240000) (by omega),
        ofInt_mul_ofRat_exact (c := 1543998830240000 * 25548) (n := 321333512029187)
          (d := 1543998830240000) (by omega) (321333512029187 * 25548) (by omega),
        ← ofInt_neg, ← ofInt_add]
    exact ofInt_pos (by omega)
  have hlt2 : ofRat (K := K) 5329 25548 <f ofRat 1 4 := by
    apply lt_of_sub_pos_f
    have hpos : F.zero <f ofInt (K := K) (4 * 25548) := ofInt_pos (by omega)
    apply lt_of_mul_lt_mul_left_pos_f hpos
    rw [mul_zero_f, F.sub_eq_add_neg, F.left_distrib, mul_neg_f,
        ofInt_mul_ofRat_exact (c := 4 * 25548) (n := 1) (d := 4) (by omega) 25548 (by omega),
        ofInt_mul_ofRat_exact (c := 4 * 25548) (n := 5329) (d := 25548) (by omega) (4 * 5329) (by omega),
        ← ofInt_neg, ← ofInt_add]
    exact ofInt_pos (by omega)
  exact ⟨hu3_23, hB23, hlt1, hlt2, B_at_zero_quarter⟩


-- ============================================================================
-- SECTION 7: DOBRUSHIN CONTRACTION, CLUSTER OBLIGATION, & WIGHTMAN MASS GAP
-- ============================================================================

/-- Universal rod-packing contraction interface on `[0, 2.3]`, combining:
    - `maxDynNbrs <= 12` (discharged on `Z^4` by `z4DynNbrs_universal` and on all
      `[0, L-1]^4` boxes `L >= 2` by `maxDynamicalNbrs_universal`),
    - `D_W1 kappa <= u_3(kappa) <= 1/4` for `kappa in [0, 23/10]` (discharged by
      `beckmann_joint_le_u3_and_quarter`). -/
structure RodPackingContractionHyp (K : Type) [F : LinOrderedField K] where
  maxDynNbrs : Nat
  h_nbrs_le : maxDynNbrs ≤ 12
  D_W1 : K → K
  h_D_W1_le : ∀ κ : K, F.le F.zero κ → F.le κ (ofRat 23 10) →
    F.le (D_W1 κ) (u3 κ)

theorem kappa_bound_from_beta (β : K) (hβ0 : F.zero ≤f β) (hβ13 : β ≤f ofRat 1 3) :
    F.zero ≤f (ofInt 6 *f β) ∧ (ofInt 6 *f β) ≤f ofInt 2 ∧
    (ofInt 6 *f β) ≤f ofRat 23 10 := by
  have hle2 : ofInt (K := K) 6 *f β ≤f ofInt 2 := by
    have hm := mul_le_mul_of_nonneg_left_f (ofInt_nonneg (by omega : (0 : Int) ≤ 6)) hβ13
    have h63 := ofInt_mul_ofRat_exact (K := K) (c := 6) (n := 1) (d := 3) (by omega) 2 (by omega)
    rwa [h63] at hm
  have h2_23 : ofInt (K := K) 2 ≤f ofRat 23 10 := by
    have h10pos : F.zero <f ofInt (K := K) 10 := ofInt_pos (by omega)
    apply le_of_mul_le_mul_left_pos_f h10pos
    rw [ofInt_mul_exact 10 2 20 (by omega),
        ofInt_mul_ofRat_exact (c := 10) (n := 23) (d := 10) (by omega) 23 (by omega)]
    exact ofInt_le (by omega)
  exact ⟨F.mul_nonneg (ofInt 6) β (ofInt_nonneg (by omega)) hβ0, hle2, F.le_trans _ _ _ hle2 h2_23⟩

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
    and `D_{W1}^{chord} <= u_3(kappa) <= 1/4` on `[0, 2.3]`:
    for all `0 <= beta < 1/3` and `0 <= kappa <= 23/10`,
      `maxDynNbrs * (beta * D_W1 kappa) <= maxDynNbrs * (beta * u_3(kappa)) <= 12 * (beta / 4) = 3 * beta < 1`. -/
theorem rod_packing_strict_contraction (H : RodPackingContractionHyp K) (β κ : K)
    (hβ0 : F.zero ≤f β) (hβ13 : β <f ofRat 1 3)
    (hκ0 : F.zero ≤f κ) (hκ23 : κ ≤f ofRat 23 10) :
    (ofNat H.maxDynNbrs *f (β *f H.D_W1 κ)) ≤f (ofNat H.maxDynNbrs *f (β *f u3 κ)) ∧
    (ofNat H.maxDynNbrs *f (β *f u3 κ)) ≤f (ofInt 3 *f β) ∧
    (ofNat H.maxDynNbrs *f (β *f H.D_W1 κ)) ≤f (ofInt 3 *f β) ∧
    (ofInt 3 *f β) <f F.one := by
  have hD_u3 := H.h_D_W1_le κ hκ0 hκ23
  have hu3_q : u3 κ ≤f ofRat 1 4 := u3_le_quarter κ
  have h_le12 : ofNat (K := K) H.maxDynNbrs ≤f ofInt 12 := by
    change ofInt (H.maxDynNbrs : Int) ≤f ofInt 12
    exact ofInt_le (Int.ofNat_le.mpr H.h_nbrs_le)
  have h1 : (ofNat H.maxDynNbrs *f (β *f H.D_W1 κ)) ≤f (ofNat H.maxDynNbrs *f (β *f u3 κ)) :=
    mul_le_mul_of_nonneg_left_f (ofNat_nonneg H.maxDynNbrs) (mul_le_mul_of_nonneg_left_f hβ0 hD_u3)
  have h2a : (ofNat H.maxDynNbrs *f (β *f u3 κ)) ≤f (ofNat H.maxDynNbrs *f (β *f ofRat 1 4)) :=
    mul_le_mul_of_nonneg_left_f (ofNat_nonneg H.maxDynNbrs) (mul_le_mul_of_nonneg_left_f hβ0 hu3_q)
  have h_b4 : β *f ofRat 1 4 = β /f ofInt 4 := by
    unfold ofRat; rw [F.div_eq_mul_inv, F.div_eq_mul_inv, ofInt_one, F.one_mul]
  have h_b4_nn : F.zero ≤f (β /f ofInt 4) := div_nonneg_f hβ0 (ofInt_pos (by omega))
  have h2b : (ofNat H.maxDynNbrs *f (β /f ofInt 4)) ≤f (ofInt 12 *f (β /f ofInt 4)) :=
    mul_le_mul_of_nonneg_right_f h_b4_nn h_le12
  rw [h_b4] at h2a
  have h12_eq := (dobrushin_rod_12_threshold β).1
  have h_lt := (dobrushin_rod_12_threshold β).2.mpr hβ13
  rw [h12_eq] at h2b h_lt
  have h2 := F.le_trans _ _ _ h2a h2b
  exact ⟨h1, h2, F.le_trans _ _ _ h1 h2, h_lt⟩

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
      rw [← h12.1] at h1; exact h12.2.mp h1
    exact ⟨hb0, hb13⟩

theorem mass_gap_linear_lb_pos (β : K) :
    F.zero <f (F.one -f ofInt 3 *f β) ↔ β <f ofRat 1 3 := by
  have h12 := dobrushin_rod_12_threshold β
  constructor
  · intro hpos
    have hlt : (ofInt 3 *f β) <f F.one := lt_of_sub_pos_f hpos
    rw [← h12.1] at hlt; exact h12.2.mp hlt
  · intro h13
    have hlt : (ofInt 3 *f β) <f F.one := by rw [← h12.1]; exact h12.2.mpr h13
    exact sub_pos_of_lt_f hlt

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
    apply lt_of_sub_pos_f; rw [hdiff_eq]; exact div_pos_f (mul_pos_f hm_lin hm_lin) hden_pos
  exact ⟨hm_lin, hlt, hm_pade⟩

def artanhSum (N : Nat) (r : K) : K :=
  match N with
  | 0 => r
  | k + 1 =>
    let p := Nat.rec r (fun _ acc => acc *f (r *f r)) (k + 1)
    artanhSum k r +f p /f ofNat (2 * (k + 1) + 1)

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

theorem mass_gap_neg_ln_pos (E : ExpLogHyp K) (β : K) (hβ0 : F.zero <f β) (hβ13 : β <f ofRat 1 3) :
    F.zero <f (F.one -f ofInt 3 *f β) ∧ (F.one -f ofInt 3 *f β) ≤f (-f E.ln (ofInt 3 *f β)) ∧
    F.zero <f (-f E.ln (ofInt 3 *f β)) := by
  have hrho := (rho_in_unit_interval β).mp ⟨hβ0, hβ13⟩
  have hres := neg_ln_ge_one_sub E (ofInt 3 *f β) hrho.1 hrho.2
  exact ⟨hres.1, hres.2, lt_of_lt_of_le_f hres.1 hres.2⟩

/-- Concrete integer-cleared rational certificate checks via kernel `decide` (on `[0, 2.3]`):
    - `[0, 2.3]` Bernstein minimum coefficients (`11117/250 > 0`, `37041541119/1000000 > 0`)
    - `[0, 2.3]` concavity check (`3 * 23^2 < 16 * 100`, i.e., `1587 < 1600`)
    - Sharp endpoint `321333512029187/1543998830240000 < 5329/25548 < 1/4`
    - Dobrushin thresholds (`18 * (2/9) = 4`, `14 * (2/7) = 4`, `12 * (1/3) = 4`). -/
theorem rational_contraction_certificates :
    (11117 * (1 : Int) > 0) ∧
    (37041541119 * (1 : Int) > 0) ∧
    (3 * (23 : Int) * 23 < 16 * 100) ∧
    (321333512029187 * (25548 : Int) < 5329 * 1543998830240000) ∧
    (5329 * (4 : Int) < 25548 * 1) ∧
    (18 * (2 : Int) = 4 * 9) ∧
    (14 * (2 : Int) = 4 * 7) ∧
    (12 * (1 : Int) = 4 * 3) := by
  decide

-- ---- SU(2) COUPLING ALIGNMENT, CLUSTER OBLIGATION, PHASE COLLAPSE, & WIGHTMAN MASS GAP ----

theorem su2_oai_to_ours_action (β tr : K) :
    (-f β) *f (F.one -f (tr /f (F.one +f F.one))) =
      (β /f (F.one +f F.one)) *f tr -f β := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.left_distrib, neg_mul_f, mul_one_f,
      mul_neg_f, neg_mul_f, neg_neg_f, F.div_eq_mul_inv, F.div_eq_mul_inv,
      F.mul_comm tr ((F.one +f F.one)⁻¹ᶠ),
      ← F.mul_assoc β ((F.one +f F.one)⁻¹ᶠ) tr, F.add_comm]

theorem su2_lgt_to_oai_action (β_lgt tr : K) :
    β_lgt *f ((F.one +f F.one) -f tr) =
      ((F.one +f F.one) *f β_lgt) *f (F.one -f (tr /f (F.one +f F.one))) := by
  let two := F.one +f F.one
  have h2ne : two ≠ F.zero := two_ne_zero_f
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.left_distrib β_lgt two (-f tr), mul_neg_f,
      F.left_distrib (two *f β_lgt) F.one (-f (tr /f two)), mul_one_f, mul_neg_f]
  have hid : (two *f β_lgt) *f (tr /f two) = β_lgt *f tr := by
    rw [F.div_eq_mul_inv, F.mul_comm tr (two⁻¹ᶠ), ← F.mul_assoc (two *f β_lgt) (two⁻¹ᶠ) tr,
        F.mul_assoc two β_lgt (two⁻¹ᶠ), F.mul_comm β_lgt (two⁻¹ᶠ),
        ← F.mul_assoc two (two⁻¹ᶠ) β_lgt, F.mul_inv_cancel two h2ne, F.one_mul]
  rw [hid, F.mul_comm β_lgt two]

theorem su2_lgt_to_ours_action (β_oai tr : K) :
    let two := F.one +f F.one
    let β_lgt := β_oai /f two
    (-f β_lgt) *f (two -f tr) = (β_oai /f two) *f tr -f β_oai := by
  intro two β_lgt
  have h2ne : two ≠ F.zero := two_ne_zero_f
  have htwo_beta : two *f β_lgt = β_oai := by
    dsimp only [β_lgt]
    rw [F.div_eq_mul_inv, F.mul_comm β_oai (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) β_oai,
        F.mul_inv_cancel two h2ne, F.one_mul]
  rw [neg_mul_f β_lgt (two -f tr), su2_lgt_to_oai_action β_lgt tr, htwo_beta,
      ← neg_mul_f β_oai (F.one -f (tr /f two)), su2_oai_to_ours_action β_oai tr]

def spatialNormSq (a : Fin 4 → K) : K :=
  (a 1 *f a 1) +f (a 2 *f a 2) +f (a 3 *f a 3)

def ClusterObligationSpec
    (Test : Nat → Type)
    (schwinger : (n : Nat) → Test n → K)
    (isTrans : {m : Nat} → (Fin 4 → K) → Test m → Test m → Prop)
    (isProd : {n m : Nat} → Test n → Test m → Test (n + m) → Prop)
    (absK : K → K) : Prop :=
  ∀ (n m : Nat) (f : Test n) (g : Test m) (ε : K), F.zero <f ε →
    ∃ R : K, F.zero <f R ∧
      ∀ a : Fin 4 → K, a 0 = F.zero → (R *f R) <f spatialNormSq a →
        ∀ g_a : Test m, isTrans a g g_a →
          ∀ fg_a : Test (n + m), isProd f g_a fg_a →
            absK (schwinger (n + m) fg_a -f (schwinger n f *f schwinger m g)) <f ε

structure ExpClusteringHypothesis
    (Test : Nat → Type)
    (schwinger : (n : Nat) → Test n → K)
    (isTrans : {m : Nat} → (Fin 4 → K) → Test m → Test m → Prop)
    (isProd : {n m : Nat} → Test n → Test m → Test (n + m) → Prop)
    (absK : K → K)
    (Δ : K)
    (decay : K → K) : Prop where
  rate_pos : F.zero <f Δ
  decay_nonneg : ∀ u, F.zero ≤f decay u
  decay_vanishes : ∀ η, F.zero <f η → ∃ U : K, F.zero <f U ∧
    ∀ u, U ≤f u → decay u <f η
  bound : ∀ (n m : Nat) (f : Test n) (g : Test m),
    ∃ (C R0 : K), F.zero ≤f C ∧ F.zero ≤f R0 ∧
      ∀ (R : K), R0 ≤f R →
        ∀ a : Fin 4 → K, a 0 = F.zero → (R *f R) <f spatialNormSq a →
          ∀ g_a : Test m, isTrans a g g_a →
            ∀ fg_a : Test (n + m), isProd f g_a fg_a →
              absK (schwinger (n + m) fg_a -f (schwinger n f *f schwinger m g)) ≤f
                C *f decay (Δ *f R)

theorem exp_clustering_discharges_cluster_obligation
    (Test : Nat → Type)
    (schwinger : (n : Nat) → Test n → K)
    (isTrans : {m : Nat} → (Fin 4 → K) → Test m → Test m → Prop)
    (isProd : {n m : Nat} → Test n → Test m → Test (n + m) → Prop)
    (absK : K → K)
    (Δ : K) (decay : K → K)
    (hexp : ExpClusteringHypothesis Test schwinger isTrans isProd absK Δ decay) :
    ClusterObligationSpec Test schwinger isTrans isProd absK := by
  intro n m f g ε hε
  obtain ⟨C, R0, hC, hR0, hbd⟩ := hexp.bound n m f g
  let C1 := C +f F.one
  have hC1_pos : F.zero <f C1 := by
    have h1 := F.add_le_add_left F.zero C F.one hC
    rw [add_zero_f, F.add_comm] at h1
    exact lt_of_lt_of_le_f F.zero_lt_one h1
  let η := ε /f C1
  have hη : F.zero <f η := div_pos_f hε hC1_pos
  obtain ⟨U, hU, hdec⟩ := hexp.decay_vanishes η hη
  let R1 := U /f Δ
  have hR1 : F.zero <f R1 := div_pos_f hU hexp.rate_pos
  let R := R0 +f R1
  have hR_pos : F.zero <f R := by
    have h1 := F.add_le_add_left F.zero R0 R1 hR0
    rw [add_zero_f, F.add_comm R1 R0] at h1
    exact lt_of_lt_of_le_f hR1 h1
  have hR_ge_R0 : R0 ≤f R := by
    have h1 := F.add_le_add_left F.zero R1 R0 (le_of_lt_f hR1)
    rwa [add_zero_f] at h1
  have hR_ge_R1 : R1 ≤f R := by
    have h1 := F.add_le_add_left F.zero R0 R1 hR0
    rwa [add_zero_f, F.add_comm R1 R0] at h1
  refine ⟨R, hR_pos, ?_⟩
  intro a ha0 hnorm g_a hga fg_a hfga
  have hdiff_le := hbd R hR_ge_R0 a ha0 hnorm g_a hga fg_a hfga
  have hΔR_ge_U : U ≤f (Δ *f R) := by
    have hm := mul_le_mul_of_nonneg_left_f (le_of_lt_f hexp.rate_pos) hR_ge_R1
    have hΔ0 := ne_zero_of_lt hexp.rate_pos
    have hid : Δ *f R1 = U := by
      dsimp only [R1]
      rw [F.div_eq_mul_inv, F.mul_comm U (Δ⁻¹ᶠ), ← F.mul_assoc Δ (Δ⁻¹ᶠ) U,
          F.mul_inv_cancel Δ hΔ0, F.one_mul]
    rwa [hid] at hm
  have hdec_lt : decay (Δ *f R) <f η := hdec (Δ *f R) hΔR_ge_U
  have hmul_le : C *f decay (Δ *f R) ≤f C1 *f decay (Δ *f R) := by
    rw [F.mul_comm C _, F.mul_comm C1 _]
    apply mul_le_mul_of_nonneg_left_f (hexp.decay_nonneg (Δ *f R))
    have h1 := F.add_le_add_left F.zero F.one C (le_of_lt_f F.zero_lt_one)
    rwa [add_zero_f] at h1
  have hC1_lt : C1 *f decay (Δ *f R) <f ε := by
    have hm := mul_lt_mul_of_pos_left_f hC1_pos hdec_lt
    have hC1_0 := ne_zero_of_lt hC1_pos
    have hid : C1 *f η = ε := by
      dsimp only [η]
      rw [F.div_eq_mul_inv, F.mul_comm ε (C1⁻¹ᶠ), ← F.mul_assoc C1 (C1⁻¹ᶠ) ε,
          F.mul_inv_cancel C1 hC1_0, F.one_mul]
    rwa [hid] at hm
  exact lt_of_le_of_lt_f hdiff_le (lt_of_le_of_lt_f hmul_le hC1_lt)

theorem phase_variance_collapse_of_factorization
    {X : Type} (E : (X → K) → K)
    (hE_const : ∀ c : K, E (fun _ => c) = c)
    (hE_add : ∀ u v, E (fun x => u x +f v x) = E u +f E v)
    (hE_smul : ∀ c u, E (fun x => c *f u x) = c *f E u)
    (hE_faithful_sq : ∀ u : X → K, E (fun x => u x *f u x) = F.zero → ∀ x, u x = F.zero)
    (f : X → K)
    (hfactor : E (fun x => f x *f f x) = E f *f E f) :
    ∀ x : X, f x = E f := by
  let μ := E f
  let d : X → K := fun x => f x -f μ
  have hd_sq : ∀ x, d x *f d x =
      (f x *f f x) +f ((-f ((F.one +f F.one) *f μ)) *f f x) +f (μ *f μ) := by
    intro x; dsimp only [d]
    rw [F.sub_eq_add_neg, F.left_distrib, right_distrib_f, right_distrib_f,
        mul_neg_f (f x) μ, neg_mul_f μ (f x), neg_mul_f μ (-f μ),
        mul_neg_f μ μ, neg_neg_f,
        right_distrib_f F.one F.one μ, F.one_mul, neg_add_f, right_distrib_f (-f μ) (-f μ) (f x),
        neg_mul_f μ (f x), F.mul_comm (f x) μ,
        ← F.add_assoc (f x *f f x) (-f (μ *f f x)) (-f (μ *f f x)), ← F.add_assoc]
  have hE_d_sq : E (fun x => d x *f d x) = F.zero := by
    have hfun : (fun x => d x *f d x) =
        (fun x => (f x *f f x) +f (((-f ((F.one +f F.one) *f μ)) *f f x) +f (μ *f μ))) := by
      funext x; rw [hd_sq x, F.add_assoc]
    rw [hfun, hE_add, hE_add, hE_smul, hE_const, hfactor]
    rw [right_distrib_f F.one F.one μ, F.one_mul, neg_add_f, right_distrib_f (-f μ) (-f μ) (E f),
        neg_mul_f μ (E f), show E f = μ from rfl,
        F.add_assoc (-f (μ *f μ)) (-f (μ *f μ)) (μ *f μ),
        F.add_comm (-f (μ *f μ)) (μ *f μ),
        ← F.add_assoc (μ *f μ) (-f (μ *f μ)) ((μ *f μ) +f (-f (μ *f μ))),
        add_right_neg_f, F.zero_add]
  intro x
  have hdx : d x = F.zero := hE_faithful_sq d hE_d_sq x
  dsimp only [d] at hdx
  rw [F.sub_eq_add_neg] at hdx
  have h2 := congrArg (fun z => z +f μ) hdx
  rwa [F.add_assoc, F.add_left_neg, add_zero_f, F.zero_add] at h2

theorem os_gap_scale_rescaling (InSpecLat : K → Prop) (m_lat r_star : K)
    (hm : F.zero <f m_lat) (hr : F.zero <f r_star)
    (hgap : ∀ E_lat, InSpecLat E_lat → E_lat = F.zero ∨ m_lat ≤f E_lat) :
    F.zero <f (m_lat /f r_star) ∧
    (∀ E_phys, InSpecLat (r_star *f E_phys) → E_phys = F.zero ∨ (m_lat /f r_star) ≤f E_phys) := by
  refine ⟨div_pos_f hm hr, ?_⟩
  intro E_phys hspec
  have hr0 := ne_zero_of_lt hr
  rcases hgap (r_star *f E_phys) hspec with hzero | hge
  · left
    have hmul := congrArg (fun x => r_star⁻¹ᶠ *f x) hzero
    rw [← F.mul_assoc, inv_mul_cancel_f r_star hr0, F.one_mul, mul_zero_f] at hmul
    exact hmul
  · right
    have hmul := mul_le_mul_of_nonneg_left_f (le_of_lt_f (inv_pos_f hr)) hge
    rw [← F.mul_assoc, inv_mul_cancel_f r_star hr0, F.one_mul, F.mul_comm (r_star⁻¹ᶠ) m_lat,
        ← F.div_eq_mul_inv] at hmul
    exact hmul

theorem clustering_rate_scaling (m_lat r_star n t : K)
    (hm : F.zero <f m_lat) (hr : F.zero <f r_star) (hle : (n *f r_star) ≤f t) :
    (m_lat *f n) ≤f ((m_lat /f r_star) *f t) := by
  have hr0 := ne_zero_of_lt hr
  have h1 := mul_le_mul_of_nonneg_left_f (le_of_lt_f (div_pos_f hm hr)) hle
  have hid : (m_lat /f r_star) *f (n *f r_star) = m_lat *f n := by
    rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (r_star⁻¹ᶠ) (n *f r_star),
        F.mul_assoc n r_star (r_star⁻¹ᶠ), F.mul_inv_cancel r_star hr0, mul_one_f]
  rwa [hid] at h1

theorem lorentz_boost_invariant (p0 pn c s : K) (hcs : c *f c -f s *f s = F.one) :
    let p0' := c *f p0 -f s *f pn
    let pn' := (-f s) *f p0 +f c *f pn
    p0' *f p0' -f pn' *f pn' = p0 *f p0 -f pn *f pn := by
  dsimp only
  have hid := ringExpr_sound (env4 p0 pn c s)
    (rS (rM (rS (rM (rV 2) (rV 0)) (rM (rV 3) (rV 1))) (rS (rM (rV 2) (rV 0)) (rM (rV 3) (rV 1))))
        (rM (rA (rM (rN (rV 3)) (rV 0)) (rM (rV 2) (rV 1))) (rA (rM (rN (rV 3)) (rV 0)) (rM (rV 2) (rV 1)))))
    (rM (rS (rM (rV 2) (rV 2)) (rM (rV 3) (rV 3))) (rS (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1))))
    (by decide)
  simp only [rS, rM, rA, rN, rV, evalExpr, env4] at hid
  rw [hid, hcs, F.one_mul]

private theorem neg_le_of_add_nonneg_f {x y : K} (h : F.zero ≤f (x +f y)) : (-f x) ≤f y := by
  have h2 := F.add_le_add_left F.zero (x +f y) (-f x) h
  rwa [add_zero_f, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2

private theorem diff_sq_factor_f (p0 pn : K) :
    (p0 -f pn) *f (p0 +f pn) = p0 *f p0 -f pn *f pn :=
  ringExpr_sound (env2 p0 pn)
    (rM (rS (rV 0) (rV 1)) (rA (rV 0) (rV 1)))
    (rS (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1))) (by decide)

private theorem hyperbolic_boost_identities (p0 pn a : K) (ha : F.zero <f a) :
    let two := F.one +f F.one
    let c := (a +f a⁻¹ᶠ) /f two
    let s := (a -f a⁻¹ᶠ) /f two
    (c *f c -f s *f s = F.one) ∧
    (F.zero <f c) ∧
    (c *f p0 -f s *f pn = (a *f (p0 -f pn) +f (p0 +f pn) *f a⁻¹ᶠ) /f two) ∧
    ((-f s) *f p0 +f c *f pn = ((p0 +f pn) *f a⁻¹ᶠ -f a *f (p0 -f pn)) /f two) := by
  intro two c s
  have h2pos : F.zero <f two := two_pos_f
  have h2ne : two ≠ F.zero := ne_zero_of_lt h2pos
  have ha0 : a ≠ F.zero := ne_zero_of_lt ha
  have hcs : c *f c -f s *f s = F.one := by
    have hsum : c +f s = a := by
      dsimp only [c, s]
      rw [F.div_eq_mul_inv, F.div_eq_mul_inv, ← right_distrib_f]
      have hnum : (a +f a⁻¹ᶠ) +f (a -f a⁻¹ᶠ) = two *f a := by
        dsimp only [two]
        exact ringExpr_sound (env2 a (a⁻¹ᶠ))
          (rA (rA (rV 0) (rV 1)) (rS (rV 0) (rV 1)))
          (rM (rA r1 r1) (rV 0)) (by decide)
      rw [hnum, F.mul_assoc, F.mul_comm a (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) a,
          F.mul_inv_cancel two h2ne, F.one_mul]
    have hdiff : c -f s = a⁻¹ᶠ := by
      dsimp only [c, s]
      rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.sub_eq_add_neg, ← neg_mul_f, ← right_distrib_f]
      have hnum : (a +f a⁻¹ᶠ) +f (-f (a -f a⁻¹ᶠ)) = two *f (a⁻¹ᶠ) := by
        dsimp only [two]
        exact ringExpr_sound (env2 a (a⁻¹ᶠ))
          (rA (rA (rV 0) (rV 1)) (rN (rS (rV 0) (rV 1))))
          (rM (rA r1 r1) (rV 1)) (by decide)
      rw [hnum, F.mul_assoc, F.mul_comm (a⁻¹ᶠ) (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) (a⁻¹ᶠ),
          F.mul_inv_cancel two h2ne, F.one_mul]
    rw [← diff_sq_factor_f c s, hdiff, hsum, inv_mul_cancel_f a ha0]
  have hcpos : F.zero <f c := div_pos_f (add_pos_f ha (inv_pos_f ha)) h2pos
  have hp0' : c *f p0 -f s *f pn = (a *f (p0 -f pn) +f (p0 +f pn) *f a⁻¹ᶠ) /f two := by
    dsimp only [c, s]
    rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.div_eq_mul_inv]
    exact ringExpr_sound (env4 p0 pn a (a⁻¹ᶠ))
      (rS (rM (rM (rA (rV 2) (rV 3)) (rV 4)) (rV 0)) (rM (rM (rS (rV 2) (rV 3)) (rV 4)) (rV 1)))
      (rM (rA (rM (rV 2) (rS (rV 0) (rV 1))) (rM (rA (rV 0) (rV 1)) (rV 3))) (rV 4)) (by decide) |> fun _ =>
    ringExpr_sound
      (fun idx => match idx with
        | 0 => p0 | 1 => pn | 2 => a | 3 => a⁻¹ᶠ | _ => two⁻¹ᶠ)
      (rS (rM (rM (rA (rV 2) (rV 3)) (rV 4)) (rV 0)) (rM (rM (rS (rV 2) (rV 3)) (rV 4)) (rV 1)))
      (rM (rA (rM (rV 2) (rS (rV 0) (rV 1))) (rM (rA (rV 0) (rV 1)) (rV 3))) (rV 4)) (by decide)
  have hpn' : (-f s) *f p0 +f c *f pn = ((p0 +f pn) *f a⁻¹ᶠ -f a *f (p0 -f pn)) /f two := by
    dsimp only [c, s]
    rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.div_eq_mul_inv]
    exact ringExpr_sound
      (fun idx => match idx with
        | 0 => p0 | 1 => pn | 2 => a | 3 => a⁻¹ᶠ | _ => two⁻¹ᶠ)
      (rA (rM (rN (rM (rS (rV 2) (rV 3)) (rV 4))) (rV 0)) (rM (rM (rA (rV 2) (rV 3)) (rV 4)) (rV 1)))
      (rM (rS (rM (rA (rV 0) (rV 1)) (rV 3)) (rM (rV 2) (rS (rV 0) (rV 1)))) (rV 4)) (by decide)
  exact ⟨hcs, hcpos, hp0', hpn'⟩

theorem wightman_mass_gap_from_os_gap (InJointSpec : K → K → Prop) (Δ : K)
    (hΔ : F.zero <f Δ)
    (h_os : ∀ q0 qn, F.zero ≤f q0 → qn ≤f q0 → (-f q0) ≤f qn → InJointSpec q0 qn →
      q0 = F.zero ∨ Δ ≤f q0)
    (h_lor : ∀ p0 pn c s, c *f c -f s *f s = F.one → F.zero <f c →
      InJointSpec p0 pn → InJointSpec (c *f p0 -f s *f pn) ((-f s) *f p0 +f c *f pn)) :
    ∀ p0 pn : K, InJointSpec p0 pn → F.zero ≤f pn → pn ≤f p0 →
      (p0 = F.zero ∧ pn = F.zero) ∨ (Δ *f Δ) ≤f (p0 *f p0 -f pn *f pn) := by
  intro p0 pn hspec hpn0 hpn_le
  by_cases hp0z : p0 = F.zero
  · left; refine ⟨hp0z, ?_⟩; rw [hp0z] at hpn_le; exact F.le_antisymm pn F.zero hpn_le hpn0
  · right
    by_cases hge : (Δ *f Δ) ≤f (p0 *f p0 -f pn *f pn)
    · exact hge
    · exfalso
      have hlt_le : (p0 *f p0 -f pn *f pn) ≤f (Δ *f Δ) := by
        rcases F.le_total (p0 *f p0 -f pn *f pn) (Δ *f Δ) with h | h
        · exact h
        · exact absurd h hge
      have hlt : (p0 *f p0 -f pn *f pn) <f (Δ *f Δ) :=
        (F.lt_iff_le_not_le _ _).mpr ⟨hlt_le, hge⟩
      have hp0_nonneg : F.zero ≤f p0 := F.le_trans F.zero pn p0 hpn0 hpn_le
      have hp0_pos : F.zero <f p0 :=
        (F.lt_iff_le_not_le _ _).mpr ⟨hp0_nonneg, fun h => hp0z (F.le_antisymm p0 F.zero h hp0_nonneg)⟩
      let two := F.one +f F.one
      have h2pos : F.zero <f two := two_pos_f
      have h2ne : two ≠ F.zero := ne_zero_of_lt h2pos
      let u := p0 -f pn
      let w := p0 +f pn
      have hu_nonneg : F.zero ≤f u := sub_nonneg_of_le_f hpn_le
      have hw_pos : F.zero <f w := by
        have h1 : (p0 +f F.zero) ≤f (p0 +f pn) := F.add_le_add_left F.zero pn p0 hpn0
        rw [add_zero_f] at h1
        exact (F.lt_iff_le_not_le _ _).mpr ⟨F.le_trans F.zero p0 w hp0_nonneg h1,
          fun h => (F.lt_iff_le_not_le _ _).mp hp0_pos |>.2 (F.le_trans p0 w F.zero h1 h)⟩
      by_cases huz : u = F.zero
      · let a := w /f Δ
        have ha : F.zero <f a := div_pos_f hw_pos hΔ
        have ha0 : a ≠ F.zero := ne_zero_of_lt ha
        rcases hyperbolic_boost_identities p0 pn a ha with ⟨hcs, hcpos, hp0', hpn'⟩
        let p0' := ((a +f a⁻¹ᶠ) /f two) *f p0 -f ((a -f a⁻¹ᶠ) /f two) *f pn
        let pn' := (-f ((a -f a⁻¹ᶠ) /f two)) *f p0 +f ((a +f a⁻¹ᶠ) /f two) *f pn
        have hwa : w *f a⁻¹ᶠ = Δ := by
          have hΔ0 := ne_zero_of_lt hΔ; have hw0 := ne_zero_of_lt hw_pos
          have ha_inv : a⁻¹ᶠ = Δ *f w⁻¹ᶠ := by
            have hid : (w /f Δ) *f (Δ *f w⁻¹ᶠ) = F.one := by
              rw [F.div_eq_mul_inv, F.mul_assoc w (Δ⁻¹ᶠ) (Δ *f w⁻¹ᶠ),
                  ← F.mul_assoc (Δ⁻¹ᶠ) Δ (w⁻¹ᶠ), inv_mul_cancel_f Δ hΔ0, F.one_mul,
                  F.mul_inv_cancel w hw0]
            have hmul := congrArg (fun x => a⁻¹ᶠ *f x) hid
            rw [← F.mul_assoc, inv_mul_cancel_f a ha0, F.one_mul, mul_one_f] at hmul
            exact hmul.symm
          rw [ha_inv, F.mul_comm Δ (w⁻¹ᶠ), ← F.mul_assoc, F.mul_inv_cancel w hw0, F.one_mul]
        have hp0'_eq : p0' = Δ /f two := by
          change ((a +f a⁻¹ᶠ) /f two) *f p0 -f ((a -f a⁻¹ᶠ) /f two) *f pn = Δ /f two
          rw [hp0', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, huz, mul_zero_f, F.zero_add, hwa]
        have hpn'_eq : pn' = Δ /f two := by
          change (-f ((a -f a⁻¹ᶠ) /f two)) *f p0 +f ((a +f a⁻¹ᶠ) /f two) *f pn = Δ /f two
          rw [hpn', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, huz, mul_zero_f, hwa,
              F.sub_eq_add_neg, neg_zero_f, add_zero_f]
        have hspec' := h_lor p0 pn _ _ hcs hcpos hspec
        have hp0'_pos : F.zero <f p0' := by rw [hp0'_eq]; exact div_pos_f hΔ h2pos
        have hflc1 : pn' ≤f p0' := by rw [hp0'_eq, hpn'_eq]; exact F.le_refl _
        have hflc2 : (-f p0') ≤f pn' := by
          apply neg_le_of_add_nonneg_f; rw [hp0'_eq, hpn'_eq]
          exact le_of_lt_f (add_pos_f (div_pos_f hΔ h2pos) (div_pos_f hΔ h2pos))
        rcases h_os p0' pn' (le_of_lt_f hp0'_pos) hflc1 hflc2 hspec' with hz | hge_Δ
        · exact ne_zero_of_lt hp0'_pos hz
        · have hΔ_le_half : Δ ≤f (Δ /f two) := by rwa [← hp0'_eq]
          have hmul := mul_le_mul_of_nonneg_left_f (le_of_lt_f h2pos) hΔ_le_half
          have htwo_div : two *f (Δ /f two) = Δ := mul_div_self_pos h2pos
          rw [htwo_div, right_distrib_f, F.one_mul] at hmul
          have hΔ_le_0 : Δ ≤f F.zero := by
            have hs := F.add_le_add_left (Δ +f Δ) Δ (-f Δ) hmul
            rwa [← F.add_assoc (-f Δ) Δ Δ, F.add_left_neg, F.zero_add] at hs
          exact (F.lt_iff_le_not_le _ _).mp hΔ |>.2 hΔ_le_0
      · have hu_pos : F.zero <f u :=
          (F.lt_iff_le_not_le _ _).mpr ⟨hu_nonneg, fun h => huz (F.le_antisymm u F.zero h hu_nonneg)⟩
        have hu0 : u ≠ F.zero := ne_zero_of_lt hu_pos
        let a := Δ /f u
        have ha : F.zero <f a := div_pos_f hΔ hu_pos
        have ha0 : a ≠ F.zero := ne_zero_of_lt ha
        rcases hyperbolic_boost_identities p0 pn a ha with ⟨hcs, hcpos, hp0', hpn'⟩
        let p0' := ((a +f a⁻¹ᶠ) /f two) *f p0 -f ((a -f a⁻¹ᶠ) /f two) *f pn
        let pn' := (-f ((a -f a⁻¹ᶠ) /f two)) *f p0 +f ((a +f a⁻¹ᶠ) /f two) *f pn
        have hau : a *f u = Δ := by
          dsimp only [a]; rw [F.div_eq_mul_inv, F.mul_assoc Δ (u⁻¹ᶠ) u, inv_mul_cancel_f u hu0, mul_one_f]
        have ha_inv : a⁻¹ᶠ = u /f Δ := by
          have hΔ0 := ne_zero_of_lt hΔ
          have hid : (Δ /f u) *f (u /f Δ) = F.one := by
            rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.mul_assoc Δ (u⁻¹ᶠ) (u *f Δ⁻¹ᶠ),
                ← F.mul_assoc (u⁻¹ᶠ) u (Δ⁻¹ᶠ), inv_mul_cancel_f u hu0, F.one_mul,
                F.mul_inv_cancel Δ hΔ0]
          have hmul := congrArg (fun x => a⁻¹ᶠ *f x) hid
          rw [← F.mul_assoc, inv_mul_cancel_f a ha0, F.one_mul, mul_one_f] at hmul
          exact hmul.symm
        have hwa_eq : w *f a⁻¹ᶠ = (u *f w) /f Δ := by
          rw [ha_inv, F.div_eq_mul_inv, F.div_eq_mul_inv, F.mul_comm w (u *f Δ⁻¹ᶠ),
              F.mul_assoc u (Δ⁻¹ᶠ) w, F.mul_comm (Δ⁻¹ᶠ) w, ← F.mul_assoc u w (Δ⁻¹ᶠ)]
        have hwa_lt : (w *f a⁻¹ᶠ) <f Δ := by
          rw [hwa_eq]
          have huw_lt : (u *f w) <f (Δ *f Δ) := by rw [diff_sq_factor_f p0 pn]; exact hlt
          have hm := mul_lt_mul_of_pos_left_f (inv_pos_f hΔ) huw_lt
          rw [F.mul_comm (Δ⁻¹ᶠ) (u *f w), ← F.div_eq_mul_inv,
              F.mul_comm (Δ⁻¹ᶠ) (Δ *f Δ), F.mul_assoc Δ Δ (Δ⁻¹ᶠ),
              F.mul_inv_cancel Δ (ne_zero_of_lt hΔ), mul_one_f] at hm
          exact hm
        have hwa_pos : F.zero <f (w *f a⁻¹ᶠ) := mul_pos_f hw_pos (inv_pos_f ha)
        have hp0'_eq : p0' = (Δ +f w *f a⁻¹ᶠ) /f two := by
          change ((a +f a⁻¹ᶠ) /f two) *f p0 -f ((a -f a⁻¹ᶠ) /f two) *f pn = (Δ +f w *f a⁻¹ᶠ) /f two
          rw [hp0', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, hau]
        have hpn'_eq : pn' = (w *f a⁻¹ᶠ -f Δ) /f two := by
          change (-f ((a -f a⁻¹ᶠ) /f two)) *f p0 +f ((a +f a⁻¹ᶠ) /f two) *f pn = (w *f a⁻¹ᶠ -f Δ) /f two
          rw [hpn', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, hau]
        have hp0'_pos : F.zero <f p0' := by rw [hp0'_eq]; exact div_pos_f (add_pos_f hΔ hwa_pos) h2pos
        have hflc1 : pn' ≤f p0' := by
          rw [hp0'_eq, hpn'_eq, F.div_eq_mul_inv, F.div_eq_mul_inv,
              F.mul_comm (w *f a⁻¹ᶠ -f Δ) (two⁻¹ᶠ), F.mul_comm (Δ +f w *f a⁻¹ᶠ) (two⁻¹ᶠ)]
          apply mul_le_mul_of_nonneg_left_f (le_of_lt_f (inv_pos_f h2pos))
          rw [F.sub_eq_add_neg, F.add_comm Δ (w *f a⁻¹ᶠ)]
          apply F.add_le_add_left
          exact neg_le_of_add_nonneg_f (le_of_lt_f (add_pos_f hΔ hΔ))
        have hflc2 : (-f p0') ≤f pn' := by
          apply neg_le_of_add_nonneg_f
          rw [hp0'_eq, hpn'_eq, F.div_eq_mul_inv, F.div_eq_mul_inv, ← right_distrib_f]
          have hsum_eq : (Δ +f w *f a⁻¹ᶠ) +f (w *f a⁻¹ᶠ -f Δ) = two *f (w *f a⁻¹ᶠ) := by
            rw [F.sub_eq_add_neg, F.add_assoc Δ (w *f a⁻¹ᶠ) (w *f a⁻¹ᶠ +f (-f Δ)),
                F.add_comm Δ ((w *f a⁻¹ᶠ) +f (w *f a⁻¹ᶠ +f (-f Δ))),
                F.add_assoc (w *f a⁻¹ᶠ) (w *f a⁻¹ᶠ +f (-f Δ)) Δ,
                F.add_assoc (w *f a⁻¹ᶠ) (-f Δ) Δ, F.add_left_neg, add_zero_f]
            dsimp only [two]; rw [right_distrib_f F.one F.one (w *f a⁻¹ᶠ), F.one_mul]
          rw [hsum_eq, F.mul_assoc two (w *f a⁻¹ᶠ) (two⁻¹ᶠ), F.mul_comm (w *f a⁻¹ᶠ) (two⁻¹ᶠ),
              ← F.mul_assoc two (two⁻¹ᶠ) (w *f a⁻¹ᶠ), F.mul_inv_cancel two h2ne, F.one_mul]
          exact le_of_lt_f hwa_pos
        have hspec' := h_lor p0 pn _ _ hcs hcpos hspec
        rcases h_os p0' pn' (le_of_lt_f hp0'_pos) hflc1 hflc2 hspec' with hz | hge_Δ
        · exact ne_zero_of_lt hp0'_pos hz
        · have hp0'_lt_Δ : p0' <f Δ := by
            rw [hp0'_eq, F.div_eq_mul_inv]
            have hadd_lt : (Δ +f w *f a⁻¹ᶠ) <f (two *f Δ) := by
              dsimp only [two]; rw [right_distrib_f F.one F.one Δ, F.one_mul]
              exact add_lt_add_left_f (w *f a⁻¹ᶠ) Δ Δ hwa_lt
            have hm := mul_lt_mul_of_pos_left_f (inv_pos_f h2pos) hadd_lt
            rw [F.mul_comm (two⁻¹ᶠ) (Δ +f w *f a⁻¹ᶠ), F.mul_comm (two⁻¹ᶠ) (two *f Δ),
                F.mul_assoc two Δ (two⁻¹ᶠ), F.mul_comm Δ (two⁻¹ᶠ),
                ← F.mul_assoc two (two⁻¹ᶠ) Δ, F.mul_inv_cancel two h2ne, F.one_mul] at hm
            exact hm
          exact (F.lt_iff_le_not_le _ _).mp hp0'_lt_Δ |>.2 hge_Δ

theorem ir_basin_upgrades_completeOS_to_gapped_wightman
    (Test : Nat → Type)
    (schwinger : (n : Nat) → Test n → K)
    (isTrans : {m : Nat} → (Fin 4 → K) → Test m → Test m → Prop)
    (isProd : {n m : Nat} → Test n → Test m → Test (n + m) → Prop)
    (absK : K → K)
    (decay : K → K)
    {X : Type} (E : (X → K) → K)
    (hE_const : ∀ c : K, E (fun _ => c) = c)
    (hE_add : ∀ u v, E (fun x => u x +f v x) = E u +f E v)
    (hE_smul : ∀ c u, E (fun x => c *f u x) = c *f E u)
    (hE_faithful_sq : ∀ u : X → K, E (fun x => u x *f u x) = F.zero → ∀ x, u x = F.zero)
    (InSpecLat : K → Prop) (InJointSpec : K → K → Prop)
    (m_lat r_star : K) (hm : F.zero <f m_lat) (hr : F.zero <f r_star)
    (hexp : ExpClusteringHypothesis Test schwinger isTrans isProd absK (m_lat /f r_star) decay)
    (hphase_factor : ∀ f : X → K, E (fun x => f x *f f x) = E f *f E f)
    (h_lat_gap : ∀ E_lat, InSpecLat E_lat → E_lat = F.zero ∨ m_lat ≤f E_lat)
    (h_flc_spec : ∀ q0 qn, F.zero ≤f q0 → qn ≤f q0 → (-f q0) ≤f qn →
      InJointSpec q0 qn → InSpecLat (r_star *f q0))
    (h_lor : ∀ p0 pn c s, c *f c -f s *f s = F.one → F.zero <f c →
      InJointSpec p0 pn → InJointSpec (c *f p0 -f s *f pn) ((-f s) *f p0 +f c *f pn)) :
    let Δ := m_lat /f r_star
    ClusterObligationSpec Test schwinger isTrans isProd absK ∧
    (∀ (f : X → K) (x : X), f x = E f) ∧
    (F.zero <f Δ) ∧
    (∀ E_phys, InSpecLat (r_star *f E_phys) → E_phys = F.zero ∨ Δ ≤f E_phys) ∧
    (∀ p0 pn, InJointSpec p0 pn → F.zero ≤f pn → pn ≤f p0 →
      (p0 = F.zero ∧ pn = F.zero) ∨ (Δ *f Δ) ≤f (p0 *f p0 -f pn *f pn)) := by
  intro Δ
  have hresc := os_gap_scale_rescaling InSpecLat m_lat r_star hm hr h_lat_gap
  refine ⟨exp_clustering_discharges_cluster_obligation Test schwinger isTrans isProd absK Δ decay hexp,
          fun f => phase_variance_collapse_of_factorization E hE_const hE_add hE_smul hE_faithful_sq f (hphase_factor f),
          hresc.1, hresc.2, ?_⟩
  refine wightman_mass_gap_from_os_gap InJointSpec Δ hresc.1 ?_ h_lor
  intro q0 qn hq0 hqn1 hqn2 hjs
  exact hresc.2 q0 (h_flc_spec q0 qn hq0 hqn1 hqn2 hjs)

/-- END-TO-END MASTER THEOREM:
    Unifies:
      1. Universal `Z^4` 12-dynamical-neighbor invariance (`z4DynNbrs_universal`) and
         all-`L >= 2` 2-periodic rod-packing spanning tree `T_Lambda` on `[0, L-1]^4`
         with `maxDynamicalNbrs L <= 12` (`rodTree_is_spanning_tree`, `maxDynamicalNbrs_universal`).
      2. Upgraded `[0, 2.3]` Beckmann + Bernstein positivity certificates
         (`25*dB/du >= 11117/250 > 0`, `Q_6(2.3*t) > 0`), proving
         `D_W1 <= u_3(kappa) <= 1/4` for all `kappa in [0, 2.3]`.
      3. Strict Dobrushin contraction `maxDynamicalNbrs L * (beta * D_W1) <= 3*beta < 1`
         and positive lattice mass gap `m_lat = -ln(3*beta) >= 1 - 3*beta > 0`.
      4. SU(2) LGT / OAI / strong-coupling action alignment.
      5. Quantitative `ClusterObligationSpec` discharge, phase-measure collapse,
         physical OS Hamiltonian spectral gap `Delta_phys = m_lat / r_* > 0`, and
         relativistic Poincaré-boosted Wightman mass gap `M^2 >= Delta_phys^2`. -/
theorem strong_coupling_conditional_wightman_mass_gap
    (E_log : ExpLogHyp K)
    (L : Nat) (hL : 2 ≤ L)
    (β κ IC T1_avg T2_avg : K)
    (hβ0 : F.zero <f β) (hβ13 : β <f ofRat 1 3)
    (hκ0 : F.zero ≤f κ) (hκ23 : κ ≤f ofRat 23 10)
    (hIC_lo : u2 κ ≤f IC) (hIC_hi : IC ≤f u3 κ)
    (hT1 : T1_avg ≤f t1_poly κ IC) (hT2 : T2_avg ≤f t2_poly κ IC)
    (Test : Nat → Type)
    (schwinger : (n : Nat) → Test n → K)
    (isTrans : {m : Nat} → (Fin 4 → K) → Test m → Test m → Prop)
    (isProd : {n m : Nat} → Test n → Test m → Test (n + m) → Prop)
    (absK : K → K)
    (decay : K → K)
    {X : Type} (E_ph : (X → K) → K)
    (hE_const : ∀ c : K, E_ph (fun _ => c) = c)
    (hE_add : ∀ u v, E_ph (fun x => u x +f v x) = E_ph u +f E_ph v)
    (hE_smul : ∀ c u, E_ph (fun x => c *f u x) = c *f E_ph u)
    (hE_faithful_sq : ∀ u : X → K, E_ph (fun x => u x *f u x) = F.zero → ∀ x, u x = F.zero)
    (InSpecLat : K → Prop) (InJointSpec : K → K → Prop)
    (r_star : K) (hr : F.zero <f r_star)
    (hexp : ExpClusteringHypothesis Test schwinger isTrans isProd absK
      ((-f E_log.ln (ofInt 3 *f β)) /f r_star) decay)
    (hphase_factor : ∀ f : X → K, E_ph (fun x => f x *f f x) = E_ph f *f E_ph f)
    (h_lat_gap : ∀ E_lat, InSpecLat E_lat →
      E_lat = F.zero ∨ (-f E_log.ln (ofInt 3 *f β)) ≤f E_lat)
    (h_flc_spec : ∀ q0 qn, F.zero ≤f q0 → qn ≤f q0 → (-f q0) ≤f qn →
      InJointSpec q0 qn → InSpecLat (r_star *f q0))
    (h_lor : ∀ p0 pn c s, c *f c -f s *f s = F.one → F.zero <f c →
      InJointSpec p0 pn → InJointSpec (c *f p0 -f s *f pn) ((-f s) *f p0 +f c *f pn)) :
    let D_W1 := T1_avg +f T2_avg
    let m_lat := -f E_log.ln (ofInt 3 *f β)
    let Δ_phys := m_lat /f r_star
    (∀ e : Link4, z4IsTreeEdge e = false → (z4DynNbrs e).length = 12 ∧ (z4DynNbrs e).Nodup) ∧
    ((rodTree L).Nodup ∧ (rodTree L).length = L ^ 4 - 1 ∧
      (∀ u w, inBox L u → inBox L w → ∃ es, TreeWalk L u w es) ∧
      (∀ v es, ¬ CyclicallyNonBacktrackingClosedWalk L v es)) ∧
    maxDynamicalNbrs L ≤ 12 ∧
    (D_W1 ≤f u3 κ ∧ u3 κ ≤f ofRat 1 4 ∧ D_W1 ≤f ofRat 1 4) ∧
    ((ofNat (maxDynamicalNbrs L) *f (β *f D_W1)) ≤f (ofInt 3 *f β) ∧
      (ofInt 3 *f β) <f F.one ∧
      F.zero <f (F.one -f ofInt 3 *f β) ∧
      (F.one -f ofInt 3 *f β) ≤f m_lat ∧
      F.zero <f m_lat) ∧
    (∀ tr : K, (-f (β /f (F.one +f F.one))) *f ((F.one +f F.one) -f tr) =
      (β /f (F.one +f F.one)) *f tr -f β) ∧
    ClusterObligationSpec Test schwinger isTrans isProd absK ∧
    (∀ (f : X → K) (x : X), f x = E_ph f) ∧
    F.zero <f Δ_phys ∧
    (∀ E_phys, InSpecLat (r_star *f E_phys) → E_phys = F.zero ∨ Δ_phys ≤f E_phys) ∧
    (∀ p0 pn, InJointSpec p0 pn → F.zero ≤f pn → pn ≤f p0 →
      (p0 = F.zero ∧ pn = F.zero) ∨ (Δ_phys *f Δ_phys) ≤f (p0 *f p0 -f pn *f pn)) := by
  intro D_W1 m_lat Δ_phys
  have htree := rodTree_is_spanning_tree L hL
  have hnbrs := maxDynamicalNbrs_universal L hL
  have hbeck := beckmann_joint_le_u3_and_quarter κ IC T1_avg T2_avg hκ0 hκ23 hIC_lo hIC_hi hT1 hT2
  have hcontr : (ofNat (maxDynamicalNbrs L) *f (β *f D_W1)) ≤f (ofInt 3 *f β) ∧ (ofInt 3 *f β) <f F.one := by
    have h_le12 : ofNat (K := K) (maxDynamicalNbrs L) ≤f ofInt 12 := by
      change ofInt ((maxDynamicalNbrs L : Nat) : Int) ≤f ofInt 12
      exact ofInt_le (Int.ofNat_le.mpr hnbrs)
    have h1 : (ofNat (maxDynamicalNbrs L) *f (β *f D_W1)) ≤f (ofNat (maxDynamicalNbrs L) *f (β *f u3 κ)) :=
      mul_le_mul_of_nonneg_left_f (ofNat_nonneg _) (mul_le_mul_of_nonneg_left_f (le_of_lt_f hβ0) hbeck.2.2.2.2.1)
    have h2 : (ofNat (maxDynamicalNbrs L) *f (β *f u3 κ)) ≤f (ofNat (maxDynamicalNbrs L) *f (β *f ofRat 1 4)) :=
      mul_le_mul_of_nonneg_left_f (ofNat_nonneg _) (mul_le_mul_of_nonneg_left_f (le_of_lt_f hβ0) hbeck.2.2.2.1)
    have h_b4 : β *f ofRat 1 4 = β /f ofInt 4 := by
      unfold ofRat; rw [F.div_eq_mul_inv, F.div_eq_mul_inv, ofInt_one, F.one_mul]
    have h_b4_nn : F.zero ≤f (β /f ofInt 4) := div_nonneg_f (le_of_lt_f hβ0) (ofInt_pos (by omega))
    have h3 : (ofNat (maxDynamicalNbrs L) *f (β /f ofInt 4)) ≤f (ofInt 12 *f (β /f ofInt 4)) :=
      mul_le_mul_of_nonneg_right_f h_b4_nn h_le12
    rw [h_b4] at h2
    have h12_eq := (dobrushin_rod_12_threshold β).1
    have h_lt := (dobrushin_rod_12_threshold β).2.mpr hβ13
    rw [h12_eq] at h3 h_lt
    exact ⟨F.le_trans _ _ _ h1 (F.le_trans _ _ _ h2 h3), h_lt⟩
  have hgap := mass_gap_neg_ln_pos E_log β hβ0 hβ13
  have hir := ir_basin_upgrades_completeOS_to_gapped_wightman
    Test schwinger isTrans isProd absK decay E_ph
    hE_const hE_add hE_smul hE_faithful_sq InSpecLat InJointSpec
    m_lat r_star hgap.2.2 hr hexp hphase_factor h_lat_gap h_flc_spec h_lor
  exact ⟨fun e hdyn => z4DynNbrs_universal e hdyn,
         ⟨htree.1, htree.2.1, htree.2.2.2.1, htree.2.2.2.2⟩,
         hnbrs,
         ⟨hbeck.2.2.2.2.1, hbeck.2.2.2.1, hbeck.2.2.2.2.2⟩,
         ⟨hcontr.1, hcontr.2, hgap.1, hgap.2.1, hgap.2.2⟩,
         fun tr => su2_lgt_to_ours_action β tr,
         hir.1, hir.2.1, hir.2.2.1, hir.2.2.2.1, hir.2.2.2.2⟩

end FieldTheory

end YangMillsComplete
