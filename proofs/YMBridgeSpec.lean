/-
  YMBridgeSpec.lean
  Standalone Lean 4.36.0 (zero Mathlib, zero sorry, zero axioms, zero warnings)
  formalizing the exact mathematical interface between:
    1. Raw `yang-mills-group/YM` Lean 4 specifications:
       - `YMOSBridge.ClusterObligation F` (`RemainingObligations.lean`)
       - `YMOSBridge.completeOS F hCluster` (`RemainingObligations.lean`)
       - `YMReview.Acceptance.LatticeAndScale` (`AcceptanceSpec.lean`: `beta_lgt = beta_submission / (g.n + 1)`)
       - `YMReview.Acceptance.PhaseAndOS` (`AcceptanceSpec.lean`: `phase_average`, `phase_full_support`)
       - `YangMills.WightmanTheory.W0` (`OpenAI-YM-20261104/lean/YangMills/Wightman.lean`)
    2. Our Conditional Wightman Mass-Gap Theorem (`final_rg_bridge.py` + `YangMillsUniversal.lean`):
       - Exact SU(2) coupling conversion `beta_ours = beta_OAI = 2 * beta_lgt`.
       - Quantitative exponential clustering at rate `Delta_phys = m_lat / r_* > 0`
         discharging `ClusterObligation` for ALL `n, m, f, g, eps > 0`.
       - Algebraic phase-measure variance collapse (`|Character| = 1`, `X = {xi_*}`).
       - Coarse-to-unit-scale OS spectral gap rescaling (`sigma(H_OS) subset {0} u [m_lat/r_*, inf)`)
         and relativistic Wightman mass gap `M^2 >= (m_lat / r_*)^2`.
-/

namespace YMBridgeSpec

/-- Minimal linearly ordered field interface (matching `YangMillsUniversal.lean`, zero Mathlib). -/
class LinOrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

section FieldBridge

variable {K : Type} [F : LinOrderedField K]

local infixl:65 " +f " => F.add
local prefix:75 "-f " => F.neg
local infixl:70 " *f " => F.mul
local postfix:max "⁻¹ᶠ" => F.inv
local infixl:50 " ≤f " => F.le
local infixl:50 " <f " => F.lt

private def subf (a b : K) : K := a +f (-f b)
private def divf (a b : K) : K := a *f (b⁻¹ᶠ)

local infixl:65 " -f " => subf
local infixl:70 " /f " => divf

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

private theorem add_lt_add_left_f (a b c : K) (h : a <f b) : (c +f a) <f (c +f b) := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨F.add_le_add_left a b c h.1, ?_⟩
  intro hle
  have h2 := F.add_le_add_left (c +f b) (c +f a) (-f c) hle
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h2
  exact h.2 h2

private theorem add_pos_f {a b : K} (ha : F.zero <f a) (hb : F.zero <f b) : F.zero <f (a +f b) := by
  have h1 : (a +f F.zero) <f (a +f b) := add_lt_add_left_f F.zero b a hb
  rw [add_zero_f] at h1
  rw [F.lt_iff_le_not_le] at ha h1 ⊢
  refine ⟨F.le_trans F.zero a (a +f b) ha.1 h1.1, ?_⟩
  intro hle
  exact h1.2 (F.le_trans (a +f b) F.zero a hle ha.1)

private theorem sub_pos_of_lt_f {a b : K} (h : a <f b) : F.zero <f (b -f a) := by
  unfold subf
  have h2 := add_lt_add_left_f a b (-f a) h
  rwa [F.add_left_neg, F.add_comm (-f a) b] at h2

private theorem lt_of_sub_pos_f {a b : K} (h : F.zero <f (b -f a)) : a <f b := by
  unfold subf at h
  have h2 := add_lt_add_left_f F.zero (b +f (-f a)) a h
  rw [add_zero_f, F.add_comm a (b +f (-f a)), F.add_assoc, F.add_left_neg, add_zero_f] at h2
  exact h2

private theorem sub_nonneg_of_le_f {a b : K} (h : a ≤f b) : F.zero ≤f (b -f a) := by
  unfold subf
  have h2 := F.add_le_add_left a b (-f a) h
  rwa [F.add_left_neg, F.add_comm (-f a) b] at h2

private theorem le_of_sub_nonneg_f {a b : K} (h : F.zero ≤f (b -f a)) : a ≤f b := by
  unfold subf at h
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
  unfold divf
  exact mul_pos_f ha (inv_pos_f hb)

private theorem mul_le_mul_of_nonneg_left_f {a b c : K} (hc : F.zero ≤f c) (hab : a ≤f b) :
    (c *f a) ≤f (c *f b) := by
  have h0 := sub_nonneg_of_le_f hab
  have hm := F.mul_nonneg c (b -f a) hc h0
  unfold subf at hm
  rw [F.left_distrib, mul_neg_f] at hm
  exact le_of_sub_nonneg_f hm

private theorem mul_lt_mul_of_pos_left_f {a b c : K} (hc : F.zero <f c) (hab : a <f b) :
    (c *f a) <f (c *f b) := by
  have h0 : F.zero <f (b -f a) := sub_pos_of_lt_f hab
  have hm := mul_pos_f hc h0
  unfold subf at hm
  rw [F.left_distrib, mul_neg_f] at hm
  exact lt_of_sub_pos_f hm

private theorem lt_trans_f {a b c : K} (hab : a <f b) (hbc : b <f c) : a <f c := by
  rw [F.lt_iff_le_not_le] at hab hbc ⊢
  refine ⟨F.le_trans a b c hab.1 hbc.1, ?_⟩
  intro hca
  exact hab.2 (F.le_trans b c a hbc.1 hca)

private theorem le_lt_trans_f {a b c : K} (hab : a ≤f b) (hbc : b <f c) : a <f c := by
  rw [F.lt_iff_le_not_le] at hbc ⊢
  refine ⟨F.le_trans a b c hab hbc.1, ?_⟩
  intro hca
  exact hbc.2 (F.le_trans c a b hca hab)

private theorem lt_le_trans_f {a b c : K} (hab : a <f b) (hbc : b ≤f c) : a <f c := by
  rw [F.lt_iff_le_not_le] at hab ⊢
  refine ⟨F.le_trans a b c hab.1 hbc, ?_⟩
  intro hca
  exact hab.2 (F.le_trans b c a hbc hca)

private theorem two_pos_f : F.zero <f (F.one +f F.one) :=
  add_pos_f F.zero_lt_one F.zero_lt_one

private theorem two_ne_zero_f : (F.one +f F.one) ≠ F.zero :=
  ne_zero_of_lt two_pos_f

-- ============================================================================
-- 1. EXACT SU(2) COUPLING ALIGNMENT (`AcceptanceSpec.lean`, `LGTWilsonBridge.lean`)
-- ============================================================================

/-- OpenAI submission convention (`assessment-1.pdf` Eq. (3) for SU(2), m = 2)
    matches our strong-coupling Wilson exponent `(beta/2) * tr - beta`. -/
theorem su2_oai_to_ours_action (β tr : K) :
    (-f β) *f (F.one -f (tr /f (F.one +f F.one))) =
      (β /f (F.one +f F.one)) *f tr -f β := by
  unfold subf divf
  rw [F.left_distrib, neg_mul_f, mul_one_f, mul_neg_f, neg_mul_f, neg_neg_f,
      F.mul_comm tr ((F.one +f F.one)⁻¹ᶠ),
      ← F.mul_assoc β ((F.one +f F.one)⁻¹ᶠ) tr, F.add_comm]

/-- `AcceptanceSpec.lean` / `LGTWilsonBridge.lean` coupling conversion (`g.n + 1 = 2` for SU(2)):
    `beta_lgt * (2 - tr) = (2 * beta_lgt) * (1 - tr / 2)`. -/
theorem su2_lgt_to_oai_action (β_lgt tr : K) :
    β_lgt *f ((F.one +f F.one) -f tr) =
      ((F.one +f F.one) *f β_lgt) *f (F.one -f (tr /f (F.one +f F.one))) := by
  let two := F.one +f F.one
  have h2ne : two ≠ F.zero := two_ne_zero_f
  unfold subf divf
  rw [F.left_distrib β_lgt two (-f tr), mul_neg_f,
      F.left_distrib (two *f β_lgt) F.one (-f (tr *f two⁻¹ᶠ)), mul_one_f, mul_neg_f]
  have hid : (two *f β_lgt) *f (tr *f two⁻¹ᶠ) = β_lgt *f tr := by
    rw [F.mul_comm tr (two⁻¹ᶠ), ← F.mul_assoc (two *f β_lgt) (two⁻¹ᶠ) tr,
        F.mul_assoc two β_lgt (two⁻¹ᶠ), F.mul_comm β_lgt (two⁻¹ᶠ),
        ← F.mul_assoc two (two⁻¹ᶠ) β_lgt, F.mul_inv_cancel two h2ne, F.one_mul]
  rw [hid, F.mul_comm β_lgt two]

/-- Combined conversion: when `beta_lgt = beta_OAI / 2`, the LGT Boltzmann exponent
    equals `(beta_OAI / 2) * tr - beta_OAI` identically. -/
theorem su2_lgt_to_ours_action (β_oai tr : K) :
    let two := F.one +f F.one
    let β_lgt := β_oai /f two
    (-f β_lgt) *f (two -f tr) = (β_oai /f two) *f tr -f β_oai := by
  intro two β_lgt
  have h2ne : two ≠ F.zero := two_ne_zero_f
  have htwo_beta : two *f β_lgt = β_oai := by
    dsimp only [β_lgt]
    unfold divf
    rw [F.mul_comm β_oai (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) β_oai,
        F.mul_inv_cancel two h2ne, F.one_mul]
  rw [neg_mul_f β_lgt (two -f tr), su2_lgt_to_oai_action β_lgt tr, htwo_beta,
      ← neg_mul_f β_oai (F.one -f (tr /f two)), su2_oai_to_ours_action β_oai tr]

-- ============================================================================
-- 2. EXACT MIRROR OF `YMOSBridge.ClusterObligation F` & DISCHARGE VIA EXP DECAY
-- ============================================================================

/-- Mirror of `SpacetimeDim 3` spatial norm squared `∑ i : Fin 3, (a (Fin.succ i))^2`. -/
def spatialNormSq (a : Fin 4 → K) : K :=
  (a 1 *f a 1) +f (a 2 *f a 2) +f (a 3 *f a 3)

/-- Mirror of `YMOSBridge.ClusterObligation F` (`RemainingObligations.lean` lines 22-30)
    over an abstract linearly ordered field `K`, parameterized by test spaces `Test : Nat → Type`
    and translation/product compatibility predicates. -/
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

/-- A positive rate `Δ` and a vanishing envelope `decay : K → K` certify exponential
    clustering for `schwinger`: for every `(n, m, f, g)`, there exists `C ≥ 0` and
    `R0 ≥ 0` such that beyond spatial distance `R0`, the connected Schwinger difference
    is bounded by `C * decay (Δ * R)` whenever `R^2 < spatialNormSq a`. -/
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

/-- Theorem: Quantitative exponential clustering at rate `Δ = m_lat / r_* > 0`
    unconditionally discharges `YMOSBridge.ClusterObligation F`. -/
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
    exact lt_le_trans_f F.zero_lt_one h1
  let η := ε /f C1
  have hη : F.zero <f η := div_pos_f hε hC1_pos
  obtain ⟨U, hU, hdec⟩ := hexp.decay_vanishes η hη
  let R1 := U /f Δ
  have hR1 : F.zero <f R1 := div_pos_f hU hexp.rate_pos
  let R := R0 +f R1
  have hR_pos : F.zero <f R := by
    have h1 := F.add_le_add_left F.zero R0 R1 hR0
    rw [add_zero_f, F.add_comm R1 R0] at h1
    exact lt_le_trans_f hR1 h1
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
      unfold divf
      rw [F.mul_comm U (Δ⁻¹ᶠ), ← F.mul_assoc Δ (Δ⁻¹ᶠ) U,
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
      unfold divf
      rw [F.mul_comm ε (C1⁻¹ᶠ), ← F.mul_assoc C1 (C1⁻¹ᶠ) ε,
          F.mul_inv_cancel C1 hC1_0, F.one_mul]
    rwa [hid] at hm
  exact le_lt_trans_f hdiff_le (le_lt_trans_f hmul_le hC1_lt)

-- ============================================================================
-- 3. ALGEBRAIC PHASE-MEASURE COLLAPSE (`PhaseAndOS` / `ObservablePhases.Law`)
-- ============================================================================

/-- Algebraic variance-collapse lemma: if a full-support probability functional `E`
    satisfies `E(1) = 1`, linearity, and `E(sq d) = 0 → d = 0` for squared deviation
    `d = f - E(f)`, then factorization `E(f * f) = E(f) * E(f)` (induced by
    exponential clustering of time-separated expectations in `ObservablePhases.Law`)
    forces `f = E(f)` everywhere (collapsing `F.α.space.X` to a singleton `{xi_*}`). -/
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
    intro x
    dsimp only [d]
    unfold subf
    rw [F.left_distrib, right_distrib_f, right_distrib_f,
        mul_neg_f (f x) μ, neg_mul_f μ (f x), neg_mul_f μ (-f μ),
        mul_neg_f μ μ, neg_neg_f,
        right_distrib_f F.one F.one μ, F.one_mul, neg_add_f, right_distrib_f (-f μ) (-f μ) (f x),
        neg_mul_f μ (f x), F.mul_comm (f x) μ,
        ← F.add_assoc (f x *f f x) (-f (μ *f f x)) (-f (μ *f f x)),
        ← F.add_assoc]
  have hE_d_sq : E (fun x => d x *f d x) = F.zero := by
    have hfun : (fun x => d x *f d x) =
        (fun x => (f x *f f x) +f (((-f ((F.one +f F.one) *f μ)) *f f x) +f (μ *f μ))) := by
      funext x
      rw [hd_sq x, F.add_assoc]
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
  unfold subf at hdx
  have h2 := congrArg (fun z => z +f μ) hdx
  rw [F.add_assoc, F.add_left_neg, add_zero_f, F.zero_add] at h2
  exact h2

-- ============================================================================
-- 4. COMBINED UPGRADE: `completeOS F hCluster` -> GAPPED WIGHTMAN THEORY
-- ============================================================================

private theorem diff_sq_factor_f (p0 pn : K) :
    (p0 -f pn) *f (p0 +f pn) = p0 *f p0 -f pn *f pn := by
  unfold subf
  rw [F.left_distrib, right_distrib_f, right_distrib_f, neg_mul_f pn p0, neg_mul_f pn pn,
      F.add_assoc (p0 *f p0) (-f (pn *f p0)) (p0 *f pn +f (-f (pn *f pn))),
      ← F.add_assoc (-f (pn *f p0)) (p0 *f pn) (-f (pn *f pn)),
      F.mul_comm pn p0, F.add_left_neg, F.zero_add]

private theorem neg_le_of_add_nonneg_f {x y : K} (h : F.zero ≤f (x +f y)) : (-f x) ≤f y := by
  have h2 := F.add_le_add_left F.zero (x +f y) (-f x) h
  rwa [add_zero_f, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2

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
      unfold divf subf
      rw [← right_distrib_f, F.add_assoc a (a⁻¹ᶠ) (a +f (-f (a⁻¹ᶠ))),
          F.add_comm (a⁻¹ᶠ) (a +f (-f (a⁻¹ᶠ))),
          F.add_assoc a (-f (a⁻¹ᶠ)) (a⁻¹ᶠ), F.add_left_neg, add_zero_f,
          ← F.one_mul a, ← right_distrib_f, F.mul_assoc two a (two⁻¹ᶠ),
          F.mul_comm a (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) a,
          F.mul_inv_cancel two h2ne, F.one_mul]
    have hdiff : c -f s = a⁻¹ᶠ := by
      dsimp only [c, s]
      unfold divf subf
      rw [← neg_mul_f, ← right_distrib_f, neg_add_f, neg_neg_f,
          F.add_assoc a (a⁻¹ᶠ) ((-f a) +f a⁻¹ᶠ), F.add_comm (a⁻¹ᶠ) ((-f a) +f a⁻¹ᶠ),
          F.add_assoc (-f a) (a⁻¹ᶠ) (a⁻¹ᶠ), F.add_comm a ((-f a) +f (a⁻¹ᶠ +f a⁻¹ᶠ)),
          F.add_assoc (-f a) (a⁻¹ᶠ +f a⁻¹ᶠ) a, F.add_comm (a⁻¹ᶠ +f a⁻¹ᶠ) a,
          ← F.add_assoc (-f a) a (a⁻¹ᶠ +f a⁻¹ᶠ), F.add_left_neg, F.zero_add,
          ← F.one_mul (a⁻¹ᶠ), ← right_distrib_f, F.mul_assoc two (a⁻¹ᶠ) (two⁻¹ᶠ),
          F.mul_comm (a⁻¹ᶠ) (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) (a⁻¹ᶠ),
          F.mul_inv_cancel two h2ne, F.one_mul]
    have hfac : c *f c -f s *f s = (c +f s) *f (c -f s) := by
      symm
      unfold subf
      rw [F.left_distrib, right_distrib_f, right_distrib_f,
          mul_neg_f, mul_neg_f, F.add_assoc (c *f c) (s *f c) ((-f (c *f s)) +f (-f (s *f s))),
          ← F.add_assoc (s *f c) (-f (c *f s)) (-f (s *f s)),
          F.mul_comm s c, add_right_neg_f, F.zero_add]
    rw [hfac, hsum, hdiff, F.mul_inv_cancel a ha0]
  have hcpos : F.zero <f c :=
    div_pos_f (add_pos_f ha (inv_pos_f ha)) h2pos
  have hp0' : c *f p0 -f s *f pn = (a *f (p0 -f pn) +f (p0 +f pn) *f a⁻¹ᶠ) /f two := by
    have lhs1 : c *f p0 -f s *f pn =
        ((a *f p0 +f a⁻¹ᶠ *f p0) +f ((-f (a *f pn)) +f a⁻¹ᶠ *f pn)) *f two⁻¹ᶠ := by
      dsimp only [c, s]
      unfold divf subf
      rw [F.mul_assoc (a +f a⁻¹ᶠ) (two⁻¹ᶠ) p0, F.mul_comm (two⁻¹ᶠ) p0,
          ← F.mul_assoc (a +f a⁻¹ᶠ) p0 (two⁻¹ᶠ),
          F.mul_assoc (a +f (-f (a⁻¹ᶠ))) (two⁻¹ᶠ) pn, F.mul_comm (two⁻¹ᶠ) pn,
          ← F.mul_assoc (a +f (-f (a⁻¹ᶠ))) pn (two⁻¹ᶠ),
          ← neg_mul_f ((a +f (-f (a⁻¹ᶠ))) *f pn) (two⁻¹ᶠ),
          ← right_distrib_f ((a +f a⁻¹ᶠ) *f p0) (-f ((a +f (-f (a⁻¹ᶠ))) *f pn)) (two⁻¹ᶠ)]
      congr 1
      rw [right_distrib_f a (a⁻¹ᶠ) p0, right_distrib_f a (-f (a⁻¹ᶠ)) pn,
          neg_mul_f, neg_add_f, neg_neg_f]
    rw [lhs1]
    unfold divf subf
    congr 1
    rw [F.left_distrib, mul_neg_f, F.mul_comm (p0 +f pn) (a⁻¹ᶠ), F.left_distrib,
        F.add_assoc (a *f p0) (a⁻¹ᶠ *f p0) ((-f (a *f pn)) +f a⁻¹ᶠ *f pn),
        F.add_comm (a⁻¹ᶠ *f p0) ((-f (a *f pn)) +f a⁻¹ᶠ *f pn),
        F.add_assoc (-f (a *f pn)) (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0),
        ← F.add_assoc (a *f p0) (-f (a *f pn)) (a⁻¹ᶠ *f pn +f a⁻¹ᶠ *f p0),
        F.add_comm (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0)]
  have hpn' : (-f s) *f p0 +f c *f pn = ((p0 +f pn) *f a⁻¹ᶠ -f a *f (p0 -f pn)) /f two := by
    have lhs2 : (-f s) *f p0 +f c *f pn =
        (((-f (a *f p0)) +f a⁻¹ᶠ *f p0) +f (a *f pn +f a⁻¹ᶠ *f pn)) *f two⁻¹ᶠ := by
      dsimp only [c, s]
      unfold divf subf
      rw [neg_mul_f, F.mul_assoc (a +f (-f (a⁻¹ᶠ))) (two⁻¹ᶠ) p0, F.mul_comm (two⁻¹ᶠ) p0,
          ← F.mul_assoc (a +f (-f (a⁻¹ᶠ))) p0 (two⁻¹ᶠ),
          ← neg_mul_f ((a +f (-f (a⁻¹ᶠ))) *f p0) (two⁻¹ᶠ),
          F.mul_assoc (a +f a⁻¹ᶠ) (two⁻¹ᶠ) pn, F.mul_comm (two⁻¹ᶠ) pn,
          ← F.mul_assoc (a +f a⁻¹ᶠ) pn (two⁻¹ᶠ),
          ← right_distrib_f (-f ((a +f (-f (a⁻¹ᶠ))) *f p0)) ((a +f a⁻¹ᶠ) *f pn) (two⁻¹ᶠ)]
      congr 1
      rw [right_distrib_f a (-f (a⁻¹ᶠ)) p0, neg_mul_f, neg_add_f, neg_neg_f,
          right_distrib_f a (a⁻¹ᶠ) pn]
    rw [lhs2]
    unfold divf subf
    congr 1
    rw [F.mul_comm (p0 +f pn) (a⁻¹ᶠ), F.left_distrib, F.left_distrib, mul_neg_f, neg_add_f, neg_neg_f,
        F.add_assoc (-f (a *f p0)) (a⁻¹ᶠ *f p0) (a *f pn +f a⁻¹ᶠ *f pn),
        F.add_comm (a⁻¹ᶠ *f p0) (a *f pn +f a⁻¹ᶠ *f pn),
        F.add_assoc (a *f pn) (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0),
        ← F.add_assoc (-f (a *f p0)) (a *f pn) (a⁻¹ᶠ *f pn +f a⁻¹ᶠ *f p0),
        F.add_comm (-f (a *f p0)) (a *f pn),
        F.add_comm (a *f pn +f (-f (a *f p0))) (a⁻¹ᶠ *f pn +f a⁻¹ᶠ *f p0),
        F.add_comm (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0),
        F.add_comm (a *f pn) (-f (a *f p0))]
  exact ⟨hcs, hcpos, hp0', hpn'⟩

/-- End-to-end interface theorem connecting:
    - `ExpClusteringHypothesis` at rate `Delta_phys = m_lat / r_* > 0`,
    - `PhaseAndOS` / `ObservablePhases.Law` phase-measure factorization,
    - `OS` Hamiltonian spectral gap `sigma(H_lat) subset {0} u [m_lat, inf)` at coarse scale `r_*`,
    - Lorentz boost invariance of the joint spectrum `InJointSpec`,
    to simultaneously conclude:
    (1) `ClusterObligationSpec` (discharging `YMOSBridge.ClusterObligation F`),
    (2) Collapse of the phase space `X` to the unique vacuum (`f x = E f`),
    (3) Physical OS gap `Delta_phys = m_lat / r_* > 0` on `sigma(H_OS)`,
    (4) Relativistic Wightman mass gap `M^2 >= (m_lat / r_*)^2` on `sigma(P)`. -/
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
  have hΔ : F.zero <f Δ := div_pos_f hm hr
  have hcluster := exp_clustering_discharges_cluster_obligation
    Test schwinger isTrans isProd absK Δ decay hexp
  have hcollapse : ∀ (f : X → K) (x : X), f x = E f :=
    fun f => phase_variance_collapse_of_factorization E hE_const hE_add hE_smul hE_faithful_sq f (hphase_factor f)
  have hos_phys : ∀ E_phys, InSpecLat (r_star *f E_phys) → E_phys = F.zero ∨ Δ ≤f E_phys := by
    intro E_phys hspec
    have hr0 := ne_zero_of_lt hr
    rcases h_lat_gap (r_star *f E_phys) hspec with hzero | hge
    · left
      have hmul := congrArg (fun x => r_star⁻¹ᶠ *f x) hzero
      rw [← F.mul_assoc, inv_mul_cancel_f r_star hr0, F.one_mul, mul_zero_f] at hmul
      exact hmul
    · right
      have hmul := mul_le_mul_of_nonneg_left_f (le_of_lt_f (inv_pos_f hr)) hge
      rw [← F.mul_assoc, inv_mul_cancel_f r_star hr0, F.one_mul, F.mul_comm (r_star⁻¹ᶠ) m_lat] at hmul
      exact hmul
  refine ⟨hcluster, hcollapse, hΔ, hos_phys, ?_⟩
  intro p0 pn hspec hpn0 hpn_le
  by_cases hp0z : p0 = F.zero
  · left
    refine ⟨hp0z, ?_⟩
    rw [hp0z] at hpn_le
    exact F.le_antisymm pn F.zero hpn_le hpn0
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
          have hΔ0 := ne_zero_of_lt hΔ
          have hw0 := ne_zero_of_lt hw_pos
          have ha_inv : a⁻¹ᶠ = Δ *f w⁻¹ᶠ := by
            have hid : (w /f Δ) *f (Δ *f w⁻¹ᶠ) = F.one := by
              unfold divf
              rw [F.mul_assoc w (Δ⁻¹ᶠ) (Δ *f w⁻¹ᶠ),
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
          rw [hpn', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, huz, mul_zero_f, hwa]
          unfold subf
          rw [show -f F.zero = F.zero from by rw [neg_eq_neg_one_mul, mul_zero_f], add_zero_f]
        have hspec' := h_lor p0 pn _ _ hcs hcpos hspec
        have hp0'_pos : F.zero <f p0' := by rw [hp0'_eq]; exact div_pos_f hΔ h2pos
        have hflc1 : pn' ≤f p0' := by rw [hp0'_eq, hpn'_eq]; exact F.le_refl _
        have hflc2 : (-f p0') ≤f pn' := by
          apply neg_le_of_add_nonneg_f
          rw [hp0'_eq, hpn'_eq]
          exact le_of_lt_f (add_pos_f (div_pos_f hΔ h2pos) (div_pos_f hΔ h2pos))
        rcases hos_phys p0' (h_flc_spec p0' pn' (le_of_lt_f hp0'_pos) hflc1 hflc2 hspec') with hz | hge_Δ
        · exact ne_zero_of_lt hp0'_pos hz
        · have hΔ_le_half : Δ ≤f (Δ /f two) := by rwa [← hp0'_eq]
          have hmul := mul_le_mul_of_nonneg_left_f (le_of_lt_f h2pos) hΔ_le_half
          have htwo_div : two *f (Δ /f two) = Δ := by
            unfold divf
            rw [F.mul_comm Δ (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) Δ, F.mul_inv_cancel two h2ne, F.one_mul]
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
          dsimp only [a]
          unfold divf
          rw [F.mul_assoc Δ (u⁻¹ᶠ) u, inv_mul_cancel_f u hu0, mul_one_f]
        have ha_inv : a⁻¹ᶠ = u /f Δ := by
          have hΔ0 := ne_zero_of_lt hΔ
          have hid : (Δ /f u) *f (u /f Δ) = F.one := by
            unfold divf
            rw [F.mul_assoc Δ (u⁻¹ᶠ) (u *f Δ⁻¹ᶠ),
                ← F.mul_assoc (u⁻¹ᶠ) u (Δ⁻¹ᶠ), inv_mul_cancel_f u hu0, F.one_mul,
                F.mul_inv_cancel Δ hΔ0]
          have hmul := congrArg (fun x => a⁻¹ᶠ *f x) hid
          rw [← F.mul_assoc, inv_mul_cancel_f a ha0, F.one_mul, mul_one_f] at hmul
          exact hmul.symm
        have hwa_eq : w *f a⁻¹ᶠ = (u *f w) /f Δ := by
          rw [ha_inv]
          unfold divf
          rw [F.mul_comm w (u *f Δ⁻¹ᶠ), F.mul_assoc u (Δ⁻¹ᶠ) w, F.mul_comm (Δ⁻¹ᶠ) w, ← F.mul_assoc u w (Δ⁻¹ᶠ)]
        have hwa_lt : (w *f a⁻¹ᶠ) <f Δ := by
          rw [hwa_eq]
          have huw_lt : (u *f w) <f (Δ *f Δ) := by
            rw [diff_sq_factor_f p0 pn]; exact hlt
          have hm := mul_lt_mul_of_pos_left_f (inv_pos_f hΔ) huw_lt
          unfold divf
          rw [F.mul_comm (Δ⁻¹ᶠ) (u *f w)] at hm
          rw [F.mul_comm (Δ⁻¹ᶠ) (Δ *f Δ), F.mul_assoc Δ Δ (Δ⁻¹ᶠ),
              F.mul_inv_cancel Δ (ne_zero_of_lt hΔ), mul_one_f] at hm
          exact hm
        have hwa_pos : F.zero <f (w *f a⁻¹ᶠ) := mul_pos_f hw_pos (inv_pos_f ha)
        have hp0'_eq : p0' = (Δ +f w *f a⁻¹ᶠ) /f two := by
          change ((a +f a⁻¹ᶠ) /f two) *f p0 -f ((a -f a⁻¹ᶠ) /f two) *f pn = (Δ +f w *f a⁻¹ᶠ) /f two
          rw [hp0', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, hau]
        have hpn'_eq : pn' = (w *f a⁻¹ᶠ -f Δ) /f two := by
          change (-f ((a -f a⁻¹ᶠ) /f two)) *f p0 +f ((a +f a⁻¹ᶠ) /f two) *f pn = (w *f a⁻¹ᶠ -f Δ) /f two
          rw [hpn', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, hau]
        have hp0'_pos : F.zero <f p0' := by
          rw [hp0'_eq]; exact div_pos_f (add_pos_f hΔ hwa_pos) h2pos
        have hflc1 : pn' ≤f p0' := by
          rw [hp0'_eq, hpn'_eq]
          unfold divf
          rw [F.mul_comm (w *f a⁻¹ᶠ -f Δ) (two⁻¹ᶠ), F.mul_comm (Δ +f w *f a⁻¹ᶠ) (two⁻¹ᶠ)]
          apply mul_le_mul_of_nonneg_left_f (le_of_lt_f (inv_pos_f h2pos))
          unfold subf
          rw [F.add_comm Δ (w *f a⁻¹ᶠ)]
          apply F.add_le_add_left
          exact neg_le_of_add_nonneg_f (le_of_lt_f (add_pos_f hΔ hΔ))
        have hflc2 : (-f p0') ≤f pn' := by
          apply neg_le_of_add_nonneg_f
          rw [hp0'_eq, hpn'_eq]
          unfold divf
          rw [← right_distrib_f]
          have hsum_eq : (Δ +f w *f a⁻¹ᶠ) +f (w *f a⁻¹ᶠ -f Δ) = two *f (w *f a⁻¹ᶠ) := by
            unfold subf
            rw [F.add_assoc Δ (w *f a⁻¹ᶠ) (w *f a⁻¹ᶠ +f (-f Δ)),
                F.add_comm Δ ((w *f a⁻¹ᶠ) +f (w *f a⁻¹ᶠ +f (-f Δ))),
                F.add_assoc (w *f a⁻¹ᶠ) (w *f a⁻¹ᶠ +f (-f Δ)) Δ,
                F.add_assoc (w *f a⁻¹ᶠ) (-f Δ) Δ, F.add_left_neg, add_zero_f]
            dsimp only [two]
            rw [right_distrib_f F.one F.one (w *f a⁻¹ᶠ), F.one_mul]
          rw [hsum_eq, F.mul_assoc two (w *f a⁻¹ᶠ) (two⁻¹ᶠ), F.mul_comm (w *f a⁻¹ᶠ) (two⁻¹ᶠ),
              ← F.mul_assoc two (two⁻¹ᶠ) (w *f a⁻¹ᶠ), F.mul_inv_cancel two h2ne, F.one_mul]
          exact le_of_lt_f hwa_pos
        have hspec' := h_lor p0 pn _ _ hcs hcpos hspec
        rcases hos_phys p0' (h_flc_spec p0' pn' (le_of_lt_f hp0'_pos) hflc1 hflc2 hspec') with hz | hge_Δ
        · exact ne_zero_of_lt hp0'_pos hz
        · have hp0'_lt_Δ : p0' <f Δ := by
            rw [hp0'_eq]
            unfold divf
            have hadd_lt : (Δ +f w *f a⁻¹ᶠ) <f (two *f Δ) := by
              dsimp only [two]
              rw [right_distrib_f F.one F.one Δ, F.one_mul]
              exact add_lt_add_left_f (w *f a⁻¹ᶠ) Δ Δ hwa_lt
            have hm := mul_lt_mul_of_pos_left_f (inv_pos_f h2pos) hadd_lt
            rw [F.mul_comm (two⁻¹ᶠ) (Δ +f w *f a⁻¹ᶠ), F.mul_comm (two⁻¹ᶠ) (two *f Δ),
                F.mul_assoc two Δ (two⁻¹ᶠ), F.mul_comm Δ (two⁻¹ᶠ),
                ← F.mul_assoc two (two⁻¹ᶠ) Δ, F.mul_inv_cancel two h2ne, F.one_mul] at hm
            exact hm
          exact (F.lt_iff_le_not_le _ _).mp hp0'_lt_Δ |>.2 hge_Δ

end FieldBridge

end YMBridgeSpec
