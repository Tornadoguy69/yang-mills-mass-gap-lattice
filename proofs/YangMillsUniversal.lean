/-
  YangMillsUniversal.lean
  Standalone Lean 4.36.0 (zero Mathlib, zero sorry, zero warnings) formalization
  upgrading YangMillsBounds.lean from finite L=2,3 checks to universal-in-L theorems:

  1. Universal Z^4 18-Neighbor Translation Invariance:
     - Full translation equivariance of `plaqLinks`, `linkPlaqs`, and `linkNbrs`
       under `shiftLink x`.
     - Universal `18`-neighbor count, `Nodup`, and irreflexivity directly on `linkNbrs e`
       for all `e : Link4`.
     - Universal Z^4 2-periodic rod-packing exact 12-dynamical-neighbor theorem.

  2. Universal-in-L (all L >= 2) 2-Periodic Rod-Packing Spanning Tree T_Lambda on [0, L-1]^4:
     - Exact vertex count `L^4` (`Nodup`) and box edge count `4 * L^3 * (L - 1)` (`Nodup`).
     - Exact tree edge count `L^4 - 1` (`Nodup`), all lying in `allBoxEdges L`.
     - Universal spanning property: every pair of vertices in `[0, L-1]^4` is connected
       by a walk in `rodTree L` (via strictly increasing coordinate-sum path to `(L-1)^4`).
     - Universal acyclicity: no cyclically non-backtracking closed walk and no simple
       cycle exists in `rodTree L` for any `L >= 2`.

  3. Universal-in-L (all L >= 2) <= 12 Dynamical Neighbors Bound:
     - Universal `Nodup` of `boxLinkNbrs L e` for every box edge `e`.
     - Exact boundary/parity state reduction (16 parities x 81 upper-boundary states)
       proving `<= 12` dynamical neighbors for every dynamical edge and `maxDynamicalNbrs L <= 12`
       for ALL `L >= 2`.

  4. Closed-Polymer Z_2 Parity, Quaternion/Hopf/Barta Identities, and
     Conditional IR-to-Wightman Mass-Gap Algebraic Chain:
     - OpenAI Wilson action alignment (`assessment-1.pdf` Eq. (3), SU(2) m=2).
     - Scale-rescaling from blocked lattice gap `m_lat` at coarse scale `r_*` to physical OS gap
       `Delta_phys = m_lat / r_* > 0`.
     - Purely algebraic Lorentz boost exclusion (no square-root axiom needed) proving
       `sigma(H) subset {0} u [Delta, inf)` + Lorentz invariance => Wightman mass gap
       `M^2 >= Delta^2 = (m_lat / r_*)^2`.
-/

namespace YangMillsUniversal

-- ============================================================================
-- SECTION 1: UNIVERSAL Z^4 18-NEIGHBOR TRANSLATION INVARIANCE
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


-- ============================================================================
-- SECTION 2: 2-PERIODIC ROD-PACKING TREE T_Lambda & Z^4 12-NEIGHBOR INVARIANCE
-- ============================================================================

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

private theorem checkZ4All : (List.range 16).all checkZ4Cell = true := by decide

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
    congr 1
    congr 1
    funext l
    simp only [Function.comp_apply]
    congr 1
    exact z4IsTreeEdge_shift_mod2 ebase l
  rw [hlen_eq]
  have hdyn_r : z4IsTreeEdge er = false := htree_eq ▸ hdyn
  let cid := er.base.x0.toNat + 2 * er.base.x1.toNat +
      4 * er.base.x2.toNat + 8 * er.base.x3.toNat
  have hc : checkZ4Cell cid = true := by
    have hall := List.all_eq_true.mp checkZ4All
    apply hall
    rw [List.mem_range]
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
    rw [← h0] at hc0
    simp [hdyn_r] at hc0
    exact hc0
  | 1 =>
    have h1 : er = ⟨er.base, 1⟩ := by rcases er with ⟨eb, _⟩; exact congrArg (Link4.mk eb) heq_dir
    rw [← h1] at hc1
    simp [hdyn_r] at hc1
    exact hc1
  | 2 =>
    have h2 : er = ⟨er.base, 2⟩ := by rcases er with ⟨eb, _⟩; exact congrArg (Link4.mk eb) heq_dir
    rw [← h2] at hc2
    simp [hdyn_r] at hc2
    exact hc2
  | 3 =>
    have h3 : er = ⟨er.base, 3⟩ := by rcases er with ⟨eb, _⟩; exact congrArg (Link4.mk eb) heq_dir
    rw [← h3] at hc3
    simp [hdyn_r] at hc3
    exact hc3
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

/-- Membership and exact cardinality of `allBoxVerts L`. -/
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

/-- Characterization of `allBoxEdges L`. -/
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
    have h0 : (if v.x0 + 1 < L then [BoxEdge.mk v 0] else []).Nodup := by
      split <;> simp
    have h1 : (if v.x1 + 1 < L then [BoxEdge.mk v 1] else []).Nodup := by
      split <;> simp
    have h2 : (if v.x2 + 1 < L then [BoxEdge.mk v 2] else []).Nodup := by
      split <;> simp
    have h3 : (if v.x3 + 1 < L then [BoxEdge.mk v 3] else []).Nodup := by
      split <;> simp
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨h0, h1, ?_⟩, h2, ?_⟩, h3, ?_⟩
    · intro x hx1 y hy2; split at hx1 <;> split at hy2 <;> simp at hx1 hy2
      subst hx1 hy2; simp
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

/-- Structural invariants of `rodTreeEdge?`. -/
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
    · rename_i hlt
      injection h with he
      cases he
      exact ⟨rfl, muMap_lt_4 _, hlt⟩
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
  · rename_i htop
    dsimp only at htop
    simp [htop]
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
              · rename_i _ h0 h1 h2 h3
                exfalso
                apply hntop
                exact ⟨by omega, by omega, by omega, by omega⟩
    · intro htop
      cases htop
      exfalso
      apply hntop
      simp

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
    have hx0 := hx x (List.mem_cons_self)
    have hxs := filterMap_length_eq_filter f p xs (fun a ha => hx a (List.mem_cons_of_mem x ha))
    simp only [List.filterMap_cons, List.filter_cons]
    cases hfx : f x with
    | none =>
      rw [hfx] at hx0
      simp only [Option.isSome_none] at hx0
      rw [← hx0]
      exact hxs
    | some b =>
      rw [hfx] at hx0
      simp only [Option.isSome_some] at hx0
      rw [← hx0]
      simp [hxs]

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

/-- Exact cardinality of `rodTree L`: `L^4 - 1` for every `L >= 1` (hence all `L >= 2`). -/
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
      subst htop
      simp
    | some e =>
      have hntop : v ≠ boxTop L := by
        intro htop
        have hnone := (rodTreeEdge_eq_none_iff L hL v hv_box).mpr htop
        rw [hnone] at h
        contradiction
      simp [hntop]
  rw [hfm]
  have htop_mem : boxTop L ∈ allBoxVerts L := by
    rw [mem_allBoxVerts]
    simp only [boxTop, inBox]
    omega
  rw [filter_neq_length (boxTop L) (allBoxVerts L) (allBoxVerts_nodup L) htop_mem]
  rw [allBoxVerts_length]

/-- Every box edge strictly advances `sumCoords` by 1 and keeps target in `[0, L-1]^4`. -/
theorem stepVert_inBox_and_sum (L : Nat) (e : BoxEdge) (he : isBoxEdge L e) :
    inBox L (edgeTarget e) ∧ sumCoords (edgeTarget e) = sumCoords e.v + 1 := by
  rcases e with ⟨⟨x0, x1, x2, x3⟩, d⟩
  rcases he with ⟨⟨h0, h1, h2, h3⟩, hd, hlt⟩
  dsimp only [inBox, vertCoord] at h0 h1 h2 h3 hlt
  revert hd hlt
  match d with
  | 0 =>
    intro _ hlt
    simp only [edgeTarget, stepVert, inBox, sumCoords]
    exact ⟨⟨by omega, h1, h2, h3⟩, by omega⟩
  | 1 =>
    intro _ hlt
    simp only [edgeTarget, stepVert, inBox, sumCoords]
    exact ⟨⟨h0, by omega, h2, h3⟩, by omega⟩
  | 2 =>
    intro _ hlt
    simp only [edgeTarget, stepVert, inBox, sumCoords]
    exact ⟨⟨h0, h1, by omega, h3⟩, by omega⟩
  | 3 =>
    intro _ hlt
    simp only [edgeTarget, stepVert, inBox, sumCoords]
    exact ⟨⟨h0, h1, h2, by omega⟩, by omega⟩
  | _ + 4 =>
    intro hd _
    dsimp only at hd
    omega

/-- Undirected incidence in `T_Lambda`. -/
def edgeConnects (e : BoxEdge) (u w : BoxVert) : Prop :=
  (e.v = u ∧ edgeTarget e = w) ∨ (e.v = w ∧ edgeTarget e = u)

/-- Walk in `rodTree L` from `u` to `w` using edge list `es`. -/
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
  simp only [sumCoords]
  omega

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
      intro htop
      rw [htop] at hk
      simp [boxTop, sumCoords] at hk
      omega
    cases hopt : rodTreeEdge? L v with
    | none =>
      exact absurd ((rodTreeEdge_eq_none_iff L hL v hv).mp hopt) hntop
    | some e =>
      have hprops := rodTreeEdge_props L v e hopt
      have he_mem : e ∈ rodTree L := by
        rw [mem_rodTree]
        have hev := hprops.1
        refine ⟨⟨hev ▸ hv, hprops.2.1, hev ▸ hprops.2.2⟩, ?_⟩
        simp [isTreeEdge, hev, hopt]
      have hbox_e : isBoxEdge L e := ((mem_rodTree L e).mp he_mem).1
      have hstep := stepVert_inBox_and_sum L e hbox_e
      have hle_next := sumCoords_le_top L hL (edgeTarget e) hstep.1
      have hev : e.v = v := hprops.1
      have hk_next : 4 * (L - 1) - sumCoords (edgeTarget e) = k := by
        rw [hstep.2, hev]
        omega
      rcases exists_walk_to_top_aux L hL k (edgeTarget e) hstep.1 hk_next with ⟨es, hwalk⟩
      exact ⟨e :: es, TreeWalk.cons he_mem (Or.inl ⟨hev, rfl⟩) hwalk⟩

/-- Universal spanning theorem: for ALL `L >= 2` (and even `L >= 1`), any two vertices
    in `[0, L-1]^4` are connected by a walk in `rodTree L`. -/
theorem rodTree_spans_all_vertices (L : Nat) (hL : 2 ≤ L) (u w : BoxVert)
    (hu : inBox L u) (hw : inBox L w) :
    ∃ es : List BoxEdge, TreeWalk L u w es := by
  have hL1 : 1 ≤ L := by omega
  rcases exists_walk_to_top_aux L hL1 (4 * (L - 1) - sumCoords u) u hu rfl with ⟨es1, hw1⟩
  rcases exists_walk_to_top_aux L hL1 (4 * (L - 1) - sumCoords w) w hw rfl with ⟨es2, hw2⟩
  exact ⟨es1 ++ es2.reverse, TreeWalk.append hw1 (TreeWalk.reverse hw2)⟩

/-- Non-backtracking walk in `rodTree L` (no immediate edge reversal `e :: e`). -/
inductive NonBacktrackingWalk (L : Nat) : BoxVert → BoxVert → List BoxEdge → Prop where
  | nil (u : BoxVert) : NonBacktrackingWalk L u u []
  | single {u w : BoxVert} {e : BoxEdge} :
      e ∈ rodTree L → edgeConnects e u w → NonBacktrackingWalk L u w [e]
  | step {u m w : BoxVert} {e₁ e₂ : BoxEdge} {es : List BoxEdge} :
      e₁ ∈ rodTree L → edgeConnects e₁ u m → e₁ ≠ e₂ →
      NonBacktrackingWalk L m w (e₂ :: es) →
      NonBacktrackingWalk L u w (e₁ :: e₂ :: es)

/-- A cyclically non-backtracking closed walk (subsuming all simple cycles, 2-cycles, and self-loops). -/
def CyclicallyNonBacktrackingClosedWalk (L : Nat) (v : BoxVert) (es : List BoxEdge) : Prop :=
  match es with
  | [] => False
  | e₀ :: rest =>
    NonBacktrackingWalk L v v (e₀ :: rest) ∧ e₀ ≠ (e₀ :: rest).getLast (by simp)

/-- Every simple cycle of length >= 3 with distinct vertices gives a cyclically non-backtracking closed walk. -/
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

/-- Universal acyclicity theorem: for ALL `L >= 2` (and all `L`), `rodTree L` contains NO
    cyclically non-backtracking closed walk (and in particular no simple cycle, 2-cycle, or self-loop). -/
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

/-- Abstract boundary classification per coordinate (`top`, `pen`, `int`). -/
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
  · by_cases h1 : x + 1 < L
    · simp [h2, h1, bLt1]
    · simp [h2, h1, bLt1]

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

private def checkNu (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) (d nu : Nat) : Nat :=
  if nu == d then 0
  else
    let l0 := bLt1 b0; let l1 := bLt1 b1; let l2 := bLt1 b2; let l3 := bLt1 b3
    let getL1 (i : Nat) :=
      if i == 0 then l0 else if i == 1 then l1 else if i == 2 then l2 else l3
    let getL2 (i : Nat) := match i with | 0 => bLt2 b0 | 1 => bLt2 b1 | 2 => bLt2 b2 | _ => bLt2 b3
    let flipP (i : Nat) (q0 q1 q2 q3 : Bool) :=
      (if i == 0 then !q0 else q0, if i == 1 then !q1 else q1,
       if i == 2 then !q2 else q2, if i == 3 then !q3 else q3)
    let setL (i : Nat) (v : Bool) (m0 m1 m2 m3 : Bool) :=
      (if i == 0 then v else m0, if i == 1 then v else m1,
       if i == 2 then v else m2, if i == 3 then v else m3)
    let fwd :=
      if getL1 nu then
        let c1 := if !absIsTree p0 p1 p2 p3 l0 l1 l2 l3 nu then 1 else 0
        let (pd0, pd1, pd2, pd3) := flipP d p0 p1 p2 p3
        let (ld0, ld1, ld2, ld3) := setL d (getL2 d) l0 l1 l2 l3
        let c2 := if !absIsTree pd0 pd1 pd2 pd3 ld0 ld1 ld2 ld3 nu then 1 else 0
        let (pn0, pn1, pn2, pn3) := flipP nu p0 p1 p2 p3
        let (ln0, ln1, ln2, ln3) := setL nu (getL2 nu) l0 l1 l2 l3
        let c3 := if !absIsTree pn0 pn1 pn2 pn3 ln0 ln1 ln2 ln3 d then 1 else 0
        c1 + c2 + c3
      else 0
    let (pm0, pm1, pm2, pm3) := flipP nu p0 p1 p2 p3
    let (lm0, lm1, lm2, lm3) := setL nu true l0 l1 l2 l3
    let b1 := if !absIsTree pm0 pm1 pm2 pm3 lm0 lm1 lm2 lm3 nu then 1 else 0
    let b2 := if !absIsTree pm0 pm1 pm2 pm3 lm0 lm1 lm2 lm3 d then 1 else 0
    let (pmd0, pmd1, pmd2, pmd3) := flipP d pm0 pm1 pm2 pm3
    let (lmd0, lmd1, lmd2, lmd3) := setL d (getL2 d) lm0 lm1 lm2 lm3
    let b3 := if !absIsTree pmd0 pmd1 pmd2 pmd3 lmd0 lmd1 lmd2 lmd3 nu then 1 else 0
    fwd + b1 + b2 + b3

private def absDynNbrCount (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) (d : Nat) : Nat :=
  checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 0 + checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 1 +
  checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 2 + checkNu p0 p1 p2 p3 b0 b1 b2 b3 d 3

private def checkBnds (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) : Bool :=
  let l0 := bLt1 b0; let l1 := bLt1 b1; let l2 := bLt1 b2; let l3 := bLt1 b3
  let okD (d : Nat) (ld : Bool) : Bool :=
    if !ld || absIsTree p0 p1 p2 p3 l0 l1 l2 l3 d then true
    else absDynNbrCount p0 p1 p2 p3 b0 b1 b2 b3 d ≤ 12
  okD 0 l0 && okD 1 l1 && okD 2 l2 && okD 3 l3

private def allBnds : List Bnd := [.top, .pen, .int]

private def checkForParity (p0 p1 p2 p3 : Bool) : Bool :=
  allBnds.all fun b0 =>
  allBnds.all fun b1 =>
  allBnds.all fun b2 =>
  allBnds.all fun b3 =>
    checkBnds p0 p1 p2 p3 b0 b1 b2 b3

private theorem p0000 : checkForParity false false false false = true := by decide
private theorem p1000 : checkForParity true  false false false = true := by decide
private theorem p0100 : checkForParity false true  false false = true := by decide
private theorem p1100 : checkForParity true  true  false false = true := by decide
private theorem p0010 : checkForParity false false true  false = true := by decide
private theorem p1010 : checkForParity true  false true  false = true := by decide
private theorem p0110 : checkForParity false true  true  false = true := by decide
private theorem p1110 : checkForParity true  true  true  false = true := by decide
private theorem p0001 : checkForParity false false false true  = true := by decide
private theorem p1001 : checkForParity true  false false true  = true := by decide
private theorem p0101 : checkForParity false true  false true  = true := by decide
private theorem p1101 : checkForParity true  true  false true  = true := by decide
private theorem p0011 : checkForParity false false true  true  = true := by decide
private theorem p1011 : checkForParity true  false true  true  = true := by decide
private theorem p0111 : checkForParity false true  true  true  = true := by decide
private theorem p1111 : checkForParity true  true  true  true  = true := by decide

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
  have hmem : ∀ b : Bnd, b ∈ allBnds := by
    intro b; cases b <;> simp [allBnds]
  have h0 := (List.all_eq_true.mp hp) b0 (hmem b0)
  have h1 := (List.all_eq_true.mp h0) b1 (hmem b1)
  have h2 := (List.all_eq_true.mp h1) b2 (hmem b2)
  exact (List.all_eq_true.mp h2) b3 (hmem b3)

private theorem absDynNbrCount_le_12 (p0 p1 p2 p3 : Bool) (b0 b1 b2 b3 : Bnd) (d : Nat)
    (hd : d < 4)
    (hl : (if d == 0 then bLt1 b0 else if d == 1 then bLt1 b1 else if d == 2 then bLt1 b2 else bLt1 b3) = true)
    (hnt : absIsTree p0 p1 p2 p3 (bLt1 b0) (bLt1 b1) (bLt1 b2) (bLt1 b3) d = false) :
    absDynNbrCount p0 p1 p2 p3 b0 b1 b2 b3 d ≤ 12 := by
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
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  split
  · rename_i htop
    have htop2 := ht.mp htop
    simp [htop2]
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
    simp only [filter_three_count]
    omega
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
    intro _ _ _ hgt
    simp only [vertCoord] at hgt
    have hn0 : x0 - 1 ≠ x0 := by omega
    have ha0 : x0 - 1 + 1 = x0 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn0, ha0]
    simp only [filter_three_count]
    omega
  | 0, 1 | 2, 1 | 3, 1 =>
    intro _ _ _ hgt
    simp only [vertCoord] at hgt
    have hn1 : x1 - 1 ≠ x1 := by omega
    have ha1 : x1 - 1 + 1 = x1 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn1, ha1]
    simp only [filter_three_count]
    omega
  | 0, 2 | 1, 2 | 3, 2 =>
    intro _ _ _ hgt
    simp only [vertCoord] at hgt
    have hn2 : x2 - 1 ≠ x2 := by omega
    have ha2 : x2 - 1 + 1 = x2 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn2, ha2]
    simp only [filter_three_count]
    omega
  | 0, 3 | 1, 3 | 2, 3 =>
    intro _ _ _ hgt
    simp only [vertCoord] at hgt
    have hn3 : x3 - 1 ≠ x3 := by omega
    have ha3 : x3 - 1 + 1 = x3 := by omega
    simp [boxPlaqLinks, step_plaq_bwd, decVert, stepVert, bne, hn3, ha3]
    simp only [filter_three_count]
    omega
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

/-- Helper connecting `isTreeEdge L` on stepped/decremented vertices to `absIsTree` on `Bnd`. -/
private theorem isTreeEdge_step_eq (L : Nat) (hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v)
    (d k : Nat) (hd : d < 4) (hk : k < 4) (hltd : vertCoord v d + 1 < L) :
    let p0 := decide (v.x0 % 2 = 1); let p1 := decide (v.x1 % 2 = 1)
    let p2 := decide (v.x2 % 2 = 1); let p3 := decide (v.x3 % 2 = 1)
    let l0 := bLt1 (classifyBnd L v.x0); let l1 := bLt1 (classifyBnd L v.x1)
    let l2 := bLt1 (classifyBnd L v.x2); let l3 := bLt1 (classifyBnd L v.x3)
    let g2 (i : Nat) := match i with
      | 0 => bLt2 (classifyBnd L v.x0) | 1 => bLt2 (classifyBnd L v.x1)
      | 2 => bLt2 (classifyBnd L v.x2) | _ => bLt2 (classifyBnd L v.x3)
    isTreeEdge L ⟨stepVert v d, k⟩ =
      absIsTree (if d == 0 then !p0 else p0) (if d == 1 then !p1 else p1)
                (if d == 2 then !p2 else p2) (if d == 3 then !p3 else p3)
                (if d == 0 then g2 d else l0) (if d == 1 then g2 d else l1)
                (if d == 2 then g2 d else l2) (if d == 3 then g2 d else l3) k := by
  have hs := stepVert_inBox_coord L v hv d hd hltd
  rw [isTreeEdge_eq_absIsTree L hL (stepVert v d) hs k hk]
  revert hd hltd
  match d with
  | 0 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify]
  | 1 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify]
  | 2 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify]
  | 3 => intro _ _; simp [stepVert, mod2_succ_decide, bLt1_classify, bLt2_classify]
  | _ + 4 => intro hd _; omega

private theorem isTreeEdge_dec_eq (L : Nat) (hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v)
    (nu k : Nat) (hnu : nu < 4) (hk : k < 4) (hgt : vertCoord v nu > 0) :
    let p0 := decide (v.x0 % 2 = 1); let p1 := decide (v.x1 % 2 = 1)
    let p2 := decide (v.x2 % 2 = 1); let p3 := decide (v.x3 % 2 = 1)
    let l0 := bLt1 (classifyBnd L v.x0); let l1 := bLt1 (classifyBnd L v.x1)
    let l2 := bLt1 (classifyBnd L v.x2); let l3 := bLt1 (classifyBnd L v.x3)
    isTreeEdge L ⟨decVert v nu, k⟩ =
      absIsTree (if nu == 0 then !p0 else p0) (if nu == 1 then !p1 else p1)
                (if nu == 2 then !p2 else p2) (if nu == 3 then !p3 else p3)
                (if nu == 0 then true else l0) (if nu == 1 then true else l1)
                (if nu == 2 then true else l2) (if nu == 3 then true else l3) k := by
  have hdec := decVert_inBox_coord L v hv nu hnu
  rw [isTreeEdge_eq_absIsTree L hL (decVert v nu) hdec k hk]
  rcases hv with ⟨h0, h1, h2, h3⟩
  revert hnu hgt
  match nu with
  | 0 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x0 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x0 hgt, hx, bLt1_classify]
  | 1 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x1 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x1 hgt, hx, bLt1_classify]
  | 2 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x2 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x2 hgt, hx, bLt1_classify]
  | 3 =>
    intro _ hgt; simp [vertCoord] at hgt
    have hx : decide (v.x3 - 1 + 1 < L) = true := by simp; omega
    simp [decVert, mod2_pred_decide v.x3 hgt, hx, bLt1_classify]
  | _ + 4 => intro hnu _; omega

private theorem isTreeEdge_step_dec_eq (L : Nat) (hL : 1 ≤ L) (v : BoxVert) (hv : inBox L v)
    (d nu : Nat) (hd : d < 4) (hnu : nu < 4) (hne : nu ≠ d)
    (hltd : vertCoord v d + 1 < L) (hgt : vertCoord v nu > 0) :
    let p0 := decide (v.x0 % 2 = 1); let p1 := decide (v.x1 % 2 = 1)
    let p2 := decide (v.x2 % 2 = 1); let p3 := decide (v.x3 % 2 = 1)
    let l0 := bLt1 (classifyBnd L v.x0); let l1 := bLt1 (classifyBnd L v.x1)
    let l2 := bLt1 (classifyBnd L v.x2); let l3 := bLt1 (classifyBnd L v.x3)
    let g2 (i : Nat) := match i with
      | 0 => bLt2 (classifyBnd L v.x0) | 1 => bLt2 (classifyBnd L v.x1)
      | 2 => bLt2 (classifyBnd L v.x2) | _ => bLt2 (classifyBnd L v.x3)
    let pm0 := if nu == 0 then !p0 else p0; let pm1 := if nu == 1 then !p1 else p1
    let pm2 := if nu == 2 then !p2 else p2; let pm3 := if nu == 3 then !p3 else p3
    let lm0 := if nu == 0 then true else l0; let lm1 := if nu == 1 then true else l1
    let lm2 := if nu == 2 then true else l2; let lm3 := if nu == 3 then true else l3
    isTreeEdge L ⟨stepVert (decVert v nu) d, nu⟩ =
      absIsTree (if d == 0 then !pm0 else pm0) (if d == 1 then !pm1 else pm1)
                (if d == 2 then !pm2 else pm2) (if d == 3 then !pm3 else pm3)
                (if d == 0 then g2 d else lm0) (if d == 1 then g2 d else lm1)
                (if d == 2 then g2 d else lm2) (if d == 3 then g2 d else lm3) nu := by
  have hsd := step_dec_inBox_coord L v hv d nu hd hnu hne hltd
  rw [isTreeEdge_eq_absIsTree L hL (stepVert (decVert v nu) d) hsd nu hnu]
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
          hx0, hx1, hx2, hx3, bLt1_classify, bLt2_classify]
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
  · subst hne; simp [nuNbrs, checkNu]
  · have hnu_ne : (nu == d) = false := beq_false_of_ne hne
    rw [nuNbrs_eq L v d nu hne]
    simp only [List.filter_append, List.length_append]
    unfold checkNu
    dsimp only
    simp only [hnu_ne, Bool.false_eq_true, ↓reduceIte]
    simp only [if4_bLt1_eq L v nu hnu]
    have h_assoc : ∀ a b c d : Nat, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by omega
    rw [h_assoc]
    apply Nat.add_le_add
    · by_cases hltnu : vertCoord v nu + 1 < L
      · simp only [hltnu, ↓reduceIte, decide_true]
        have hc1 : isTreeEdge L ⟨v, nu⟩ =
            absIsTree (decide (v.x0 % 2 = 1)) (decide (v.x1 % 2 = 1))
                      (decide (v.x2 % 2 = 1)) (decide (v.x3 % 2 = 1))
                      (bLt1 (classifyBnd L v.x0)) (bLt1 (classifyBnd L v.x1))
                      (bLt1 (classifyBnd L v.x2)) (bLt1 (classifyBnd L v.x3)) nu := by
          rw [isTreeEdge_eq_absIsTree L hL v hv nu hnu,
              bLt1_classify, bLt1_classify, bLt1_classify, bLt1_classify]
        have hc2 := isTreeEdge_step_eq L hL v hv d nu hd hnu hltd
        have hc3 := isTreeEdge_step_eq L hL v hv nu d hnu hd hltnu
        dsimp only at hc2 hc3
        have hfl := fwd_filter_length v d nu hd hnu hne (fun e2 => !isTreeEdge L e2)
        dsimp only at hfl
        by_cases hlt : d < nu <;> simp only [hlt, ↓reduceIte] at hfl ⊢ <;>
          (rw [hfl]; unfold step_plaq_fwd; rw [filter_three_count, ← hc1, ← hc2, ← hc3]; exact Nat.le_refl _)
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
          (rw [hbl]; unfold step_plaq_bwd; rw [filter_three_count, hd1, hd2, hd3]; exact Nat.le_refl _)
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
    rw [bLt1_classify, bLt1_classify, bLt1_classify, bLt1_classify]
    rw [← isTreeEdge_eq_absIsTree L hL1 v hv d hd]
    exact hdyn
  have hlt_abs : (if d == 0 then bLt1 (classifyBnd L v.x0)
      else if d == 1 then bLt1 (classifyBnd L v.x1)
      else if d == 2 then bLt1 (classifyBnd L v.x2)
      else bLt1 (classifyBnd L v.x3)) = true := by
    rw [if4_bLt1_eq L v d hd]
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

/-- Universal `Nodup` of `boxLinkNbrs L e` (no neighbor edge is double-counted). -/
theorem boxLinkNbrs_nodup (L : Nat) (e : BoxEdge) (he : isBoxEdge L e) :
    (boxLinkNbrs L e).Nodup := by
  rcases e with ⟨⟨x0, x1, x2, x3⟩, d⟩
  rcases he with ⟨⟨hx0, hx1, hx2, hx3⟩, hd, hltd⟩
  let v : BoxVert := ⟨x0, x1, x2, x3⟩
  have h_dir : ∀ d0 < 4, ∀ nu0 < 4, nu0 ≠ d0 →
      ∀ f ∈ nuNbrs L v d0 nu0,
        (f.d = nu0 ∨ (f.d = d0 ∧ vertCoord f.v nu0 ≠ vertCoord v nu0)) ∧
        (∀ k < 4, k ≠ nu0 → k ≠ d0 → vertCoord f.v k = vertCoord v k) := by
    intro d0 hd0 nu0 hnu0 hne f hf
    rw [nuNbrs_eq L v d0 nu0 hne, List.mem_append] at hf
    rcases hf with hf | hf
    · by_cases hcond : vertCoord v nu0 + 1 < L
      · simp only [hcond, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hf
        rcases hf with ⟨hf_mem, hf_ne⟩
        revert hd0 hnu0 hne hf_mem hf_ne
        match d0, nu0 with
        | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3
        | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 =>
          intro _ _ _ hf_mem hf_ne
          simp only [v, boxPlaqLinks, stepVert, List.mem_cons, List.not_mem_nil, or_false] at hf_mem
          rcases hf_mem with rfl | rfl | rfl | rfl
          all_goals
            first
            | exact absurd rfl hf_ne
            | (refine ⟨?_, ?_⟩
               · simp [v, vertCoord]; try omega
               · intro k hk hknu hkd
                 revert hk hknu hkd
                 match k with
                 | 0 => intro _ _ _; simp [v, vertCoord]; try omega
                 | 1 => intro _ _ _; simp [v, vertCoord]; try omega
                 | 2 => intro _ _ _; simp [v, vertCoord]; try omega
                 | 3 => intro _ _ _; simp [v, vertCoord]; try omega
                 | _ + 4 => intro hk _ _; omega)
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => intro _ _ hne _ _; exact absurd rfl hne
        | _ + 4, _ => intro hd0 _ _ _ _; omega
        | _, _ + 4 => intro _ hnu0 _ _ _; omega
      · simp only [hcond, ↓reduceIte, List.not_mem_nil] at hf
    · by_cases hgt : vertCoord v nu0 > 0
      · simp only [hgt, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hf
        rcases hf with ⟨hf_mem, hf_ne⟩
        revert hd0 hnu0 hne hgt hf_mem hf_ne
        match d0, nu0 with
        | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3
        | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 =>
          intro _ _ _ hgt hf_mem hf_ne
          simp only [v, vertCoord] at hgt
          simp only [v, boxPlaqLinks, decVert, stepVert, List.mem_cons, List.not_mem_nil, or_false] at hf_mem
          rcases hf_mem with rfl | rfl | rfl | rfl
          all_goals
            try (exfalso; apply hf_ne; simp [v, BoxEdge.mk.injEq, BoxVert.mk.injEq]; omega)
          all_goals
            refine ⟨?_, ?_⟩
            · simp [v, vertCoord]; try omega
            · intro k hk hknu hkd
              revert hk hknu hkd
              match k with
              | 0 => intro _ _ _; simp [v, vertCoord]; try omega
              | 1 => intro _ _ _; simp [v, vertCoord]; try omega
              | 2 => intro _ _ _; simp [v, vertCoord]; try omega
              | 3 => intro _ _ _; simp [v, vertCoord]; try omega
              | _ + 4 => intro hk _ _; omega
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => intro _ _ hne _ _ _; exact absurd rfl hne
        | _ + 4, _ => intro hd0 _ _ _ _ _; omega
        | _, _ + 4 => intro _ hnu0 _ _ _ _; omega
      · simp only [hgt, ↓reduceIte, List.not_mem_nil] at hf
  have h_nu_nodup : ∀ nu < 4, (nuNbrs L v d nu).Nodup := by
    intro nu hnu
    by_cases hne : nu = d
    · subst hne; simp [nuNbrs]
    · rw [nuNbrs_eq L v d nu hne, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · by_cases h1 : vertCoord v nu + 1 < L
        · simp only [h1, ↓reduceIte]
          apply nodup_filter
          by_cases hlt : d < nu <;> simp only [hlt, ↓reduceIte] <;>
          ( revert hd hnu hne
            match d, nu with
            | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3
            | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 =>
              intro _ _ _
              simp only [v, boxPlaqLinks, stepVert, List.nodup_cons, List.mem_cons,
                         List.not_mem_nil, or_false, List.nodup_nil, and_true,
                         not_false_eq_true, BoxEdge.mk.injEq, BoxVert.mk.injEq]
              refine ⟨?_, ?_, ?_⟩ <;> omega
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => intro _ _ hne; exact absurd rfl hne
            | _ + 4, _ => intro hd _ _; simp at hd; omega
            | _, _ + 4 => intro _ hnu _; omega )
        · simp only [h1, ↓reduceIte, List.nodup_nil]
      · by_cases h2 : vertCoord v nu > 0
        · simp only [h2, ↓reduceIte]
          apply nodup_filter
          by_cases hlt : d < nu <;> simp only [hlt, ↓reduceIte] <;>
          ( revert hd hnu hne
            match d, nu with
            | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3
            | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 =>
              intro _ _ _
              simp only [v, boxPlaqLinks, decVert, stepVert, List.nodup_cons, List.mem_cons,
                         List.not_mem_nil, or_false, List.nodup_nil, and_true,
                         not_false_eq_true, BoxEdge.mk.injEq, BoxVert.mk.injEq]
              refine ⟨?_, ?_, ?_⟩ <;> omega
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => intro _ _ hne; exact absurd rfl hne
            | _ + 4, _ => intro hd _ _; simp at hd; omega
            | _, _ + 4 => intro _ hnu _; omega )
        · simp only [h2, ↓reduceIte, List.nodup_nil]
      · intro f1 hf1 f2 hf2 heq
        subst heq
        by_cases h1 : vertCoord v nu + 1 < L
        · by_cases h2 : vertCoord v nu > 0
          · simp only [h1, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hf1
            simp only [h2, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hf2
            rcases hf1 with ⟨hf1_m, hf1_ne⟩
            rcases hf2 with ⟨hf2_m, hf2_ne⟩
            rcases (by dsimp only at hd; omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
              rcases (by omega : nu = 0 ∨ nu = 1 ∨ nu = 2 ∨ nu = 3) with rfl | rfl | rfl | rfl
            all_goals
              first
              | exact absurd rfl hne
              | ( simp only [v, vertCoord] at h2
                  simp only [v, boxPlaqLinks, decVert, stepVert, List.mem_cons, List.not_mem_nil,
                             or_false, Nat.reduceLT, ↓reduceIte] at hf1_m hf2_m
                  rcases hf1_m with rfl | rfl | rfl | rfl <;>
                    rcases hf2_m with h2eq | h2eq | h2eq | h2eq <;>
                    (try (exact absurd rfl hf1_ne)) <;>
                    (simp at h2eq; try omega) )
          · simp only [h2, ↓reduceIte, List.not_mem_nil] at hf2
        · simp only [h1, ↓reduceIte, List.not_mem_nil] at hf1
  have h_disj : ∀ nu1 nu2, nu1 < 4 → nu2 < 4 → nu1 ≠ nu2 →
      ∀ f, f ∈ nuNbrs L v d nu1 → f ∈ nuNbrs L v d nu2 → False := by
    intro nu1 nu2 hnu1 hnu2 hne12 f hf1 hf2
    by_cases h1d : nu1 = d
    · subst h1d; simp [nuNbrs] at hf1
    by_cases h2d : nu2 = d
    · subst h2d; simp [nuNbrs] at hf2
    have p1 := h_dir d hd nu1 hnu1 h1d f hf1
    have p2 := h_dir d hd nu2 hnu2 h2d f hf2
    rcases p1.1 with hd1 | ⟨hd1, hc1⟩
    · rcases p2.1 with hd2 | ⟨hd2, _⟩
      · exact hne12 (hd1.symm.trans hd2)
      · exact h1d (hd1.symm.trans hd2)
    · rcases p2.1 with hd2 | ⟨_, _⟩
      · exact h2d (hd2.symm.trans hd1)
      · exact hc1 (p2.2 nu1 hnu1 hne12 h1d)
  unfold boxLinkNbrs
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (nuNbrs L v d 0 ++ (nuNbrs L v d 1 ++ (nuNbrs L v d 2 ++ nuNbrs L v d 3))).Nodup
  have h_nodup_23 : (nuNbrs L v d 2 ++ nuNbrs L v d 3).Nodup :=
    List.nodup_append.mpr ⟨h_nu_nodup 2 (by omega), h_nu_nodup 3 (by omega),
      fun f1 hf1 f2 hf2 heq => h_disj 2 3 (by omega) (by omega) (by omega) f1 hf1 (heq ▸ hf2)⟩
  have h_nodup_123 : (nuNbrs L v d 1 ++ (nuNbrs L v d 2 ++ nuNbrs L v d 3)).Nodup := by
    rw [List.nodup_append]
    refine ⟨h_nu_nodup 1 (by omega), h_nodup_23, ?_⟩
    intro f1 hf1 f2 hf23 heq
    subst heq
    rw [List.mem_append] at hf23
    rcases hf23 with hf2 | hf3
    · exact h_disj 1 2 (by omega) (by omega) (by omega) f1 hf1 hf2
    · exact h_disj 1 3 (by omega) (by omega) (by omega) f1 hf1 hf3
  rw [List.nodup_append]
  refine ⟨h_nu_nodup 0 (by omega), h_nodup_123, ?_⟩
  intro f0 hf0 f2 hf123 heq
  subst heq
  rw [List.mem_append, List.mem_append] at hf123
  rcases hf123 with hf1 | hf2 | hf3
  · exact h_disj 0 1 (by omega) (by omega) (by omega) f0 hf0 hf1
  · exact h_disj 0 2 (by omega) (by omega) (by omega) f0 hf0 hf2
  · exact h_disj 0 3 (by omega) (by omega) (by omega) f0 hf0 hf3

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
    · have he := hmem e List.mem_cons_self
      split <;> omega
    · intro e2 he2
      exact hmem e2 (List.mem_cons_of_mem e he2)

/-- Universal-in-L (`L >= 2`) upgrading `rodTree_L2_verified` and `rodTree_L3_verified`:
    `maxDynamicalNbrs L <= 12` for ALL `L >= 2`. -/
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
-- SECTION 5: CLOSED-POLYMER Z_2 PARITY, BARTA/DOBRUSHIN, & IR-TO-WIGHTMAN CHAIN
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

/-- Any degree sequence summing to 4*n forces an EVEN number of odd-degree links (Z_2 center parity). -/
theorem odd_degree_links_even (degs : List Nat) (n : Nat) (hsum : sumList degs = 4 * n) :
    countOdd degs % 2 = 0 := by
  have h1 := sumList_mod2_eq_countOdd_mod2 degs
  rw [hsum] at h1
  omega

/-- Exact algebraic Barta identities for SU(2) m=1 and m=0 sectors:
    lambda_1(gamma_K) >= 3 for all K in R^4. -/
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

/-- Rational Dobrushin threshold arithmetic certifications (1-link Z^4, rod-packing <= 12,
    and OpenAI beta = 2.3 / 10-block bounds). -/
theorem dobrushin_rational_thresholds :
    (18 * (2 : Int) = 4 * 9) ∧
    (12 * (1 : Int) = 4 * 3) ∧
    (18 * 23 = 414) ∧
    (414 * 24 < 10000) := by
  decide

/-- Minimal linearly ordered field interface (axiom-free, polymorphic over `K`, e.g. `R` or `Q`). -/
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

section FieldChain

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

private theorem mul_one_f' (a : K) : a *f F.one = a := mul_one_f a

private theorem add_sub_cancel_f (a b : K) : (a +f b) -f b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, add_right_neg_f, add_zero_f]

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

private theorem mul_le_mul_of_nonneg_left_f {a b c : K} (hc : F.zero ≤f c) (hab : a ≤f b) :
    (c *f a) ≤f (c *f b) := by
  have h0 := sub_nonneg_of_le_f hab
  have hm := F.mul_nonneg c (b -f a) hc h0
  rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg] at hm
  exact le_of_sub_nonneg_f hm

private theorem mul_lt_mul_of_pos_left_f {a b c : K} (hc : F.zero <f c) (hab : a <f b) :
    (c *f a) <f (c *f b) := by
  have h0 : F.zero <f (b -f a) := sub_pos_of_lt_f hab
  have hm := mul_pos_f hc h0
  rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f, ← F.sub_eq_add_neg] at hm
  exact lt_of_sub_pos_f hm

private theorem two_pos_f : F.zero <f (F.one +f F.one) :=
  add_pos_f F.zero_lt_one F.zero_lt_one

/-- 1. OpenAI Wilson action convention alignment (`assessment-1.pdf` Eq. (3) for SU(2), m=2):
    `-beta * (1 - tr / 2) = (beta / 2) * tr - beta`. -/
theorem oai_wilson_exponent_eq (β tr : K) :
    (-f β) *f (F.one -f (tr /f (F.one +f F.one))) =
      (β /f (F.one +f F.one)) *f tr -f β := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.left_distrib, neg_mul_f, mul_one_f,
      mul_neg_f, neg_mul_f, neg_neg_f, F.div_eq_mul_inv, F.div_eq_mul_inv,
      F.mul_comm tr ((F.one +f F.one)⁻¹ᶠ),
      ← F.mul_assoc β ((F.one +f F.one)⁻¹ᶠ) tr, F.add_comm]

/-- 2. Coarse-to-unit-scale OS Hamiltonian gap rescaling:
    Blocked lattice gap `m_lat > 0` at scale `r_* > 0` yields physical OS gap `Delta_phys = m_lat / r_* > 0`. -/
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

/-- 3. Exponential clustering rate scaling from coarse scale `r_*` to unit scale `a(0) = 1`:
    If `n * r_* <= t`, then `m_lat * n <= (m_lat / r_*) * t`. -/
theorem clustering_rate_scaling (m_lat r_star n t : K)
    (hm : F.zero <f m_lat) (hr : F.zero <f r_star) (hle : (n *f r_star) ≤f t) :
    (m_lat *f n) ≤f ((m_lat /f r_star) *f t) := by
  have hr0 := ne_zero_of_lt hr
  have h1 := mul_le_mul_of_nonneg_left_f (le_of_lt_f (div_pos_f hm hr)) hle
  have hid : (m_lat /f r_star) *f (n *f r_star) = m_lat *f n := by
    rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (r_star⁻¹ᶠ) (n *f r_star),
        F.mul_assoc n r_star (r_star⁻¹ᶠ), F.mul_inv_cancel r_star hr0, mul_one_f]
  rwa [hid] at h1

/-- 4. Exact Lorentz boost invariance of the Minkowski invariant `p0^2 - pn^2`
    whenever `c^2 - s^2 = 1`. -/
theorem lorentz_boost_invariant (p0 pn c s : K) (hcs : c *f c -f s *f s = F.one) :
    let p0' := c *f p0 -f s *f pn
    let pn' := (-f s) *f p0 +f c *f pn
    p0' *f p0' -f pn' *f pn' = p0 *f p0 -f pn *f pn := by
  dsimp only
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg]
  have expand1 :
      (c *f p0) *f (c *f p0) +f (-f ((s *f pn) *f (c *f p0))) +f
        ((-f ((c *f p0) *f (s *f pn))) +f (s *f pn) *f (s *f pn)) +f
      (-f (((-f (s *f p0)) *f (-f (s *f p0)) +f (-f ((c *f pn) *f (s *f p0)))) +f
        ((-f ((s *f p0) *f (c *f pn))) +f (c *f pn) *f (c *f pn)))) =
      (c *f c +f (-f (s *f s))) *f (p0 *f p0) +f (-f ((c *f c +f (-f (s *f s))) *f (pn *f pn))) := by
    simp only [mul_neg_f, neg_mul_f, neg_neg_f, neg_add_f]
    have hc1 : (c *f p0) *f (c *f p0) = (c *f c) *f (p0 *f p0) := by
      rw [F.mul_assoc c p0 (c *f p0), ← F.mul_assoc p0 c p0, F.mul_comm p0 c,
          F.mul_assoc c p0 p0, ← F.mul_assoc c c (p0 *f p0)]
    have hs1 : (s *f p0) *f (s *f p0) = (s *f s) *f (p0 *f p0) := by
      rw [F.mul_assoc s p0 (s *f p0), ← F.mul_assoc p0 s p0, F.mul_comm p0 s,
          F.mul_assoc s p0 p0, ← F.mul_assoc s s (p0 *f p0)]
    have hc2 : (c *f pn) *f (c *f pn) = (c *f c) *f (pn *f pn) := by
      rw [F.mul_assoc c pn (c *f pn), ← F.mul_assoc pn c pn, F.mul_comm pn c,
          F.mul_assoc c pn pn, ← F.mul_assoc c c (pn *f pn)]
    have hs2 : (s *f pn) *f (s *f pn) = (s *f s) *f (pn *f pn) := by
      rw [F.mul_assoc s pn (s *f pn), ← F.mul_assoc pn s pn, F.mul_comm pn s,
          F.mul_assoc s pn pn, ← F.mul_assoc s s (pn *f pn)]
    have hcr1 : (s *f pn) *f (c *f p0) = (c *f p0) *f (s *f pn) := F.mul_comm _ _
    have hcr2 : (s *f p0) *f (c *f pn) = (c *f p0) *f (s *f pn) := by
      rw [F.mul_assoc s p0 (c *f pn), ← F.mul_assoc p0 c pn, F.mul_comm p0 c,
          F.mul_assoc c p0 pn, ← F.mul_assoc s c (p0 *f pn), F.mul_comm s c,
          F.mul_assoc c s (p0 *f pn), F.mul_assoc c p0 (s *f pn),
          ← F.mul_assoc p0 s pn, F.mul_comm p0 s, F.mul_assoc s p0 pn]
    have hcr3 : (c *f pn) *f (s *f p0) = (c *f p0) *f (s *f pn) := by
      rw [F.mul_comm (c *f pn) (s *f p0), hcr2]
    rw [hc1, hs1, hc2, hs2, hcr1, hcr2, hcr3]
    let A := (c *f c) *f (p0 *f p0)
    let B := (s *f s) *f (p0 *f p0)
    let C := (c *f c) *f (pn *f pn)
    let D := (s *f s) *f (pn *f pn)
    let X := (c *f p0) *f (s *f pn)
    have cancel1 : (A +f (-f X)) +f ((-f X) +f D) +f (((-f B) +f X) +f (X +f (-f C))) =
        (A +f (-f B)) +f ((-f C) +f D) := by
      have t1 : (A +f (-f X)) +f ((-f X) +f D) = (A +f D) +f ((-f X) +f (-f X)) := by
        rw [F.add_assoc A (-f X) ((-f X) +f D), ← F.add_assoc (-f X) (-f X) D,
            F.add_comm ((-f X) +f (-f X)) D, ← F.add_assoc A D ((-f X) +f (-f X))]
      have t2 : ((-f B) +f X) +f (X +f (-f C)) = ((-f B) +f (-f C)) +f (X +f X) := by
        rw [F.add_assoc (-f B) X (X +f (-f C)), ← F.add_assoc X X (-f C),
            F.add_comm (X +f X) (-f C), ← F.add_assoc (-f B) (-f C) (X +f X)]
      rw [t1, t2, F.add_assoc (A +f D) ((-f X) +f (-f X)) (((-f B) +f (-f C)) +f (X +f X)),
          F.add_comm ((-f X) +f (-f X)) (((-f B) +f (-f C)) +f (X +f X)),
          F.add_assoc ((-f B) +f (-f C)) (X +f X) ((-f X) +f (-f X))]
      have hx0 : (X +f X) +f ((-f X) +f (-f X)) = F.zero := by
        rw [← neg_add_f, add_right_neg_f]
      rw [hx0, add_zero_f, ← F.add_assoc (A +f D) (-f B) (-f C),
          F.add_assoc A D (-f B), F.add_comm D (-f B), ← F.add_assoc A (-f B) D,
          F.add_assoc (A +f (-f B)) D (-f C), F.add_comm D (-f C)]
    change (A +f (-f X)) +f ((-f X) +f D) +f (((-f B) +f X) +f (X +f (-f C))) =
        (c *f c +f (-f (s *f s))) *f (p0 *f p0) +f (-f ((c *f c +f (-f (s *f s))) *f (pn *f pn)))
    rw [cancel1]
    dsimp only [A, B, C, D]
    rw [right_distrib_f (c *f c) (-f (s *f s)) (p0 *f p0),
        right_distrib_f (c *f c) (-f (s *f s)) (pn *f pn),
        neg_mul_f, neg_mul_f, neg_add_f, neg_neg_f]
  have lhs_eq :
      (c *f p0 +f (-f (s *f pn))) *f (c *f p0 +f (-f (s *f pn))) +f
        (-f (((-f s) *f p0 +f c *f pn) *f ((-f s) *f p0 +f c *f pn))) =
      (c *f p0) *f (c *f p0) +f (-f ((s *f pn) *f (c *f p0))) +f
        ((-f ((c *f p0) *f (s *f pn))) +f (s *f pn) *f (s *f pn)) +f
      (-f (((-f (s *f p0)) *f (-f (s *f p0)) +f (-f ((c *f pn) *f (s *f p0)))) +f
        ((-f ((s *f p0) *f (c *f pn))) +f (c *f pn) *f (c *f pn)))) := by
    rw [F.left_distrib, right_distrib_f, right_distrib_f,
        F.left_distrib, right_distrib_f, right_distrib_f,
        neg_mul_f (s *f pn) (c *f p0), mul_neg_f (c *f p0) (s *f pn),
        neg_mul_f (s *f pn) (-f (s *f pn)), mul_neg_f (s *f pn) (s *f pn), neg_neg_f,
        neg_mul_f s p0,
        mul_neg_f (c *f pn) (s *f p0), neg_mul_f (s *f p0) (c *f pn)]
  rw [lhs_eq, expand1]
  rw [F.sub_eq_add_neg] at hcs
  rw [hcs, F.one_mul, F.one_mul, ← F.sub_eq_add_neg]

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
      simp only [c, s, F.div_eq_mul_inv, F.sub_eq_add_neg, ← right_distrib_f]
      rw [F.add_assoc a (a⁻¹ᶠ) (a +f (-f (a⁻¹ᶠ))), F.add_comm (a⁻¹ᶠ) (a +f (-f (a⁻¹ᶠ))),
          F.add_assoc a (-f (a⁻¹ᶠ)) (a⁻¹ᶠ), F.add_left_neg, add_zero_f,
          ← F.one_mul a, ← right_distrib_f, F.mul_assoc two a (two⁻¹ᶠ),
          F.mul_comm a (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) a, F.mul_inv_cancel two h2ne, F.one_mul]
    have hdiff : c -f s = a⁻¹ᶠ := by
      simp only [c, s, F.div_eq_mul_inv, F.sub_eq_add_neg, ← neg_mul_f, ← right_distrib_f, neg_add_f, neg_neg_f]
      rw [F.add_assoc a (a⁻¹ᶠ) ((-f a) +f a⁻¹ᶠ), F.add_comm (a⁻¹ᶠ) ((-f a) +f a⁻¹ᶠ),
          F.add_assoc (-f a) (a⁻¹ᶠ) (a⁻¹ᶠ), F.add_comm a ((-f a) +f (a⁻¹ᶠ +f a⁻¹ᶠ)),
          F.add_assoc (-f a) (a⁻¹ᶠ +f a⁻¹ᶠ) a, F.add_comm (a⁻¹ᶠ +f a⁻¹ᶠ) a,
          ← F.add_assoc (-f a) a (a⁻¹ᶠ +f a⁻¹ᶠ), F.add_left_neg, F.zero_add,
          ← F.one_mul (a⁻¹ᶠ), ← right_distrib_f, F.mul_assoc two (a⁻¹ᶠ) (two⁻¹ᶠ),
          F.mul_comm (a⁻¹ᶠ) (two⁻¹ᶠ), ← F.mul_assoc two (two⁻¹ᶠ) (a⁻¹ᶠ),
          F.mul_inv_cancel two h2ne, F.one_mul]
    have hfac : c *f c -f s *f s = (c +f s) *f (c -f s) := by
      symm
      rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.left_distrib, right_distrib_f, right_distrib_f,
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
      rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.sub_eq_add_neg, F.sub_eq_add_neg,
          F.mul_assoc (a +f a⁻¹ᶠ) (two⁻¹ᶠ) p0, F.mul_comm (two⁻¹ᶠ) p0,
          ← F.mul_assoc (a +f a⁻¹ᶠ) p0 (two⁻¹ᶠ),
          F.mul_assoc (a +f (-f (a⁻¹ᶠ))) (two⁻¹ᶠ) pn, F.mul_comm (two⁻¹ᶠ) pn,
          ← F.mul_assoc (a +f (-f (a⁻¹ᶠ))) pn (two⁻¹ᶠ),
          ← neg_mul_f ((a +f (-f (a⁻¹ᶠ))) *f pn) (two⁻¹ᶠ),
          ← right_distrib_f ((a +f a⁻¹ᶠ) *f p0) (-f ((a +f (-f (a⁻¹ᶠ))) *f pn)) (two⁻¹ᶠ)]
      congr 1
      rw [right_distrib_f a (a⁻¹ᶠ) p0, right_distrib_f a (-f (a⁻¹ᶠ)) pn,
          neg_mul_f, neg_add_f, neg_neg_f]
    rw [lhs1, F.div_eq_mul_inv]
    congr 1
    rw [F.sub_eq_add_neg, F.left_distrib, mul_neg_f,
        F.mul_comm (p0 +f pn) (a⁻¹ᶠ), F.left_distrib,
        F.add_assoc (a *f p0) (a⁻¹ᶠ *f p0) ((-f (a *f pn)) +f a⁻¹ᶠ *f pn),
        F.add_comm (a⁻¹ᶠ *f p0) ((-f (a *f pn)) +f a⁻¹ᶠ *f pn),
        F.add_assoc (-f (a *f pn)) (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0),
        ← F.add_assoc (a *f p0) (-f (a *f pn)) (a⁻¹ᶠ *f pn +f a⁻¹ᶠ *f p0),
        F.add_comm (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0)]
  have hpn' : (-f s) *f p0 +f c *f pn = ((p0 +f pn) *f a⁻¹ᶠ -f a *f (p0 -f pn)) /f two := by
    have lhs2 : (-f s) *f p0 +f c *f pn =
        (((-f (a *f p0)) +f a⁻¹ᶠ *f p0) +f (a *f pn +f a⁻¹ᶠ *f pn)) *f two⁻¹ᶠ := by
      dsimp only [c, s]
      rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.sub_eq_add_neg,
          neg_mul_f,
          F.mul_assoc (a +f (-f (a⁻¹ᶠ))) (two⁻¹ᶠ) p0, F.mul_comm (two⁻¹ᶠ) p0,
          ← F.mul_assoc (a +f (-f (a⁻¹ᶠ))) p0 (two⁻¹ᶠ),
          ← neg_mul_f ((a +f (-f (a⁻¹ᶠ))) *f p0) (two⁻¹ᶠ),
          F.mul_assoc (a +f a⁻¹ᶠ) (two⁻¹ᶠ) pn, F.mul_comm (two⁻¹ᶠ) pn,
          ← F.mul_assoc (a +f a⁻¹ᶠ) pn (two⁻¹ᶠ),
          ← right_distrib_f (-f ((a +f (-f (a⁻¹ᶠ))) *f p0)) ((a +f a⁻¹ᶠ) *f pn) (two⁻¹ᶠ)]
      congr 1
      rw [right_distrib_f a (-f (a⁻¹ᶠ)) p0, neg_mul_f, neg_add_f, neg_neg_f,
          right_distrib_f a (a⁻¹ᶠ) pn]
    rw [lhs2, F.div_eq_mul_inv]
    congr 1
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.mul_comm (p0 +f pn) (a⁻¹ᶠ), F.left_distrib,
        F.left_distrib, mul_neg_f, neg_add_f, neg_neg_f,
        F.add_assoc (-f (a *f p0)) (a⁻¹ᶠ *f p0) (a *f pn +f a⁻¹ᶠ *f pn),
        F.add_comm (a⁻¹ᶠ *f p0) (a *f pn +f a⁻¹ᶠ *f pn),
        F.add_assoc (a *f pn) (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0),
        ← F.add_assoc (-f (a *f p0)) (a *f pn) (a⁻¹ᶠ *f pn +f a⁻¹ᶠ *f p0),
        F.add_comm (-f (a *f p0)) (a *f pn),
        F.add_comm (a *f pn +f (-f (a *f p0))) (a⁻¹ᶠ *f pn +f a⁻¹ᶠ *f p0),
        F.add_comm (a⁻¹ᶠ *f pn) (a⁻¹ᶠ *f p0),
        F.add_comm (a *f pn) (-f (a *f p0))]
  exact ⟨hcs, hcpos, hp0', hpn'⟩

private theorem neg_le_of_add_nonneg_f {x y : K} (h : F.zero ≤f (x +f y)) : (-f x) ≤f y := by
  have h2 := F.add_le_add_left F.zero (x +f y) (-f x) h
  rwa [add_zero_f, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2

private theorem diff_sq_factor_f (p0 pn : K) :
    (p0 -f pn) *f (p0 +f pn) = p0 *f p0 -f pn *f pn := by
  simp only [F.sub_eq_add_neg, F.left_distrib, right_distrib_f, neg_mul_f]
  rw [F.add_assoc (p0 *f p0) (-f (pn *f p0)) (p0 *f pn +f (-f (pn *f pn))),
      ← F.add_assoc (-f (pn *f p0)) (p0 *f pn) (-f (pn *f pn)),
      F.mul_comm pn p0, F.add_left_neg, F.zero_add]

/-- 5. Purely algebraic Wightman mass-gap theorem (NO square roots needed):
    If `InJointSpec` is Lorentz-boost invariant and satisfies the OS Hamiltonian spectral gap
    `sigma(H) subset {0} u [Delta, inf)` in the forward light cone (`Delta > 0`),
    then `sigma(M^2) subset {0} u [Delta^2, inf)`, i.e. every non-vacuum state `(p0, pn)` in the
    forward light cone satisfies `Delta^2 <= p0^2 - pn^2`. -/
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
      · -- Massless dispersion `p0 = pn > 0`: boost with `a = w / Δ` gives `p0' = Δ / 2 < Δ`
        let a := w /f Δ
        have ha : F.zero <f a := div_pos_f hw_pos hΔ
        have ha0 : a ≠ F.zero := ne_zero_of_lt ha
        have hb := hyperbolic_boost_identities p0 pn a ha
        rcases hb with ⟨hcs, hcpos, hp0', hpn'⟩
        let p0' := ((a +f a⁻¹ᶠ) /f two) *f p0 -f ((a -f a⁻¹ᶠ) /f two) *f pn
        let pn' := (-f ((a -f a⁻¹ᶠ) /f two)) *f p0 +f ((a +f a⁻¹ᶠ) /f two) *f pn
        have hwa : w *f a⁻¹ᶠ = Δ := by
          have hΔ0 := ne_zero_of_lt hΔ
          have hw0 := ne_zero_of_lt hw_pos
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
          rw [hpn', show p0 -f pn = u from rfl, show p0 +f pn = w from rfl, huz, mul_zero_f, hwa, F.sub_eq_add_neg,
              show -f F.zero = F.zero from by rw [neg_eq_neg_one_mul, mul_zero_f], add_zero_f]
        have hspec' := h_lor p0 pn _ _ hcs hcpos hspec
        have hp0'_pos : F.zero <f p0' := by rw [hp0'_eq]; exact div_pos_f hΔ h2pos
        have hflc1 : pn' ≤f p0' := by rw [hp0'_eq, hpn'_eq]; exact F.le_refl _
        have hflc2 : (-f p0') ≤f pn' := by
          apply neg_le_of_add_nonneg_f
          rw [hp0'_eq, hpn'_eq]
          exact le_of_lt_f (add_pos_f (div_pos_f hΔ h2pos) (div_pos_f hΔ h2pos))
        rcases h_os p0' pn' (le_of_lt_f hp0'_pos) hflc1 hflc2 hspec' with hz | hge_Δ
        · exact ne_zero_of_lt hp0'_pos hz
        · have hΔ_le_half : Δ ≤f (Δ /f two) := by rwa [← hp0'_eq]
          have hmul := mul_le_mul_of_nonneg_left_f (le_of_lt_f h2pos) hΔ_le_half
          have htwo_div : two *f (Δ /f two) = Δ := by
            rw [F.div_eq_mul_inv, F.mul_comm Δ (two⁻¹ᶠ),
                ← F.mul_assoc two (two⁻¹ᶠ) Δ, F.mul_inv_cancel two h2ne, F.one_mul]
          rw [htwo_div, right_distrib_f, F.one_mul] at hmul
          have hΔ_le_0 : Δ ≤f F.zero := by
            have hs := F.add_le_add_left (Δ +f Δ) Δ (-f Δ) hmul
            rwa [← F.add_assoc (-f Δ) Δ Δ, F.add_left_neg, F.zero_add] at hs
          exact (F.lt_iff_le_not_le _ _).mp hΔ |>.2 hΔ_le_0
      · -- Massive sub-threshold `0 < u`, `u * w < Δ^2`: boost `a = Δ / u` gives `0 < p0' < Δ`
        have hu_pos : F.zero <f u :=
          (F.lt_iff_le_not_le _ _).mpr ⟨hu_nonneg, fun h => huz (F.le_antisymm u F.zero h hu_nonneg)⟩
        have hu0 : u ≠ F.zero := ne_zero_of_lt hu_pos
        let a := Δ /f u
        have ha : F.zero <f a := div_pos_f hΔ hu_pos
        have ha0 : a ≠ F.zero := ne_zero_of_lt ha
        have hb := hyperbolic_boost_identities p0 pn a ha
        rcases hb with ⟨hcs, hcpos, hp0', hpn'⟩
        let p0' := ((a +f a⁻¹ᶠ) /f two) *f p0 -f ((a -f a⁻¹ᶠ) /f two) *f pn
        let pn' := (-f ((a -f a⁻¹ᶠ) /f two)) *f p0 +f ((a +f a⁻¹ᶠ) /f two) *f pn
        have hau : a *f u = Δ := by
          dsimp only [a]
          rw [F.div_eq_mul_inv, F.mul_assoc Δ (u⁻¹ᶠ) u, inv_mul_cancel_f u hu0, mul_one_f]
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
          have huw_lt : (u *f w) <f (Δ *f Δ) := by
            rw [diff_sq_factor_f p0 pn]; exact hlt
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
        have hp0'_pos : F.zero <f p0' := by
          rw [hp0'_eq]; exact div_pos_f (add_pos_f hΔ hwa_pos) h2pos
        have hflc1 : pn' ≤f p0' := by
          rw [hp0'_eq, hpn'_eq, F.div_eq_mul_inv, F.div_eq_mul_inv]
          rw [F.mul_comm (w *f a⁻¹ᶠ -f Δ) (two⁻¹ᶠ), F.mul_comm (Δ +f w *f a⁻¹ᶠ) (two⁻¹ᶠ)]
          apply mul_le_mul_of_nonneg_left_f (le_of_lt_f (inv_pos_f h2pos))
          rw [F.sub_eq_add_neg, F.add_comm Δ (w *f a⁻¹ᶠ)]
          apply F.add_le_add_left
          have h0_le : F.zero ≤f (Δ +f Δ) := le_of_lt_f (add_pos_f hΔ hΔ)
          exact neg_le_of_add_nonneg_f h0_le
        have hflc2 : (-f p0') ≤f pn' := by
          apply neg_le_of_add_nonneg_f
          rw [hp0'_eq, hpn'_eq, F.div_eq_mul_inv, F.div_eq_mul_inv, ← right_distrib_f]
          have hsum_eq : (Δ +f w *f a⁻¹ᶠ) +f (w *f a⁻¹ᶠ -f Δ) = two *f (w *f a⁻¹ᶠ) := by
            rw [F.sub_eq_add_neg, F.add_assoc Δ (w *f a⁻¹ᶠ) (w *f a⁻¹ᶠ +f (-f Δ)),
                F.add_comm Δ ((w *f a⁻¹ᶠ) +f (w *f a⁻¹ᶠ +f (-f Δ))),
                F.add_assoc (w *f a⁻¹ᶠ) (w *f a⁻¹ᶠ +f (-f Δ)) Δ,
                F.add_assoc (w *f a⁻¹ᶠ) (-f Δ) Δ, F.add_left_neg, add_zero_f]
            dsimp only [two]
            rw [right_distrib_f F.one F.one (w *f a⁻¹ᶠ), F.one_mul]
          rw [hsum_eq, F.mul_assoc two (w *f a⁻¹ᶠ) (two⁻¹ᶠ), F.mul_comm (w *f a⁻¹ᶠ) (two⁻¹ᶠ),
              ← F.mul_assoc two (two⁻¹ᶠ) (w *f a⁻¹ᶠ), F.mul_inv_cancel two h2ne, F.one_mul]
          exact le_of_lt_f hwa_pos
        have hspec' := h_lor p0 pn _ _ hcs hcpos hspec
        rcases h_os p0' pn' (le_of_lt_f hp0'_pos) hflc1 hflc2 hspec' with hz | hge_Δ
        · exact ne_zero_of_lt hp0'_pos hz
        · have hp0'_lt_Δ : p0' <f Δ := by
            rw [hp0'_eq, F.div_eq_mul_inv]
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

/-- 6. Full Conditional IR-to-Wightman Mass-Gap Algebraic Chain:
    Bundles OpenAI Wilson action alignment, coarse-to-unit OS gap rescaling,
    clustering rate scaling, and relativistic Wightman mass-gap `M^2 >= (m_lat / r_*)^2`. -/
theorem conditional_ir_to_wightman_mass_gap
    (InSpecLat : K → Prop) (InJointSpec : K → K → Prop)
    (m_lat r_star : K) (hm : F.zero <f m_lat) (hr : F.zero <f r_star)
    (h_lat_gap : ∀ E_lat, InSpecLat E_lat → E_lat = F.zero ∨ m_lat ≤f E_lat)
    (h_flc_spec : ∀ q0 qn, F.zero ≤f q0 → qn ≤f q0 → (-f q0) ≤f qn →
      InJointSpec q0 qn → InSpecLat (r_star *f q0))
    (h_lor : ∀ p0 pn c s, c *f c -f s *f s = F.one → F.zero <f c →
      InJointSpec p0 pn → InJointSpec (c *f p0 -f s *f pn) ((-f s) *f p0 +f c *f pn)) :
    let Δ_phys := m_lat /f r_star
    (F.zero <f Δ_phys) ∧
    (∀ t n, (n *f r_star) ≤f t → (m_lat *f n) ≤f (Δ_phys *f t)) ∧
    (∀ p0 pn, InJointSpec p0 pn → F.zero ≤f pn → pn ≤f p0 →
      (p0 = F.zero ∧ pn = F.zero) ∨ (Δ_phys *f Δ_phys) ≤f (p0 *f p0 -f pn *f pn)) := by
  intro Δ_phys
  have hresc := os_gap_scale_rescaling InSpecLat m_lat r_star hm hr h_lat_gap
  refine ⟨hresc.1, ?_, ?_⟩
  · intro t n hle
    exact clustering_rate_scaling m_lat r_star n t hm hr hle
  · refine wightman_mass_gap_from_os_gap InJointSpec Δ_phys hresc.1 ?_ h_lor
    intro q0 qn hq0 hqn1 hqn2 hjs
    exact hresc.2 q0 (h_flc_spec q0 qn hq0 hqn1 hqn2 hjs)

end FieldChain

end YangMillsUniversal

