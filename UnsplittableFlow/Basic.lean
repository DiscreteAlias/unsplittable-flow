/-
Copyright (c) 2026 <NAME>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <NAME>
-/
import UnsplittableFlow.Statement

/-!
# Reusable additions to the sealed SS-002 statement


  ## Phase 1 principle: zero delta from the seal

  This file `import`s `Statement.lean` and adds only NEW declarations. It
  redeclares nothing. Consequence: `Bridge.lean` is unnecessary — two separate
  `structure` declarations are never the same type in Lean, so a redeclared
  `Multidigraph` would need a conversion plus every lemma transported across it.
  Importing instead makes that gap zero.

  Universe generalisation (`Type` → `Type*`) and the port onto `Quiver.{v+1}` are
  Phase 2. Both are mergeability concerns, not correctness ones, and nothing the
  gate needs depends on either.

  ## Order/ring mixin

  The sealed definitions assume `[CommRing R] [LinearOrder R]` and need no more:
  `arcFlow` and `netOut` are ring operations, `dmax` needs `sup'`,
  `IsSplittableFlow` needs only `≤`. `IsOrderedRing` is required by PROOFS, so it
  appears as a hypothesis on lemmas rather than on definitions. That is both the
  Mathlib convention and the zero-delta choice.

  ## Status

  DRAFT — not yet compiled. Names marked `-- CHECK` are ones to verify against
  Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c` before trusting.
-/

open Finset

namespace Walk

variable {G : Multidigraph}

/-! ### Length

  `Statement.lean` defines `arcs` and `support` but no length. Needed for
  `Paths.lean`, where enumeration is by induction on length.
-/

/-- The number of arcs in a walk. -/
def length : {u v : G.V} → Walk G u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ p => p.length + 1

@[simp] theorem length_nil (v : G.V) : (Walk.nil (G := G) v).length = 0 := rfl

@[simp] theorem length_cons {u v w : G.V} (a : G.A) (ht : G.tail a = u)
    (hh : G.head a = v) (p : Walk G v w) :
    (Walk.cons a ht hh p).length = p.length + 1 := rfl

@[simp] theorem length_arcs {u v : G.V} (p : Walk G u v) :
    p.arcs.length = p.length := by
  induction p with
  | nil => rfl
  | cons a ht hh p ih => simp [arcs, length, ih]

@[simp] theorem length_support {u v : G.V} (p : Walk G u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons a ht hh p ih => simp [support, length, ih]

/-- A walk of length zero cannot leave its starting vertex. -/
theorem eq_of_length_eq_zero {u v : G.V} {p : Walk G u v} (h : p.length = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons a ht hh p => simp [length] at h

/-- On a single vertex, the walks of length zero are exactly `nil`. Mirrors
    `SimpleGraph.Walk.length_eq_zero_iff`; needed for the `n = 0` case of
    `coe_finsetWalkLength_eq` in `Paths.lean`. -/
theorem length_eq_zero_iff {u : G.V} {p : Walk G u u} :
    p.length = 0 ↔ p = Walk.nil u := by
  constructor
  · intro h
    cases p with
    | nil => rfl
    | cons a ht hh p => simp [length] at h
  · rintro rfl; rfl

/-! ### Vertex-simplicity as a named predicate

  The seal carries this condition inline, as `UnsplittableFlow.isPath`. Naming it
  is additive and lets `Paths.lean` filter on it the way
  `SimpleGraph.Walk.Counting` filters on `IsPath`.
-/

/-- Vertex-simple: no repeated vertices. Exactly the condition
    `UnsplittableFlow.isPath` carries inline. -/
def IsPath {u v : G.V} (p : Walk G u v) : Prop := p.support.Nodup

instance decidableIsPath {u v : G.V} (p : Walk G u v) : Decidable p.IsPath := by
  unfold IsPath; infer_instance

theorem isPath_iff_support_nodup {u v : G.V} (p : Walk G u v) :
    p.IsPath ↔ p.support.Nodup := Iff.rfl

/-- A vertex-simple walk has length less than the number of vertices.
    Mirrors `SimpleGraph.Walk.IsPath.length_lt` (`SimpleGraph/Paths.lean:405`),
    and is what makes the unbounded `Fintype` instance possible in `Paths.lean`. -/
theorem IsPath.length_lt {u v : G.V} {p : Walk G u v} (hp : p.IsPath) :
    p.length < Fintype.card G.V := by
  have h : p.support.length ≤ Fintype.card G.V :=
    hp.length_le_card                      -- CHECK: List.Nodup.length_le_card
  rw [length_support] at h
  omega

/-! ### Rank functions

  A rank function that strictly increases along every arc forces walks to be
  vertex-simple: ranks strictly increase along a walk, so no vertex can occur
  twice. On an instance carrying such a rank, the FORCED reading
  "path = vertex-simple" (`ambiguities.md` A10) is immaterial: walks and
  vertex-simple paths coincide, so quantifying over either yields the same
  routings. General over `Multidigraph`; `Counterexample.lean` provides the
  rank for the DGG instance.
-/

/-- If `r` strictly increases along every arc, then every vertex on a walk has
    rank at least that of the walk's start. -/
theorem rank_le_of_mem_support (r : G.V → ℕ) (hr : ∀ a, r (G.tail a) < r (G.head a))
    {u v : G.V} (p : Walk G u v) {x : G.V} (hx : x ∈ p.support) : r u ≤ r x := by
  induction p with
  | nil w =>
    simp only [support, List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | cons a ht hh p ih =>
    subst ht; subst hh
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact (hr a).le.trans (ih hx')

/-- If `r` strictly increases along every arc, every walk is vertex-simple:
    a repeated vertex would force the rank back down to an earlier value. -/
theorem isPath_of_rank (r : G.V → ℕ) (hr : ∀ a, r (G.tail a) < r (G.head a))
    {u v : G.V} (p : Walk G u v) : p.IsPath := by
  induction p with
  | nil w => simp [IsPath, support]
  | cons a ht hh p ih =>
    subst ht; subst hh
    simp only [IsPath, support, List.nodup_cons]
    exact ⟨fun hmem => absurd (rank_le_of_mem_support r hr p hmem)
      (not_le.mpr (hr a)), ih⟩

/-! ### Decidable equality

  Required before any `Finset (Walk G u v)` can exist, so `Paths.lean` is blocked
  on this. `Walk` is an indexed inductive whose `cons` carries two proof fields;
  those are proof-irrelevant, so equality should reduce to equality of the arc and
  the tail. `deriving DecidableEq` frequently fails on indexed families, so if the
  instance below does not go through, this is the first real obstacle in Stage B
  and should be attacked directly rather than worked around.
-/

-- CHECK: try `deriving DecidableEq` on the `Walk` declaration first (which is a
-- change to the SEAL and therefore NOT permitted); failing that, construct the
-- instance here by recursion on both walks.

end Walk

/-! ## Arc-flow rewriting

  `arcFlow` is a sum over the terminal subtype with an `if` inside. For computing
  on a concrete instance, a sum over a filtered `Finset` of terminals is easier to
  discharge. Both forms are useful; this gives the bridge between them.
-/

section ArcFlow

variable {R : Type} [CommRing R] {G : Multidigraph} {s : G.V} {T : Finset G.V}

theorem arcFlow_eq_sum_filter (d : G.V → R) (P : UnsplittableFlow G s T)
    (a : G.A) :
    arcFlow d P a =
      ∑ t ∈ Finset.univ.filter (fun t : {v : G.V // v ∈ T} => a ∈ (P.route t).arcs),
        d t.val := by
  rw [arcFlow, Finset.sum_filter]     -- CHECK: direction of Finset.sum_filter

end ArcFlow

/-! ## Net outflow

  Unfolding lemmas. `netOut` is stated with `Finset.univ.filter`; on a concrete
  instance the useful form is a sum over all arcs of a signed indicator, which
  `decide` and `norm_num` handle better.
-/

section NetOut

variable {R : Type} [CommRing R] [LinearOrder R] {G : Multidigraph}

omit [LinearOrder R] in
theorem netOut_eq (x : G.A → R) (v : G.V) :
    netOut G x v =
      (∑ a ∈ Finset.univ.filter (fun a => G.tail a = v), x a) -
      (∑ a ∈ Finset.univ.filter (fun a => G.head a = v), x a) := rfl

end NetOut

/-! ## Decidable equality on walks

  Required before any `Finset (Walk G u v)` exists, so `Paths.lean` is blocked on
  it. Attempted by retroactive `deriving`, which needs no change to the sealed
  declaration.
-/

deriving instance DecidableEq for Walk
