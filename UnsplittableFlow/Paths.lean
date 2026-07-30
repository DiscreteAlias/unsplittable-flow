/-
Copyright (c) 2026 <NAME>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <NAME>
-/
import UnsplittableFlow.Basic

/-!
# Enumeration of walks and vertex-simple paths in a finite multidigraph

Ported from `Mathlib.Combinatorics.SimpleGraph.Walk.Counting`, which does the
same for `SimpleGraph`. Two differences from the original:

* `SimpleGraph` carries `LocallyFinite` hypotheses throughout, because neighbour
  sets need not be finite. `Multidigraph` bundles `Fintype A`, so local
  finiteness is free — the arcs out of `v` are `univ.filter (tail · = v)` — and
  those hypotheses disappear.
* `Walk.cons` carries two propositional fields (`tail a = u`, `head a = v`)
  where `SimpleGraph.Walk.cons` carries an `Adj` proof. Keeping `tail a = u` in
  scope inside the `biUnion` requires `Finset.attach`, which is the only real
  structural divergence.

## Status

Complete: every declaration is proved. One divergence from the original remains:
`finsetWalkLength` uses `Finset.image` where Mathlib uses `Finset.map`, trading the
cardinality-preserving embedding for a `DecidableEq` requirement. Upgrading to
`Finset.map` — needed for cardinality results and a Mathlib PR — is Phase 2 and
requires `Walk.arcs_injective` (walks are determined by their arc lists).
-/

open Finset

/- Phase 2 prerequisite (not needed now): `Walk.arcs_injective` — walks are determined
by their arc lists. Required to upgrade `Finset.image` to `Finset.map` in
`finsetWalkLength`, which cardinality results and a Mathlib PR will need.
`finsetWalkLength` uses `Finset.image`, so no injectivity is required here. -/

namespace Multidigraph

/-! ### The `Finset` of walks of a given length -/

/-- The `Finset` of walks from `u` to `v` of length exactly `n`.

Mirrors `SimpleGraph.finsetWalkLength`. At `n + 1` the recursion ranges over
arcs leaving `u`; `attach` keeps the membership proof, from which
`tail a = u` is recovered. -/
def finsetWalkLength (G : Multidigraph) : (n : ℕ) → (u v : G.V) → Finset (Walk G u v)
  | 0, u, v => if h : u = v then {h ▸ Walk.nil u} else ∅
  | n + 1, u, v =>
      (univ.filter (fun a : G.A => G.tail a = u)).attach.biUnion fun a =>
        (finsetWalkLength G n (G.head a.val) v).image
          (fun p => Walk.cons a.val (by exact (Finset.mem_filter.mp a.prop).2) rfl p)

theorem coe_finsetWalkLength_eq (G : Multidigraph) (n : ℕ) (u v : G.V) :
    (G.finsetWalkLength n u v : Set (Walk G u v)) = {p : Walk G u v | p.length = n} := by
  induction n generalizing u v with
  | zero =>
    ext p
    by_cases h : u = v
    · subst h
      simp [finsetWalkLength, Walk.length_eq_zero_iff]
    · simp only [finsetWalkLength, dif_neg h, coe_empty, Set.mem_empty_iff_false,
        Set.mem_setOf_eq, false_iff]
      exact fun hp => h (Walk.eq_of_length_eq_zero hp)
  | succ n ih =>
    have hmem : ∀ (w) (p : Walk G w v), p ∈ G.finsetWalkLength n w v ↔ p.length = n :=
      fun w p => Set.ext_iff.mp (ih w v) p
    ext q
    simp only [Finset.mem_coe, finsetWalkLength, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_image, Set.mem_setOf_eq, Subtype.exists]
    constructor
    · rintro ⟨a, ha, p, hp, rfl⟩
      simp [(hmem _ p).mp hp]
    · intro hq
      cases q with
      | nil => simp at hq
      | cons a ht hh p =>
        subst hh
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hq
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, p, (hmem _ p).mpr hq, rfl⟩

theorem mem_finsetWalkLength_iff {G : Multidigraph} {n : ℕ} {u v : G.V}
    {p : Walk G u v} :
    p ∈ G.finsetWalkLength n u v ↔ p.length = n :=
  Set.ext_iff.mp (G.coe_finsetWalkLength_eq n u v) p

/-- The `Finset` of walks from `u` to `v` of length less than `n`.
Mirrors `SimpleGraph.finsetWalkLengthLT`. -/
def finsetWalkLengthLT (G : Multidigraph) (n : ℕ) (u v : G.V) : Finset (Walk G u v) :=
  (Finset.range n).disjiUnion (fun l => G.finsetWalkLength l u v)
    (fun l _ l' _ hne _ hsl hsl' p hp =>
      have hl : p.length = l := mem_finsetWalkLength_iff.mp (hsl hp)
      have hl' : p.length = l' := mem_finsetWalkLength_iff.mp (hsl' hp)
      False.elim <| hne <| hl.symm.trans hl')

theorem coe_finsetWalkLengthLT_eq (G : Multidigraph) (n : ℕ) (u v : G.V) :
    (G.finsetWalkLengthLT n u v : Set (Walk G u v)) = {p : Walk G u v | p.length < n} := by
  ext p
  simp [finsetWalkLengthLT, mem_finsetWalkLength_iff]

theorem mem_finsetWalkLengthLT_iff {G : Multidigraph} {n : ℕ} {u v : G.V}
    {p : Walk G u v} :
    p ∈ G.finsetWalkLengthLT n u v ↔ p.length < n :=
  Set.ext_iff.mp (G.coe_finsetWalkLengthLT_eq n u v) p

/-! ### `Fintype` instances

Each is `Fintype.ofFinset` plus the corresponding `coe_..._eq`, exactly as in the
`SimpleGraph` original. Once the two `coe` lemmas above are proved, these should
follow with no further work.
-/

instance fintypeSetWalkLength (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v | p.length = n} :=
  Fintype.ofFinset (G.finsetWalkLength n u v) fun p => by
    rw [← Finset.mem_coe, coe_finsetWalkLength_eq]

instance fintypeSubtypeWalkLength (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v // p.length = n} :=
  inferInstanceAs <| Fintype {p : Walk G u v | p.length = n}

instance fintypeSetWalkLengthLT (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v | p.length < n} :=
  Fintype.ofFinset (G.finsetWalkLengthLT n u v) fun p => by
    rw [← Finset.mem_coe, coe_finsetWalkLengthLT_eq]

instance fintypeSubtypeWalkLengthLT (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v // p.length < n} :=
  inferInstanceAs <| Fintype {p : Walk G u v | p.length < n}

instance fintypeSetPathLength (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v | p.IsPath ∧ p.length = n} :=
  Fintype.ofFinset {w ∈ G.finsetWalkLength n u v | w.IsPath} <| by
    simp [mem_finsetWalkLength_iff, and_comm]

instance fintypeSubtypePathLength (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v // p.IsPath ∧ p.length = n} :=
  inferInstanceAs <| Fintype {p : Walk G u v | p.IsPath ∧ p.length = n}

instance fintypeSetPathLengthLT (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v | p.IsPath ∧ p.length < n} :=
  Fintype.ofFinset {w ∈ G.finsetWalkLengthLT n u v | w.IsPath} <| by
    simp [mem_finsetWalkLengthLT_iff, and_comm]

instance fintypeSubtypePathLengthLT (G : Multidigraph) (u v : G.V) (n : ℕ) :
    Fintype {p : Walk G u v // p.IsPath ∧ p.length < n} :=
  inferInstanceAs <| Fintype {p : Walk G u v | p.IsPath ∧ p.length < n}

/-! ### All vertex-simple paths

The payoff. `Walk.IsPath.length_lt` (in `Basic.lean`) bounds any vertex-simple walk
by `card G.V`, which turns the length-bounded instance above into an unbounded
one. Mirrors `SimpleGraph.Path.instFintype`.
-/

/-- Vertex-simple paths from `u` to `v`, as a type. -/
abbrev Path (G : Multidigraph) (u v : G.V) : Type :=
  {p : Walk G u v // p.IsPath}

instance instFintypePath (G : Multidigraph) (u v : G.V) : Fintype (G.Path u v) where
  elems := (univ (α := {p : Walk G u v | p.IsPath ∧ p.length < Fintype.card G.V})).map
    ⟨fun p => ⟨p.val, p.prop.left⟩, fun _ _ h => SetCoe.ext <| Subtype.mk.injEq .. ▸ h⟩
  complete p := Finset.mem_map.mpr ⟨⟨p.val, ⟨p.prop, p.prop.length_lt⟩⟩, ⟨mem_univ _, rfl⟩⟩

/-- The `Finset` of all vertex-simple paths from `u` to `v`. This is what the
counterexample needs: it makes "these are the only two `s`–`t` paths" a
`decide`-able claim. -/
def finsetPaths (G : Multidigraph) (u v : G.V) : Finset (G.Path u v) := univ

end Multidigraph
