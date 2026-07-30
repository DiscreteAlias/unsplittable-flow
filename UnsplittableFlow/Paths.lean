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

SKELETON. Every proof is `sorry`. The purpose of this pass is to get the
*constructions* to elaborate; proofs are discharged afterwards, one at a time.
Attempting both together means debugging a type error and a proof error at once.
-/

open Finset

namespace Walk

/-- Walks are determined by their arc lists.

Not load-bearing: `finsetWalkLength` uses `Finset.image`, which needs only
`DecidableEq`, so no injectivity is required. Kept because it is the fact that
makes the enumeration believably free of double-counting, and because upgrading
`image` to `map` in Phase 2 — needed for cardinality results, and for a Mathlib
PR — will require exactly this. -/
theorem arcs_injective {G : Multidigraph} {u v : G.V} :
    Function.Injective (Walk.arcs : Walk G u v → List G.A) := by
  sorry

end Walk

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
  sorry

theorem mem_finsetWalkLength_iff {G : Multidigraph} {n : ℕ} {u v : G.V}
    {p : Walk G u v} :
    p ∈ G.finsetWalkLength n u v ↔ p.length = n :=
  Set.ext_iff.mp (G.coe_finsetWalkLength_eq n u v) p

/-- The `Finset` of walks from `u` to `v` of length less than `n`.
Mirrors `SimpleGraph.finsetWalkLengthLT`. -/
def finsetWalkLengthLT (G : Multidigraph) (n : ℕ) (u v : G.V) : Finset (Walk G u v) :=
  (Finset.range n).disjiUnion (fun l => G.finsetWalkLength l u v) (by sorry)

theorem coe_finsetWalkLengthLT_eq (G : Multidigraph) (n : ℕ) (u v : G.V) :
    (G.finsetWalkLengthLT n u v : Set (Walk G u v)) = {p : Walk G u v | p.length < n} := by
  sorry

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
def Path (G : Multidigraph) (u v : G.V) : Type :=
  {p : Walk G u v // p.IsPath}

instance instFintypePath (G : Multidigraph) (u v : G.V) : Fintype (G.Path u v) where
  elems := (univ (α := {p : Walk G u v | p.IsPath ∧ p.length < Fintype.card G.V})).map
    ⟨fun p => ⟨p.val, p.prop.left⟩, by sorry⟩
  complete := by sorry

/-- The `Finset` of all vertex-simple paths from `u` to `v`. This is what the
counterexample needs: it makes "these are the only two `s`–`t` paths" a
`decide`-able claim. -/
def finsetPaths (G : Multidigraph) (u v : G.V) : Finset (G.Path u v) := univ

end Multidigraph
