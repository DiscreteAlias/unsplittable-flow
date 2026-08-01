/-
Copyright (c) 2026 <NAME>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <NAME>
-/
import UnsplittableFlow.Counterexample

/-!
# C6 — the DGG instance refutes an independently authored rendering

The block between the `BEGIN TRANSCRIPTION` / `END TRANSCRIPTION` markers below is
transcribed verbatim from Jason Hickey's `jyh/dinitz-verify`, file `Challenge.lean`, at
commit `3657ed561021e5c7e2c3c227a25f4921587ca501`. Hashes:

* his `Challenge.lean`:
  `4b39f3767460ffcc6a9bec177959c47639ee4ebb807b6635a7df7cf22a58208c`
* the transcribed block (the lines strictly between the markers):
  `bef43e7edb34ef5736b9fc433c0c89ff615a3200900a168a5064925481e71a78`,
  pinned in `check.py` as `TRANSCRIPTION_SHA256` and re-verified on every run.

`DGGCostConjectureFull` is his literature-faithful rendering of Goemans' cost
conjecture (Traub–Vargas Koch–Zenklusen, arXiv:2308.02651, Conjecture 1.3), written
from the primary source by an author outside this repository, with different auxiliary
definitions and a different data layout. `not_DGGCostConjectureFull_rat` below refutes
it over `ℚ`, at the same seven-vertex instance that refutes the sealed six.

## What this file is evidence of, and what it is not

**This file is not sealed in the sense `Statement.lean` is.** The sealed six were
written from the primary sources and hashed before any proof existed. The statement
transcribed here was written by its author in full knowledge of Rybin's counterexample
— his repository contains his own refutation of it — and it was transcribed here in
full knowledge of both. Its evidential value is *independent authorship*, not
pre-registration: every definition under `DGGCostConjectureFull` (walks as arc lists,
`uload`, indicator-sum conservation, the shape of the conclusion) was chosen by
someone outside this process, so a mis-rendering in the sealed propositions would have
to be reproduced, independently and in a different vocabulary, in his. The pinned hash
attests that the transcription is unmodified; it does not confer priority of the
statement over the proof.

The transcribed block is immutable. If a lemma below will not close against the block
as written, the divergence is the finding and is reported; the block is never edited
to make a proof go through.

## Logical strength, exactly

* His statement carries four hypotheses the sealed six do not have: arc capacities `u`
  with `x ≤ u`, simplicity, looplessness, and acyclicity witnessed by a topological
  rank. Every added hypothesis narrows the admissible counterexample set, so the
  instance clearing all thirteen makes `DGGCostConjectureFull` a harder refutation
  target than the sealed forms, not an easier one.
* His conclusion is existential — the modality of `GoemansCore`, not of
  `GoemansCorePoly`. This theorem says nothing about `PolyTime`.
* His `IsWalk` permits repeated arcs as well as repeated vertices, and his walks are
  bare arc lists. The direction the refutation needs is the reverse containment:
  `exists_walk_of_isWalk` realizes every `IsWalk` arc list as a sealed `Walk`, with no
  simplicity assumed anywhere — which is exactly what C4's `no_good_walks` absorbs. At
  this instance the width difference is vacuous anyway (`dggRank` strictly increases
  along every arc, so nothing repeats: `dgg_isPath`), but the proof does not use that.

## Divergence log (translation layer)

Renderings differ; none is a semantic mismatch at this instance. Each is bridged by a
named lemma below.

1. Demands and terminals are commodity-indexed (`K`, `term : K → W`, `d : K → R`)
   where the sealed statement is vertex-indexed (`T : Finset G.V`, `d : G.V → R`).
   `Function.Injective term` makes the readings interchangeable here. Bridged by
   `embedT` / `idxT` and `Fintype.sum_bijective` reindexing.
2. `dmax` is passed as data, constrained by `∀ k, d k ≤ dmax` and `∃ k, d k = dmax`,
   where the sealed `dmaxOf` is computed (`Finset.sup'`). Instantiated at `15`, which
   equals `dggI.dmaxOf` by `dmaxOf_eq`.
3. Flow conservation is stated as indicator sums over all arcs, in − out at
   non-sources, where the sealed `netOut` is filtered sums, out − in at every vertex.
   Bridged by `conservation_at_nonsource` / `balance_at_source`, derived from the
   sealed `dggX_splittable`.
4. Walks are arc lists checked by `IsWalk` against raw `tail` / `head` maps, where the
   sealed `Walk` is an inductive carrying an endpoint proof at every step. Bridged by
   `isWalk_arcs` (forward) and `exists_walk_of_isWalk` (reverse).
-/

-- Source: `jyh/dinitz-verify` `Challenge.lean` @ `3657ed5` (shas in the header above).
-- ===== BEGIN TRANSCRIPTION =====
namespace DGG

section Walks

variable {W E : Type}

/-- `IsWalk tail head x l y`: the list of arcs `l`, read left to right, is a walk from
vertex `x` to vertex `y`.  Repeated vertices and arcs are permitted. -/
def IsWalk (tail head : E → W) : W → List E → W → Prop
  | x, [], y => x = y
  | x, e :: l, y => tail e = x ∧ IsWalk tail head (head e) l y

end Walks

/-- Load induced on arc `a` by an unsplittable routing `P` with demands `d`:
`flow_P(a) = sum_{k : a in P k} d k`. -/
def uload {R K E : Type} [AddCommMonoid R] [Fintype K] [DecidableEq E]
    (d : K → R) (P : K → List E) (a : E) : R :=
  ∑ k : K, if a ∈ P k then d k else 0

/-- **Goemans' cost conjecture, literature-faithful form.**  Conjecture 1.3 of
arXiv:2308.02651 with nothing elided: the capacity vector `u` is present together with the
source's standing hypothesis `x ≤ u`, and the digraph `G = (W, E)` is required to be
*simple* (no two arcs share both endpoints), *loopless*, and *acyclic* (witnessed by a
topological rank `r`), the source itself noting that `G` may be assumed acyclic.

Each of these four is an **added** hypothesis relative to `DGGCostConjecture`, so this Prop
is weaker -- see `DGGCostConjectureFull_of_DGGCostConjecture`, which proves that
implication in the kernel -- and `not_DGGCostConjectureFull` is correspondingly the
stronger refutation.  It is also weaker than any reading of Conjecture 1.3: no reading of
"directed graph" or of the SSUF instance data is excluded. -/
def DGGCostConjectureFull (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    Prop :=
  ∀ (W E K : Type) [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Fintype K]
    (tail head : E → W) (src : W) (term : K → W) (d : K → R) (dmax : R) (x c u : E → R),
    -- the digraph is simple, loopless and acyclic
    Function.Injective (fun a : E => (tail a, head a)) →
    (∀ a, tail a ≠ head a) →
    (∃ r : W → ℕ, ∀ a, r (tail a) < r (head a)) →
    -- capacities, with the source's standing hypothesis
    (∀ a, x a ≤ u a) →
    -- the terminals are distinct from each other and from the source
    Function.Injective term →
    (∀ k, term k ≠ src) →
    -- demands are positive and `dmax` is the maximum demand
    (∀ k, 0 < d k) →
    (∀ k, d k ≤ dmax) →
    (∃ k, d k = dmax) →
    -- nonnegative costs and a nonnegative flow
    (∀ a, 0 ≤ c a) →
    (∀ a, 0 ≤ x a) →
    -- `x` is a feasible single-source flow for the demands
    (∀ z : W, z ≠ src →
      (∑ a : E, if head a = z then x a else 0) - (∑ a : E, if tail a = z then x a else 0)
        = ∑ k : K, if term k = z then d k else 0) →
    ((∑ a : E, if tail a = src then x a else 0)
        - (∑ a : E, if head a = src then x a else 0) = ∑ k : K, d k) →
    -- conclusion
    ∃ P : K → List E,
      (∀ k, IsWalk tail head src (P k) (term k)) ∧
      (∀ a, uload d P a ≤ x a + dmax) ∧
      (∑ a : E, c a * uload d P a) ≤ ∑ a : E, c a * x a

end DGG
-- ===== END TRANSCRIPTION =====

open DGG

/-! ### Translation layer: `IsWalk` on arc lists ↔ the sealed `Walk`

General over `Multidigraph`; the instance-level statements of the C6 plan are the
special case `G := dggG`. -/

/-- Forward: the arc list of a `Walk` satisfies Hickey's `IsWalk`. -/
theorem isWalk_arcs {G : Multidigraph} {u v : G.V} (p : Walk G u v) :
    IsWalk G.tail G.head u p.arcs v := by
  induction p with
  | nil w => rfl
  | cons a ht hh p ih => exact ⟨ht, hh ▸ ih⟩

/-- Reverse: every arc list satisfying Hickey's `IsWalk` is the arc list of a `Walk`.
This is the direction the refutation consumes — his conclusion yields bare arc lists,
and `no_good_walks` quantifies over `Walk`s. No vertex- or arc-simplicity is assumed
or needed. -/
theorem exists_walk_of_isWalk {G : Multidigraph} (l : List G.A) :
    ∀ x y : G.V, IsWalk G.tail G.head x l y → ∃ p : Walk G x y, p.arcs = l := by
  induction l with
  | nil =>
    intro x y h
    obtain rfl : x = y := h
    exact ⟨Walk.nil x, rfl⟩
  | cons e l ih =>
    intro x y h
    obtain ⟨h1, h2⟩ : _ ∧ _ := h
    obtain ⟨p, hp⟩ := ih (G.head e) y h2
    exact ⟨Walk.cons e h1 rfl p, congrArg (List.cons e) hp⟩

/-! ### The instance in his data layout

His statement takes commodities `K` with `term : K → W` and `d : K → R`; the sealed
instance is vertex-indexed. `dggTerm` / `dggD3` are the commodity-indexed images of
`Tset` / `dggD`, and `embedT` / `idxT` the two directions of the reindexing. -/

/-- The terminals in commodity indexing: `t₁, t₂, t₃` at vertices `4, 5, 6`. -/
abbrev dggTerm : Fin 3 → dggG.V := ![4, 5, 6]

/-- The demands in commodity indexing: `dggD3 k = dggD (dggTerm k)`. -/
abbrev dggD3 : Fin 3 → ℚ := ![15, 10, 15]

theorem dggTerm_mem : ∀ k, dggTerm k ∈ Tset := by decide

/-- Commodity index into the sealed terminal subtype. -/
abbrev embedT (k : Fin 3) : {v : dggG.V // v ∈ Tset} := ⟨dggTerm k, dggTerm_mem k⟩

/-- Terminal subtype into the commodity index; explicit inverse of `embedT`. -/
abbrev idxT (t : {v : dggG.V // v ∈ Tset}) : Fin 3 :=
  if t.val = 4 then 0 else if t.val = 5 then 1 else 2

theorem dggTerm_idxT : ∀ t, dggTerm (idxT t) = t.val := by decide

theorem idxT_embedT : ∀ k, idxT (embedT k) = k := by decide

theorem embedT_bijective : Function.Bijective embedT := by decide

theorem dggD3_embedT : ∀ k, dggD3 k = dggD (embedT k).val := by decide

/-- The C6 plan's translation identity: for any route assignment, his `uload` of the
routes' arc lists equals the sealed-side `flowOf`, arc by arc. Stated for arbitrary
`R : Routes`, so it compares the two load functions, not a particular routing. -/
theorem uload_eq_flowOf (R : Routes) (a : dggG.A) :
    uload dggD3 (fun k => ((R (embedT k)).val).arcs) a = flowOf R a := by
  unfold uload flowOf
  exact Fintype.sum_bijective embedT embedT_bijective _ _
    (fun k => by rw [dggD3_embedT k])

/-! ### His conservation clauses, from the sealed splittable-flow fact

His statement writes conservation as indicator sums, in − out at non-sources; the
sealed `IsSplittableFlow` gives `netOut`, filtered sums, out − in at every vertex.
`Finset.sum_filter` bridges the two shapes, the sign flips, and the residual demand
identity is a decidable fact about the instance data. -/

theorem demand_residual : ∀ z : dggG.V,
    (if z ∈ Tset then -dggD z else 0 : ℚ)
      = -(∑ k : Fin 3, if dggTerm k = z then dggD3 k else 0) := by decide +kernel

theorem conservation_at_nonsource : ∀ z : dggG.V, z ≠ vs →
    (∑ a : dggG.A, if dggG.head a = z then dggX a else 0)
      - (∑ a : dggG.A, if dggG.tail a = z then dggX a else 0)
      = ∑ k : Fin 3, if dggTerm k = z then dggD3 k else 0 := by
  intro z hz
  have h := dggX_splittable.2 z
  rw [netOut_eq, if_neg hz] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hres := demand_residual z
  linarith

theorem total_demand : (∑ t ∈ Tset, dggD t) = ∑ k : Fin 3, dggD3 k := by decide +kernel

theorem balance_at_source :
    (∑ a : dggG.A, if dggG.tail a = vs then dggX a else 0)
      - (∑ a : dggG.A, if dggG.head a = vs then dggX a else 0)
      = ∑ k : Fin 3, dggD3 k := by
  have h := dggX_splittable.2 vs
  rw [netOut_eq, if_pos rfl] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← total_demand]
  exact h

/-! ### The refutation -/

/-- **C6.** Hickey's `DGGCostConjectureFull` — the literature-faithful rendering of
Goemans' cost conjecture that keeps every piece of the source's data: arc capacities
`u` with `x ≤ u`, and a simple, loopless, acyclic digraph — is false over `ℚ`, at the
same instance that refutes the sealed six.

Exactly what is shown: the transcription above, fixed at commit `3657ed5` and pinned
by hash, fails at `W = Fin 7`, `E = Fin 9`, `K = Fin 3` with the DGG data and
`u := x` — capacities equal to the fractional flow, the record's `c(a) = f*(a)`
reading of DGG §3.1. All thirteen hypotheses are discharged at the instance; the
acyclicity witness is C4's `dggRank`. His existential conclusion is then absorbed by
C4's `no_good_walks` through `exists_walk_of_isWalk`: every `IsWalk` arc list from
`vs` is realized by a `Walk`, so a routing family meeting his two bounds would be a
walk assignment meeting both the `x + d_max` load bound and the fractional cost `58`,
which `no_good_walks` excludes. The modality is existential (`GoemansCore` grade);
this theorem says nothing about `PolyTime`. -/
theorem not_DGGCostConjectureFull_rat : ¬ DGGCostConjectureFull ℚ := by
  intro h
  obtain ⟨P, hwalk, hload, hcost⟩ :=
    h dggG.V dggG.A (Fin 3) dggG.tail dggG.head vs dggTerm dggD3 15 dggX dggC dggX
      (by decide)                       -- simple: (tail, head) is injective
      (by decide)                       -- loopless
      ⟨dggRank, dggRank_increasing⟩     -- acyclic: C4's rank witness
      (fun _ => le_rfl)                 -- x ≤ u, with u := x
      (by decide)                       -- terminals pairwise distinct
      (by decide)                       -- terminals differ from the source
      (by decide)                       -- demands positive
      (by decide)                       -- demands at most dmax
      ⟨0, by decide⟩                    -- dmax attained
      (by decide)                       -- costs nonnegative
      (by decide)                       -- flow nonnegative
      conservation_at_nonsource
      balance_at_source
  choose W hW using fun t : {v : dggG.V // v ∈ Tset} =>
    exists_walk_of_isWalk (P (idxT t)) vs t.val (dggTerm_idxT t ▸ hwalk (idxT t))
  have hflow : ∀ a : dggG.A, flowOfWalks W a = uload dggD3 P a := by
    intro a
    have h1 := uload_eq_flowOf (ofWalks W) a
    simp only [ofWalks, hW, idxT_embedT] at h1
    exact (flowOfWalks_eq_flowOf W a).trans h1.symm
  rcases no_good_walks W with ⟨a, ha⟩ | hc
  · rw [hflow a] at ha
    exact absurd (hload a) (not_le.mpr ha)
  · have hle : costOfWalks W ≤ 58 := by
      unfold costOfWalks
      calc (∑ a : dggG.A, dggC a * flowOfWalks W a)
          = ∑ a : dggG.A, dggC a * uload dggD3 P a :=
            Finset.sum_congr rfl fun a _ => by rw [hflow a]
        _ ≤ ∑ a : dggG.A, dggC a * dggX a := hcost
        _ = 58 := cost_x_eq
    exact absurd hle (not_le.mpr hc)

#print axioms not_DGGCostConjectureFull_rat
