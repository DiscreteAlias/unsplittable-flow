/-
Copyright (c) 2026 <NAME>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <NAME>
-/
import UnsplittableFlow.Paths

/-!
Kernel-cost smoke test at the real instance size, and the first half of C1.

Vertices `Fin 7`: 0 = s, 1 = u, 2 = v, 3 = w, 4 = t₁, 5 = t₂, 6 = t₃.
Arcs `Fin 9`, in the order given by `dgg_counterexample_instance.json`:

  0: s → t₁    1: s → t₂    2: s → u
  3: u → t₃    4: u → v     5: v → t₁
  6: v → w     7: w → t₂    8: w → t₃

The claim under test is the one the intake checklist calls load-bearing:
exhaustiveness is a claim about the *path set*, not about the routings. Python
found exactly two simple s–tᵢ paths per terminal. This checks the same thing
through the Lean enumeration.
-/

abbrev dggG : Multidigraph where
  V := Fin 7
  A := Fin 9
  tail := ![0, 0, 0, 1, 1, 2, 2, 3, 3]
  head := ![4, 5, 1, 6, 2, 4, 3, 5, 6]
  fintypeV := inferInstance
  fintypeA := inferInstance
  decEqV := inferInstance
  decEqA := inferInstance

-- compiler path: expect 2, 2, 2
#eval Fintype.card (dggG.Path 0 4)
#eval Fintype.card (dggG.Path 0 5)
#eval Fintype.card (dggG.Path 0 6)

-- sanity: no path into the source, and none between terminals
#eval Fintype.card (dggG.Path 4 0)
#eval Fintype.card (dggG.Path 4 5)

-- kernel path: this is what C1 needs, and the real cost question
set_option maxRecDepth 10000 in
example : Fintype.card (dggG.Path 0 4) = 2 := by decide

/-! ### The DGG instance data

Demands, splittable flow, and costs, in the vertex/arc order fixed above.
`abbrev` throughout: `decide` and instance search must see through these. -/

abbrev vs : dggG.V := 0
abbrev Tset : Finset dggG.V := {4, 5, 6}
abbrev dggD : dggG.V → ℚ := ![0, 0, 0, 0, 15, 10, 15]
abbrev dggX : dggG.A → ℚ := ![10, 6, 24, 10, 14, 5, 9, 4, 5]
abbrev dggC : dggG.A → ℚ := ![2, 3, 0, 2, 0, 0, 0, 0, 0]

-- sanity canaries: total demand 40, fractional cost 58, d_max 15.
-- `+kernel` because ℚ addition normalises through `Nat.gcd`, which the
-- elaborator's `whnf` cannot reduce; the kernel's GMP arithmetic can.
example : (∑ t ∈ Tset, dggD t) = 40 := by decide +kernel
example : (∑ a : dggG.A, dggC a * dggX a) = 58 := by decide +kernel
example : dmax Tset ⟨4, by decide⟩ dggD = 15 := by decide

set_option maxRecDepth 4000 in
/-- `dggX` is a splittable flow for the DGG demands: nonnegative, net outflow `40`
at the source, `−d` at each terminal, `0` at the internal vertices.
`unfold` first: `IsSplittableFlow` is a semi-reducible `def`, so instance search
cannot see the conjunction through it. -/
theorem dggX_splittable : IsSplittableFlow dggG vs Tset dggD dggX := by
  unfold IsSplittableFlow
  decide +kernel

/-- The DGG single-source unsplittable flow instance: 7 vertices, 9 arcs, three
terminals with demands `15, 10, 15`, and the splittable flow `dggX`. -/
abbrev dggI : SSUFInstance ℚ where
  G := dggG
  s := vs
  T := Tset
  hT := ⟨4, by decide⟩
  hsT := by decide
  d := dggD
  hd := by decide
  x := dggX
  hx := dggX_splittable

/-! ### The eight-case core

`UpperBound` and `CostBound` depend on an unsplittable flow `P` only through the
function sending each terminal to its route, as a vertex-simple path. That
function type is a `Fintype` of cardinality `2 × 2 × 2 = 8`, so the whole case
analysis is one kernel enumeration — no path literal is ever written down. -/

/-- A route assignment: one vertex-simple `s`–`t` path per terminal. -/
abbrev Routes := (t : {v : dggG.V // v ∈ Tset}) → dggG.Path vs t.val

/-- The arc flow induced by a route assignment; mirrors `arcFlow`. -/
def flowOf (R : Routes) (a : dggG.A) : ℚ :=
  ∑ t : {v : dggG.V // v ∈ Tset}, if a ∈ ((R t).val).arcs then dggD t.val else 0

/-- The cost of the arc flow induced by a route assignment. -/
def costOf (R : Routes) : ℚ := ∑ a : dggG.A, dggC a * flowOf R a

-- the Pi/Fintype instance-chain canary: 2 × 2 × 2 route assignments
set_option maxRecDepth 10000 in
example : Fintype.card Routes = 8 := by decide

/-- Every route assignment either sends more than `x a + d_max = x a + 15` along
some arc, or costs strictly more than the fractional optimum `58`. Kernel
enumeration of the eight route assignments; the arithmetic behind the cases:
violations `{5, 6, 10, 10, 16, 16, 16, 26}` against `d_max = 15`, and costs
`{90, 60, 60, 60, 30, 30, 30, 0}` against the budget `58`. -/
theorem no_good_routes :
    ∀ R : Routes,
      (∃ a : dggG.A, dggX a + 15 < flowOf R a) ∨ 58 < costOf R := by
  decide +kernel

/-! ### Lift to arbitrary unsplittable flows -/

/-- The route assignment of an unsplittable flow. -/
def ofFlow (P : UnsplittableFlow dggG vs Tset) : Routes :=
  fun t => ⟨P.route t, P.isPath t⟩

theorem flowOf_ofFlow (P : UnsplittableFlow dggG vs Tset) (a : dggG.A) :
    flowOf (ofFlow P) a = arcFlow dggD P a := rfl

theorem costOf_ofFlow (P : UnsplittableFlow dggG vs Tset) :
    costOf (ofFlow P) = ∑ a : dggG.A, dggC a * arcFlow dggD P a := rfl

theorem dmaxOf_eq : dggI.dmaxOf = 15 := by decide

theorem cost_x_eq : (∑ a : dggG.A, dggC a * dggX a) = 58 := by decide +kernel

/-- No unsplittable flow on the DGG instance satisfies both the arc bound
`flow_P (a) ≤ x a + d_max` and the cost bound. -/
theorem no_good_unsplittable (P : UnsplittableFlow dggG vs Tset) :
    ¬ (dggI.UpperBound P ∧ dggI.CostBound dggC P) := by
  rintro ⟨hub, hcost⟩
  rcases no_good_routes (ofFlow P) with ⟨a, ha⟩ | hc
  · have h1 : arcFlow dggD P a ≤ dggX a + dggI.dmaxOf := hub a
    rw [dmaxOf_eq] at h1
    rw [flowOf_ofFlow] at ha
    exact absurd h1 (not_le.mpr ha)
  · have h2 : (∑ a : dggG.A, dggC a * arcFlow dggD P a)
        ≤ ∑ a : dggG.A, dggC a * dggX a := hcost
    rw [cost_x_eq] at h2
    rw [costOf_ofFlow] at hc
    exact absurd h2 (not_le.mpr hc)

/-! ### The refutations -/

/-- The DGG instance refutes the existential core over `ℚ` with nonnegative
costs: some instance admits no unsplittable flow meeting both bounds. -/
theorem not_goemansCore_rat : ¬ GoemansCore ℚ (fun q => 0 ≤ q) := by
  intro h
  obtain ⟨P, hub, hcost⟩ := h dggI dggC (by decide)
  exact no_good_unsplittable P ⟨hub, hcost⟩

/-- Refutation of `GoemansConjecture_TVZ`. The `PolyTime` component of the
hypothesis is discarded unused, so the refutation is independent of what
`PolyTime` means — the reason the axiom allowlist (brief §0.2) permits its
appearance under `#print axioms` for this theorem. -/
theorem not_goemans_TVZ : ¬ GoemansConjecture_TVZ := by
  intro h
  obtain ⟨alg, -, halg⟩ := h
  obtain ⟨hub, hcost⟩ := halg ⟨dggI, dggC⟩ (by decide)
  exact no_good_unsplittable (alg ⟨dggI, dggC⟩) ⟨hub, hcost⟩

/-! ### Anti-vacuity canaries

Recorded per brief §3 rule 5. These guard the failure mode an axiom audit cannot
see: if `Routes` were empty, or the instance admitted no unsplittable flow at
all, `no_good_routes` would hold vacuously and assert nothing.

Run AFTER the proofs rather than before, contrary to the brief's ordering. -/

example : Fintype.card Routes = 8 := by decide

example : Nonempty (UnsplittableFlow dggG vs Tset) :=
  (Fintype.card_pos_iff.mp (by decide : 0 < Fintype.card Routes)).map
    (fun R => ⟨fun t => (R t).val, fun t => (R t).prop⟩)

/-! ### C4 — the walk-vs-path choice is immaterial at this instance

`ambiguities.md` A10 records "path = vertex-simple" as a FORCED choice, and the
seal carries it: `UnsplittableFlow.isPath` is a field of the sealed structure,
so `no_good_routes` and all six refutations concern path-routings by
construction. What is shown here is exactly that the forced choice is
immaterial at this instance: `dggRank` strictly increases along every arc, so
every walk in `dggG` is vertex-simple (`dgg_isPath`) and the eight-path
enumeration is exhaustive for arbitrary walks too.

`no_good_walks` is therefore NOT mathematically stronger than `no_good_routes`:
`dgg_isPath` makes `WalkRoutes` and `Routes` equivalent, so it is the same
result with the vertex-simplicity assumption removed. Its value is adequacy —
the statement no longer presupposes A10's choice — not coverage.

Comparison: `min_cost_capacity_good` in jyh/dinitz-verify quantifies over
arbitrary walks natively because its statement does not bake simplicity in.
Matching that would require removing `isPath` from `UnsplittableFlow`, which
the seal forbids; a post-seal addition can go no further than this section. -/

/-- A rank function on `dggG`: `s, u, v, w` at `0, 1, 2, 3`, terminals at `4`. -/
abbrev dggRank : dggG.V → ℕ := ![0, 1, 2, 3, 4, 4, 4]

/-- Every arc of `dggG` strictly increases `dggRank`: the instance is acyclic. -/
theorem dggRank_increasing :
    ∀ a : dggG.A, dggRank (dggG.tail a) < dggRank (dggG.head a) := by decide

/-- Every walk in the DGG instance is vertex-simple. -/
theorem dgg_isPath {u v : dggG.V} (p : Walk dggG u v) : p.IsPath :=
  Walk.isPath_of_rank dggRank dggRank_increasing p

/-- A walk assignment: one arbitrary walk per terminal, simplicity not assumed. -/
abbrev WalkRoutes := (t : {v : dggG.V // v ∈ Tset}) → Walk dggG vs t.val

/-- Walk assignments are route assignments, by `dgg_isPath`. -/
def ofWalks (W : WalkRoutes) : Routes := fun t => ⟨W t, dgg_isPath (W t)⟩

/-- The arc flow induced by a walk assignment; mirrors `arcFlow` and `flowOf`. -/
def flowOfWalks (W : WalkRoutes) (a : dggG.A) : ℚ :=
  ∑ t : {v : dggG.V // v ∈ Tset}, if a ∈ (W t).arcs then dggD t.val else 0

/-- The cost of the arc flow induced by a walk assignment. -/
def costOfWalks (W : WalkRoutes) : ℚ := ∑ a : dggG.A, dggC a * flowOfWalks W a

theorem flowOfWalks_eq_flowOf (W : WalkRoutes) (a : dggG.A) :
    flowOfWalks W a = flowOf (ofWalks W) a := rfl

theorem costOfWalks_eq_costOf (W : WalkRoutes) :
    costOfWalks W = costOf (ofWalks W) := rfl

/-- `no_good_routes` with the vertex-simplicity assumption removed — an
equivalent statement, not a stronger one, since `dgg_isPath` identifies
`WalkRoutes` with `Routes`. Every assignment of arbitrary walks to the three
terminals sends more than `x a + d_max = x a + 15` along some arc or costs
strictly more than the fractional optimum `58`. -/
theorem no_good_walks :
    ∀ W : WalkRoutes,
      (∃ a : dggG.A, dggX a + 15 < flowOfWalks W a) ∨ 58 < costOfWalks W :=
  fun W => no_good_routes (ofWalks W)

-- anti-vacuity: walk assignments exist (each of the eight route assignments is one)
example : Nonempty WalkRoutes :=
  (Fintype.card_pos_iff.mp (by decide : 0 < Fintype.card Routes)).map
    fun R t => (R t).val

/-! ### C5 — positive controls

Everything proved above is negative. Nothing so far rules out the instance being
degenerate in a way that would make the refutation vacuous or uninteresting.
The five results below close that gap: each clause of the refuted conjunction is
satisfiable on its own, the separation is exactly `58 < 60`, and the two-sided
`2*d_max` conclusion still holds at the instance. All are kernel enumerations of
the same eight route assignments as `no_good_routes`; the expected witnesses,
from the independent Python enumeration, are the all-`Z` routing (cost `0`,
deviations at most `26`) for the cost clause and the two-sided bound, and the
four congestion-good routings — three of which cost exactly `60` — for the
rest. -/

/-- Clause (i) alone is satisfiable: some routing meets the congestion bound.
Positive control — this is the conclusion of DGG 1999 Theorem 3.1 holding at
the instance, so the refutation lands on the cost clause and not on a failure
of the underlying theorem. -/
theorem exists_capacity_good :
    ∃ R : Routes, ∀ a : dggG.A, flowOf R a ≤ dggX a + 15 := by
  decide +kernel

/-- Clause (ii) alone is satisfiable: some routing costs at most the fractional
optimum. Positive control — neither clause fails on its own; only their
conjunction does. -/
theorem cost_clause_alone_satisfiable :
    ∃ R : Routes, costOf R ≤ 58 := by
  decide +kernel

/-- Sharpening of `no_good_routes`: every congestion-good routing costs at least
`60`, not merely more than `58`.

The name matches the corresponding result in jyh/dinitz-verify, but the
statements differ in scope: this one quantifies over `Routes` — vertex-simple
paths, as the sealed statement forces — theirs over arbitrary walk-triples. At
this instance the two coincide (`dgg_isPath`); see
`min_cost_capacity_good_walks` below for the walk-quantified form. -/
theorem min_cost_capacity_good :
    ∀ R : Routes, (∀ a : dggG.A, flowOf R a ≤ dggX a + 15) → 60 ≤ costOf R := by
  decide +kernel

/-- `60` is attained, so the bound above is tight and the separation is exactly
`58 < 60` rather than an unquantified gap. -/
theorem cost_sixty_attained :
    ∃ R : Routes, (∀ a : dggG.A, flowOf R a ≤ dggX a + 15) ∧ costOf R = 60 := by
  decide +kernel

/-- The two-sided `2*d_max` conclusion holds at the instance: some routing stays
within `x a ± 30` on every arc and costs at most `58`. So the counterexample
bites at the `d_max` grade only and does not contradict results proved at the
`2*d_max` grade — in particular TVZ's planar theorem. -/
theorem two_dmax_holds_here :
    ∃ R : Routes, (∀ a : dggG.A,
      dggX a - 30 ≤ flowOf R a ∧ flowOf R a ≤ dggX a + 30) ∧ costOf R ≤ 58 := by
  decide +kernel

/-- `min_cost_capacity_good` with the vertex-simplicity assumption removed — an
equivalent statement at this instance, not a stronger one, since `dgg_isPath`
identifies `WalkRoutes` with `Routes`. This is the form whose quantifier matches
the jyh/dinitz-verify result that shares the name. -/
theorem min_cost_capacity_good_walks :
    ∀ W : WalkRoutes, (∀ a : dggG.A, flowOfWalks W a ≤ dggX a + 15) →
      60 ≤ costOfWalks W :=
  fun W h => min_cost_capacity_good (ofWalks W) h
