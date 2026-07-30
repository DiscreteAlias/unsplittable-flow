/-
  statement.lean — Goemans' conjecture on single-source unsplittable flow

  Session SS-dgg-2026-002.  Companion to `statement.md`, `variants.md`,
  `definitions.md`, `ambiguities.md`, `provenance.md`.

  ## What this file is

  Definitions, then the conjecture as a proposition.  There are no proofs; `sorry`
  is expected and correct.

  The attached sources do **not** agree on a single statement (see `variants.md`
  §10).  Accordingly this file gives:

    * a shared definitional preamble;
    * a *parameterized* core (`GoemansCore`, `GoemansCorePoly`), offered only as a
      convenience for comparing the variants;
    * **named per-source instantiations**, which are the faithful objects:
        `GoemansConjecture_MSS_cost`
        `GoemansConjecture_MSS_convexComb`
        `GoemansConjecture_TVZ`
        `GoemansConjecture_STVZ`
        `GoemansConjecture_ALM_convexComb`
        `GoemansConjecture_ALM_footnote`

  These are **not** alternative spellings of one statement.  As recorded in
  `variants.md` §6, `GoemansConjecture_MSS_cost` and `GoemansConjecture_TVZ` are
  incomparable in logical strength as written, and likewise MSS vs. STVZ.

  ## What Mathlib provides, and what it does not

  PROVIDED and used here: `Finset`, `Fintype`, `Finset.sum` (`∑`), `Finset.sup'`,
  `List`, `List.Nodup`, `Rat` (`ℚ`), `Real` (`ℝ`), `CommRing`, `LinearOrder`.

  NOT PROVIDED by Mathlib, and therefore built by hand below:
    * directed multigraphs.  Mathlib has `SimpleGraph` (undirected, no parallel
      edges) and `Digraph` (a directed graph given by a relation `Adj : V → V → Prop`,
      so likewise no parallel arcs), and `Quiver` (arrows, but no finiteness and no
      flow theory).  None can represent parallel arcs together with finiteness, which
      the sources require — DGG printed p. 1 reduces PARTITION on "a graph with two
      parallel edges".  The structure below is therefore named `Multidigraph`, both
      to say what it is and to avoid the clash with Mathlib's `Digraph`;
    * walks and paths in a directed multigraph (`Quiver.Path` is a walk: it does
      not constrain vertex repetition, and no source defines "path" anyway — see
      `ambiguities.md` A10);
    * network flows, flow conservation, arc capacities, congestion;
    * the single-source unsplittable flow problem in any form.

  NOT PROVIDED and NOT built here:
    * **polynomial-time computability.**  Mathlib has no usable notion, and the
      attached sources define none either (`definitions.md` §10).  Two of the four
      attested statements assert it.  Rather than silently drop it — which would
      weaken those two statements into the other two — it is declared below as an
      *uninterpreted* predicate `PolyTime`.  See the comment there.

  ## Faithfulness notes

  Choices this file was forced to make that no source makes are marked `FORCED:`
  and are each recorded in `ambiguities.md`.
-/

import Mathlib

universe u v

/-! ## 1. Directed multigraphs

  `definitions.md` §1.  No source states that the graph is finite (`definitions.md`
  H1) or that parallel arcs are permitted (H2); both are forced here.

  FORCED: finiteness — `ambiguities.md` A9.
  FORCED: multigraph, i.e. arcs are a separate type with `tail`/`head` maps rather
  than a relation on vertices — `ambiguities.md` A9.  DGG printed p. 1 reduces
  PARTITION on "a graph with two parallel edges", so a simple-graph model would be
  unfaithful.
-/

structure Multidigraph where
  V : Type
  A : Type
  tail : A → V
  head : A → V
  fintypeV : Fintype V
  fintypeA : Fintype A
  decEqV : DecidableEq V
  decEqA : DecidableEq A

attribute [instance] Multidigraph.fintypeV Multidigraph.fintypeA Multidigraph.decEqV Multidigraph.decEqA

/-! ## 2. Walks and paths

  No attached source defines "path" (`definitions.md` §10).  All five say routes are
  paths and none says "walk", except TVZ (PDF p. 3) who observe that the
  path/walk distinction becomes material once lower bounds are imposed on cyclic
  graphs — without defining either.

  FORCED: "path" is read as *vertex-simple* — `ambiguities.md` A10.
-/

inductive Walk (G : Multidigraph) : G.V → G.V → Type
  | nil (v : G.V) : Walk G v v
  | cons {u v w : G.V} (a : G.A) (ht : G.tail a = u) (hh : G.head a = v)
      (p : Walk G v w) : Walk G u w

namespace Walk

/-- The arcs of a walk, in order. -/
def arcs {G : Multidigraph} : {u v : G.V} → Walk G u v → List G.A
  | _, _, .nil _ => []
  | _, _, .cons a _ _ p => a :: arcs p

/-- The vertices of a walk, in order, including both endpoints. -/
def support {G : Multidigraph} : {u v : G.V} → Walk G u v → List G.V
  | _, _, .nil v => [v]
  | u, _, .cons _ _ _ p => u :: support p

end Walk

/-! ## 3. Unsplittable flows

  `definitions.md` §3.  Note that DGG's own definition (printed p. 3, §2) is
  *weaker* — "an unsplittable flow does not necessarily contain a routing for all
  commodities" — and is adopted by none of the four restating sources.  The
  definition below follows MSS/TVZ/STVZ/ALM: one path per terminal, every terminal
  routed, each carrying its original demand.
-/

/-- An unsplittable flow: one `s`–`t` path for each terminal `t ∈ T`. -/
structure UnsplittableFlow (G : Multidigraph) (s : G.V) (T : Finset G.V) where
  route : (t : {v : G.V // v ∈ T}) → Walk G s t.val
  isPath : ∀ t, ((route t).support).Nodup

/-- The arc-flow of an unsplittable flow:
    `flow_P (a) = ∑_{t ∈ T : a ∈ P_t} d_t`.
    MSS printed p. 395; TVZ PDF p. 3; STVZ printed p. 1; ALM printed p. 2 — the
    four agree (`definitions.md` §5). -/
def arcFlow {R : Type} [CommRing R] {G : Multidigraph} {s : G.V} {T : Finset G.V}
    (d : G.V → R) (P : UnsplittableFlow G s T) (a : G.A) : R :=
  ∑ t : {v : G.V // v ∈ T}, if a ∈ (P.route t).arcs then d t.val else 0

/-! ## 4. Splittable flows

  `definitions.md` §2 records **four inequivalent definitions** across the corpus.
  The one below is the TVZ/STVZ one (TVZ PDF p. 2, displayed; STVZ printed p. 1,
  `Q_G`), because it is the one the conjecture statements quantify over.

  DGG's definition (printed p. 3, §2) is deliberately NOT used: it imposes only an
  inequality at each vertex and does not require the demands to be met.
-/

variable {R : Type} [CommRing R] [LinearOrder R]

/-- Net outflow at a vertex: `x(δ⁺(v)) − x(δ⁻(v))`. -/
def netOut (G : Multidigraph) (x : G.A → R) (v : G.V) : R :=
  (∑ a ∈ Finset.univ.filter (fun a => G.tail a = v), x a) -
  (∑ a ∈ Finset.univ.filter (fun a => G.head a = v), x a)

/-- A nonnegative arc vector satisfying flow conservation with excess `∑_{t∈T} d_t`
    at `s`, `−d_v` at each terminal `v`, and `0` elsewhere.
    TVZ PDF p. 2; STVZ printed p. 1 (`Q_G`). -/
def IsSplittableFlow (G : Multidigraph) (s : G.V) (T : Finset G.V)
    (d : G.V → R) (x : G.A → R) : Prop :=
  (∀ a, 0 ≤ x a) ∧
  (∀ v : G.V, netOut G x v =
    if v = s then ∑ t ∈ T, d t else if v ∈ T then -d v else 0)

/-- `d_max`, `definitions.md` §6.

    FORCED: every source leaves `d_max` undefined when `T = ∅`
    (`ambiguities.md` A5).  Nonemptiness of `T` is therefore carried as an explicit
    hypothesis rather than `d_max` being given a default value. -/
def dmax {G : Multidigraph} (T : Finset G.V) (hT : T.Nonempty) (d : G.V → R) : R :=
  T.sup' hT d

/-! ## 5. Instances -/

/-- The data every attested statement quantifies over.  Note what is absent: there
    is **no arc-capacity vector** and **no balance condition** — no attested
    statement of Goemans' conjecture contains either (`statement.md` H13, H14;
    `variants.md` §8). -/
structure SSUFInstance (R : Type) [CommRing R] [LinearOrder R] where
  G : Multidigraph
  s : G.V
  T : Finset G.V
  hT : T.Nonempty
  hsT : s ∉ T
  d : G.V → R
  hd : ∀ t ∈ T, (0 : R) ≤ d t
  x : G.A → R
  hx : IsSplittableFlow G s T d x

namespace SSUFInstance

variable (I : SSUFInstance R)

/-- `d_max` of an instance. -/
def dmaxOf : R := dmax I.T I.hT I.d

/-- The upper-bound condition (i), shared by all four attested statements:
    `flow_P (a) ≤ x(a) + d_max` for all `a`.

    NOTE the inequality is **non-strict**, as in all four restatements.  DGG's own
    Theorem 3.1 (printed p. 4) is **strict**, and ALM's Theorem 2 (printed p. 3) is
    strict while ALM's display (2) is not.  No source remarks on the difference.
    See `variants.md` §7 and `ambiguities.md` A6. -/
def UpperBound (P : UnsplittableFlow I.G I.s I.T) : Prop :=
  ∀ a : I.G.A, arcFlow I.d P a ≤ I.x a + I.dmaxOf

/-- The cost condition (ii):
    `∑_a c(a) · flow_P (a) ≤ ∑_a c(a) · x(a)`. -/
def CostBound (c : I.G.A → R) (P : UnsplittableFlow I.G I.s I.T) : Prop :=
  (∑ a : I.G.A, c a * arcFlow I.d P a) ≤ (∑ a : I.G.A, c a * I.x a)

end SSUFInstance

/-! ## 6. Polynomial-time computability — an uninterpreted predicate

  Mathlib provides no usable notion of polynomial-time computability, and none of
  the attached sources defines one either: "polynomial time" appears in TVZ
  Conjecture 1.3 and STVZ Conjecture 1.2 with **no computational model stated**
  (`definitions.md` §10, H11).  TVZ §7 (PDF p. 53) remarks that rationality is what
  "puts us in the traditional computational model", without naming it; STVZ assert
  polynomial-time computability over `ℝ` and say nothing.

  Dropping the requirement would silently turn `GoemansConjecture_TVZ` and
  `GoemansConjecture_STVZ` into their existential weakenings — exactly the
  divergence `variants.md` §5 D-T3 records.  It is therefore kept, as an
  *uninterpreted* predicate.  Nothing below proves or uses any property of it.
-/

/-- Uninterpreted: "the (dependent) function `f` is computable in polynomial time".
    This file assumes nothing whatsoever about `PolyTime`. -/
axiom PolyTime {α : Type u} {β : α → Type v} (f : (a : α) → β a) : Prop

/-! ## 7. Convex-combination form

  MSS `Conjecture 2` (printed p. 397) and ALM's prose (printed p. 2).

  FORCED: "convex combination" is defined by no source (`definitions.md` §10); it is
  read here as a *finite* combination with nonnegative weights summing to `1`
  (`ambiguities.md` A11). -/

/-- `x` is a convex combination of arc-flows of unsplittable flows, each of which
    satisfies the upper bound. -/
def IsConvexCombinationOfUnsplittable (I : SSUFInstance R) : Prop :=
  ∃ (n : ℕ) (lam : Fin n → R) (P : Fin n → UnsplittableFlow I.G I.s I.T),
    (∀ i, (0 : R) ≤ lam i) ∧
    (∑ i, lam i = 1) ∧
    (∀ a : I.G.A, I.x a = ∑ i, lam i * arcFlow I.d (P i) a) ∧
    (∀ i, I.UpperBound (P i))

/-! ## 8. Parameterized core

  A convenience for comparing the variants, **not** a faithful object: no attached
  source states it, and — per `statement.md` §0 — no attached source states an
  original of Goemans' conjecture at all.  The faithful objects are §9.

  `costOK` is the open parameter `C` of `statement.md` §1.2.
-/

/-- Existential modality. -/
def GoemansCore (R : Type) [CommRing R] [LinearOrder R]
    (costOK : R → Prop) : Prop :=
  ∀ (I : SSUFInstance R) (c : I.G.A → R), (∀ a, costOK (c a)) →
    ∃ P : UnsplittableFlow I.G I.s I.T, I.UpperBound P ∧ I.CostBound c P

/-- Polynomial-time modality.  Strictly stronger than `GoemansCore` with the same
    `costOK`: an algorithm witnesses the existential. -/
def GoemansCorePoly (R : Type) [CommRing R] [LinearOrder R]
    (costOK : R → Prop) : Prop :=
  ∃ alg : (p : (I : SSUFInstance R) × (I.G.A → R)) → UnsplittableFlow p.1.G p.1.s p.1.T,
    PolyTime alg ∧
    ∀ p : (I : SSUFInstance R) × (I.G.A → R), (∀ a, costOK (p.2 a)) →
      p.1.UpperBound (alg p) ∧ p.1.CostBound p.2 (alg p)

/-! ## 9. The faithful per-source statements

  Each is the statement as its source gives it.  Verbatim transcriptions of the
  originals are in `variants.md` §3.
-/

/-- **Martens, Salazar, Skutella, ESA 2007, `Conjecture 1` (Goemans [6]),
    printed p. 396.**

    > For any cost function `c : A → ℝ`, a splittable flow `f^init` satisfying given
    > demands `dᵢ` can be turned into an unsplittable flow `f` satisfying the same
    > demands such that property (1) holds and the cost of `f` is bounded by the cost
    > of `f^init`.

    Cost domain: `ℝ`, signs unrestricted (`costOK = fun _ => True`).
    Modality: existential — "can be turned into" (`variants.md` §5 D-T3;
    `ambiguities.md` A2).
    Number field: unstated by MSS; `ℝ` is used here — `ambiguities.md` A12. -/
def GoemansConjecture_MSS_cost : Prop :=
  GoemansCore ℝ (fun _ => True)

/-- **Martens, Salazar, Skutella, ESA 2007, `Conjecture 2`, printed p. 397.**

    > A splittable flow `f^init` satisfying given demands `dᵢ` can be written as a
    > convex combination of unsplittable flows satisfying the same demands such that
    > property (1) holds for each unsplittable flow `f` occurring in the convex
    > combination.

    MSS assert (printed p. 397) that this is equivalent to
    `GoemansConjecture_MSS_cost`.  **Not verified here.** -/
def GoemansConjecture_MSS_convexComb : Prop :=
  ∀ I : SSUFInstance ℝ, IsConvexCombinationOfUnsplittable I

/-- **Traub, Vargas Koch, Zenklusen, Math. Prog. 2026, `Conjecture 1.3` (Goemans),
    PDF p. 3.**

    > Given an SSUF instance `(G, s, T, d, x)` and a cost vector `c ∈ ℚᴬ≥0`, one can
    > compute in polynomial time an unsplittable flow `P = {Pᵗ}` with
    > (i) `flow_P(a) ≤ x(a) + d_max` for all `a ∈ A`, and
    > (ii) cost at most `cᵀx`.

    Cost domain: `ℚ≥0`.  Number field: `ℚ`.  Modality: polynomial time.
    Acyclicity is **not** a hypothesis: TVZ's adjacent remark (PDF p. 3) is a WLOG
    reduction, not a hypothesis, and is not verified here (`statement.md` H12). -/
def GoemansConjecture_TVZ : Prop :=
  GoemansCorePoly ℚ (fun q => 0 ≤ q)

/-- **Swamy, Traub, Vargas Koch, Zenklusen, arXiv 2510.21287, `Conjecture 1.2`
    (Goemans), printed p. 1.**

    > Let `(V, A, s, T, d, c)` be a weighted SSUF network, and let `x ∈ ℝᴬ≥0` be a
    > fractional flow.  Then there is a polynomial-time algorithm that finds an
    > unsplittable flow `P` satisfying `f^P(a) ≤ x(a) + d_max` for all `a`, and
    > `cᵀf^P ≤ cᵀx`.

    Cost domain: `ℝ≥0`.  Number field: `ℝ`.  Modality: polynomial time.
    STVZ state no computational model for real-valued input — `ambiguities.md` A8. -/
def GoemansConjecture_STVZ : Prop :=
  GoemansCorePoly ℝ (fun r => 0 ≤ r)

/-- **Majthoub Almoghrabi, Skutella, Warode, arXiv 2412.05182v2, unnumbered prose,
    printed p. 2.**

    > A famous conjecture of Goemans says that flow `(x_e)` can even be expressed as
    > a convex combination of unsplittable flows `(y_e)` that satisfy (2).

    This source gives Goemans' conjecture **no number**; its numbered `Conjecture 1`
    is Morell and Skutella's (`variants.md` §9).

    ALM's prose does not restate "satisfying the same demands"; that is recovered
    from its definition `y_e := ∑_{i : e ∈ Pᵢ} dᵢ` (printed p. 2) —
    `ambiguities.md` A13. -/
def GoemansConjecture_ALM_convexComb : Prop :=
  ∀ I : SSUFInstance ℝ, IsConvexCombinationOfUnsplittable I

/-- **Majthoub Almoghrabi, Skutella, Warode, footnote 1, printed p. 2.**

    > Goemans' original conjecture asserts that, for any arc costs, an unsplittable
    > flow can be found that satisfies (2) and whose cost does not exceed that of
    > `(x_e)`.

    FORCED: **the cost domain is unspecified in ALM** — nowhere in the paper is a
    cost domain given (`definitions.md` §7).  `costOK = fun _ => True` is used here,
    i.e. the widest reading, matching MSS's `c : A → ℝ`.  This is a choice, recorded
    at `ambiguities.md` A14; under the narrow reading this statement would coincide
    with the existential weakening of `GoemansConjecture_STVZ` instead. -/
def GoemansConjecture_ALM_footnote : Prop :=
  GoemansCore ℝ (fun _ => True)

/-! ## 10. Placeholder targets

  Stating these as `theorem`s is **not** a claim that they hold.  BRIEF §5 puts the
  status of the conjecture out of scope, and this session takes no position on it.
  They are here because the brief specifies that `sorry` is the expected and correct
  content of this file.
-/

theorem goemans_MSS_cost : GoemansConjecture_MSS_cost := by sorry

theorem goemans_MSS_convexComb : GoemansConjecture_MSS_convexComb := by sorry

theorem goemans_TVZ : GoemansConjecture_TVZ := by sorry

theorem goemans_STVZ : GoemansConjecture_STVZ := by sorry

theorem goemans_ALM_convexComb : GoemansConjecture_ALM_convexComb := by sorry

theorem goemans_ALM_footnote : GoemansConjecture_ALM_footnote := by sorry

/-! ## 11. Statements that are NOT Goemans' conjecture

  Recorded here, clearly separated, so they are never conflated with §9.  All are
  attributed by their sources to **Morell and Skutella** (`variants.md` §9).  They
  add a **lower** bound, and — unlike the statements in §9 — they take acyclicity as
  a genuine hypothesis.

  They are stated only to the extent needed to keep the distinction sharp; this
  session was not asked to formalize them.  Acyclicity is left as an explicit
  hypothesis `hacyclic`, uninterpreted for the same reason `PolyTime` is: no
  attached source defines "acyclic" (`definitions.md` §10).
-/

/-- Uninterpreted: "`G` is acyclic".  Defined by no attached source. -/
axiom IsAcyclicMultidigraph (G : Multidigraph) : Prop

/-- The two-sided bound of the Morell–Skutella conjectures:
    `x(a) − d_max ≤ flow_P(a) ≤ x(a) + d_max`. -/
def SSUFInstance.TwoSidedBound (I : SSUFInstance R)
    (P : UnsplittableFlow I.G I.s I.T) : Prop :=
  ∀ a : I.G.A, I.x a - I.dmaxOf ≤ arcFlow I.d P a ∧ arcFlow I.d P a ≤ I.x a + I.dmaxOf

/-- **Morell–Skutella, as rendered by TVZ `Conjecture 1.5` (PDF p. 4) and STVZ
    `Conjecture 1.3` (printed p. 2).**  NOT Goemans' conjecture. -/
def MorellSkutella_noCost : Prop :=
  ∀ I : SSUFInstance ℚ, IsAcyclicMultidigraph I.G →
    ∃ P : UnsplittableFlow I.G I.s I.T, I.TwoSidedBound P

/-- **Morell–Skutella, as rendered by TVZ `Conjecture 1.4` (PDF p. 3) and STVZ
    `Conjecture 1.4` (printed p. 2).**  NOT Goemans' conjecture. -/
def MorellSkutella_withCost : Prop :=
  ∀ (I : SSUFInstance ℚ) (c : I.G.A → ℚ), IsAcyclicMultidigraph I.G → (∀ a, 0 ≤ c a) →
    ∃ P : UnsplittableFlow I.G I.s I.T, I.TwoSidedBound P ∧ I.CostBound c P
