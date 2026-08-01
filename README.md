# unsplittable-flow

Kernel-checked refutations, in Lean 4, of the six attested statements of
**Goemans' conjecture on single-source unsplittable flow**, at the
seven-vertex counterexample found by Dmitry Rybin.

| Theorem | Refutes | Source of the statement |
|---|---|---|
| `not_goemans_TVZ` | `GoemansConjecture_TVZ` | Traub–Vargas Koch–Zenklusen, Math. Prog. 2026, Conjecture 1.3 |
| `not_goemans_STVZ` | `GoemansConjecture_STVZ` | Swamy–Traub–Vargas Koch–Zenklusen, arXiv 2510.21287, Conjecture 1.2 |
| `not_goemans_MSS_cost` | `GoemansConjecture_MSS_cost` | Martens–Salazar–Skutella, ESA 2007, Conjecture 1 |
| `not_goemans_MSS_convexComb` | `GoemansConjecture_MSS_convexComb` | Martens–Salazar–Skutella, ESA 2007, Conjecture 2 |
| `not_goemans_ALM_footnote` | `GoemansConjecture_ALM_footnote` | Majthoub Almoghrabi–Skutella–Warode, arXiv 2412.05182v2, footnote 1 |
| `not_goemans_ALM_convexComb` | `GoemansConjecture_ALM_convexComb` | Majthoub Almoghrabi–Skutella–Warode, arXiv 2412.05182v2, prose |

All six are refutations of propositions declared in a **sealed statement file**
that was written from the primary sources and hashed *before any proof
existed* (see [The sealed statement](#the-sealed-statement)). `python3
check.py` verifies the build, the axiom footprint, the identity of the refuted
propositions with the sealed ones, and the seal hash.

## What is claimed, precisely

Six named propositions are refuted — not "the conjecture". No original
statement of Goemans' conjecture exists in the literature (see
[The anchor](#the-anchor)), and the attested restatements are **not equivalent
as written**: they differ in

* **cost domain** — `ℚ≥0` (TVZ), `ℝ≥0` (STVZ), unrestricted `ℝ` (MSS;
  ALM's footnote leaves it unspecified and is read widely here), and
* **modality** — existence of a good unsplittable flow (MSS Conjecture 1,
  ALM footnote), polynomial-time computability of one (TVZ, STVZ), or a
  convex-combination decomposition (MSS Conjecture 2, ALM prose).

Each proposition asks, for every single-source instance with splittable flow
`x` and demands `d`, for an unsplittable flow `P` (one vertex-simple path per
terminal, carrying its full demand) with

* (i) `flow_P(a) ≤ x(a) + d_max` for every arc `a`, and
* (ii) `cost(flow_P) ≤ cost(x)`

(the convex-combination forms ask for `x` to be a convex combination of
unsplittable flows each satisfying (i)). The counterexample shows (i) and (ii)
cannot hold together, in any of the six readings.

"Polynomial time" is formalized as an **uninterpreted predicate** `PolyTime`
(no source states a computational model, and Mathlib has none). The two
poly-time refutations discard that component unused, so they are independent
of what `PolyTime` means; it appears in their `#print axioms` output for
exactly that reason and nowhere else.

## Provenance

The counterexample is **Dmitry Rybin's**, found 2026-07-22 in a session with
GPT-5.6 Pro. This repository contributes **verification only**.

* Announcement and transcript: <https://chatgpt.com/share/6a60b2eb-0b64-83ee-9c76-7931ca1de063>
* The instance as verified here is `dgg_counterexample_instance.json`, byte-identical
  to the attachment in the transcript above.

## Prior work

[`jyh/dinitz-verify`](https://github.com/jyh/dinitz-verify) published a Lean
verification of the same counterexample on **2026-07-25**, five days before
this development completed. The two were **independently arrived at** — we
found `dinitz-verify` on 2026-07-30, after the work here was sealed.

Where it is stronger: `dinitz-verify` quantifies over arbitrary **walk-triples
natively**, while the sealed statement here bakes vertex-simplicity into
`UnsplittableFlow` (`isPath` is a field of the sealed structure).
`no_good_walks` and `min_cost_capacity_good_walks` recover walk-quantification
*at this instance* — the DGG graph is acyclic, so every walk is vertex-simple
(`dgg_isPath`) — but that is an equivalence at the instance, not a general
strengthening; matching `dinitz-verify`'s form in general would require
modifying the sealed file.

One caveat on agreement: **both developments used Claude** for the Lean work,
so their agreement is correlated evidence, not independent evidence.

Both repositories stand, cross-linked by agreement between the authors:
`dinitz-verify` refutes TVZ's Conjecture 1.3 with walk-quantification
native to its statement; this one refutes all six attested renderings.

## The sealed statement

`UnsplittableFlow/Statement.lean` was written from the primary sources by a
session that **had not seen the counterexample**, then hashed and committed
before any proof existed.

* sha256: `6f768fe4d48deb57455eb59846bab24f794b0477d72c09de40effb52b10ba60b`
* Imported verbatim at commit `bfa1fe1` and **never modified since** — its
  entire git history is that one commit (`git log --follow --
  UnsplittableFlow/Statement.lean`).
* Formal artifact tag: `dgg-2026-001/gate5`.
* `python3 check.py` re-verifies the hash on every run, and additionally
  elaborates `example : ¬ GoemansConjecture_X := not_goemans_X` for all six
  statements, so the theorems provably refute the *sealed* propositions rather
  than local lookalikes.

`Statement.lean` cites companion documents from the session that produced it
(`ambiguities.md`, `variants.md`, `definitions.md`, `provenance.md`,
`statement.md`). Those belong to the non-public session record; the file is
sealed and unmodified, so the references are left exactly as written.

For the same reason `lake build` emits style-linter warnings on that file (header format, a long line) and six `declaration uses 'sorry'` warnings from its placeholder targets in §10. All are expected: the file is the sealed statement, not a proof, and fixing them would break the hash.

**What is checkable here, and what is not.** Checkable: the hash, that
`Statement.lean` has a single commit and predates every proof in this
repository, and that the six theorems refute exactly the propositions it
declares — `check.py` verifies all of these. Not checkable here: that the
session which wrote it had not seen the counterexample. That rests on the
commit ordering plus my word. The full session record — briefs, ambiguity log,
audit trail — exists but is not currently public; I'm happy to share it with
anyone who wants to check the claim.

## The anchor

Goemans' conjecture has **no primary source**. The attribution chain ends at a
**January 2000 personal communication** from Goemans, which Salazar and
Skutella cite directly as a reference. Everything else is restatement: five
sources give six statements, differing in cost domain and modality as above
(the four papers in the headline table, plus Salazar–Skutella's *k*-splittable
paper, whose Conjecture 1 restates the same proposition as MSS Conjecture 1
and the ALM footnote). The sealed file formalizes each restatement separately
and takes no position on which, if any, is "the" conjecture.

Deliberately kept separate (`Statement.lean` §11): the **Morell–Skutella**
conjectures, which add a lower bound and take acyclicity as a genuine
hypothesis. They are *not* Goemans' conjecture, nothing here refutes them, and
the audit confirms no result depends on the `IsAcyclicMultidigraph`
placeholder they use.

## The instance

Seven vertices `s, u, v, w, t₁, t₂, t₃`; nine arcs; demands
`d(t₁) = 15, d(t₂) = 10, d(t₃) = 15`, so `d_max = 15`. The splittable flow `x`
and costs `c`:

| arc | x | c | | arc | x | c | | arc | x | c |
|---|---|---|---|---|---|---|---|---|---|---|
| s→t₁ | 10 | 2 | | u→t₃ | 10 | 2 | | v→w | 9 | 0 |
| s→t₂ | 6 | 3 | | u→v | 14 | 0 | | w→t₂ | 4 | 0 |
| s→u | 24 | 0 | | v→t₁ | 5 | 0 | | w→t₃ | 5 | 0 |

`x` is a splittable flow of cost **58** (`dggX_splittable`, `cost_x_eq`). Each
terminal has exactly **two** simple `s`–`t` paths (kernel-checked path
enumeration, `Fintype.card (dggG.Path 0 tᵢ) = 2`): a costed path
(`s→t₁`, `s→t₂`, `s→u→t₃`) and a free path through the zero-cost chain
`s→u→v→w`. That gives `2 × 2 × 2 = 8` route assignments, enumerated by the
kernel in `no_good_routes`:

| congestion violation | 5 | 6 | 10 | 10 | 16 | 16 | 16 | 26 |
|---|---|---|---|---|---|---|---|---|
| **cost** | 90 | 60 | 60 | 60 | 30 | 30 | 30 | 0 |

Exactly four assignments satisfy the congestion bound (violation ≤ 15 — all
strictly, so DGG's strict vs. non-strict reading is moot here), and the
cheapest of them costs **60 > 58**. The separation is exactly `58 < 60`:
60 is attained by three routings (`cost_sixty_attained`), and no
congestion-good routing does better (`min_cost_capacity_good`).

## What is verified

Everything below is kernel-checked; the eight-case core facts are
`decide +kernel` enumerations with no `native_decide` anywhere.

**The refutations** — the six headline theorems, plus the cores they factor
through: `not_goemansCore_rat`, `not_goemansCore_real` (the existential core
over `ℚ` and `ℝ`), `no_good_unsplittable`, `no_good_unsplittable_real`, and
`not_convexComb` (cost-linearity argument for the convex-combination forms).

**The eight-case core** — `no_good_routes`: every route assignment violates
the congestion bound or costs more than 58; `no_good_walks`: the same with
vertex-simplicity *not* assumed — equivalent at this instance (every walk in
the acyclic DGG graph is vertex-simple, `dgg_isPath`), stated so the result
does not presuppose the sealed file's reading of "path".

**Positive controls** — ruling out a vacuous or degenerate refutation:

* `exists_capacity_good` — clause (i) alone is satisfiable: DGG 1999
  Theorem 3.1's conclusion holds at the instance, so the refutation lands on
  the cost clause, not on the underlying congestion theorem.
* `cost_clause_alone_satisfiable` — clause (ii) alone is satisfiable; only
  the conjunction fails.
* `min_cost_capacity_good` / `min_cost_capacity_good_walks` — every
  congestion-good routing (path- or walk-quantified) costs at least 60.
* `cost_sixty_attained` — 60 is attained: the separation is tight.
* `two_dmax_holds_here` — the two-sided `2·d_max` conclusion *holds* here:
  the counterexample bites at the `d_max` grade only and does not contradict
  results proved at the `2·d_max` grade (in particular TVZ's planar theorem).
* Anti-vacuity canaries — `Fintype.card Routes = 8`, the instance admits
  unsplittable flows at all.

**Regression against a second source** — `Tightness.lean` verifies the
Martens–Salazar–Skutella tightness family (ESA 2007, Lemma 5) through the same
definitions, as a check that the library reproduces a second paper's numbers
on a second instance.

**The boundary of the kernel-checked claim.** Inside the kernel: the six
refutations of the six sealed propositions, from the axioms `propext`,
`Classical.choice`, `Quot.sound` (plus the uninterpreted `PolyTime` in the
*statements* of the two poly-time variants, unused by their proofs). Hand
argument, not kernel content: that the sealed propositions faithfully render
the sources. The forced readings taken where the sources are silent
(finiteness, multigraph model, "path" = vertex-simple, finite convex
combinations, MSS's number field, ALM's cost domain) are recorded in
`Statement.lean` and the candidate record's ambiguity log, each marked
`FORCED:` at its site.

## What is NOT claimed

* **No claim to the discovery.** The counterexample is Rybin's; this
  repository verifies it.
* **Nothing about the parametrised families** of counterexamples circulating
  publicly; only the single seven-vertex instance above is treated.
* **No Mathlib proposal.** The `Paths.lean` walk/path enumeration is general
  (ported from Mathlib's `SimpleGraph` walk counting to directed multigraphs),
  but network flows need community design work before any of this belongs in
  Mathlib (per Snir Broshi in the `#mathlib4` thread).
* The Morell–Skutella conjectures are untouched, as noted above.

## How to reproduce

```
git clone https://github.com/DiscreteAlias/unsplittable-flow
cd unsplittable-flow
lake exe cache get
lake build
python3 check.py          # build + axiom audit + statement bridge + seal check
python3 check.py --brute  # additionally: dependency-free Python enumeration
```

Pinned toolchain: `leanprover/lean4:v4.32.2`; Mathlib
`905b95818eb32af7874a58b427f50c1711a5e96c` (see `lake-manifest.json`).
`check.py` exits non-zero on any failure and prints one summary line per
check. The `--brute` enumeration is a copy of the pre-registered test-vector
script `run_vectors.py` from the candidate record, run against the instance
file `dgg_counterexample_instance.json` (byte-identical to the one attached to
Rybin's certificate).
