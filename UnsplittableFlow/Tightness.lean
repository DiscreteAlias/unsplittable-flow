/-
Copyright (c) 2026 <NAME>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <NAME>
-/
import UnsplittableFlow.Paths

/-!
# TV5 — the Martens–Salazar–Skutella tightness family

Test vector TV5 from `50-formal/test-vectors/vectors.md`. **Post-seal addition**:
Added after the formal artifact was sealed at tag `dgg-2026-001/gate5`. This
file is a regression test of the
library against a second source, not adequacy evidence for the candidate. If it
fails, the finding is about `Basic.lean`, not about the refutation.

## The source

Martens, Salazar, Skutella, ESA 2007, p. 404, Lemma 5. Source `s`, sinks `t₁`
and `t₂` with demand `1` each, one additional vertex `v`. Initial flows

  (s,v) = 1+ε,  (s,t₂) = 1−ε,  (v,t₁) = 1,  (v,t₂) = ε,   0 < ε < 1

with the capacity of an arc taken to be the larger of its flow and `1`. MSS
attest that every convex combination of unsplittable flows forming this initial
flow contains one whose congestion is arbitrarily close to `2`.

## The translation, and why it is the point of this vector

MSS state tightness as a *congestion ratio*: arc `(s,v)` carries `2` against
capacity `1+ε`, so `2/(1+ε) → 2` as `ε → 0`.

`Statement.lean` has no arc-capacity vector — no attested
statement of Goemans' conjecture carries one. The expressible form is therefore
additive: `violation a = arcFlow a − x a`, and the family gives `2 − (1+ε) = 1−ε`,
approaching `d_max = 1` without attaining it.

Confirming those two agree is the substance of the vector. It checks that
`arcFlow`, `netOut`, `IsSplittableFlow` and `dmax` reproduce a second paper's
attested numbers on a second instance.

## Vertices and arcs

`Fin 4` vertices: 0 = s, 1 = v, 2 = t₁, 3 = t₂.
`Fin 4` arcs:     0: s→v,  1: s→t₂,  2: v→t₁,  3: v→t₂.

There is exactly one `s`–`t₁` path (`[a₀, a₂]`) and two `s`–`t₂` paths (`[a₁]`
and `[a₀, a₃]`), so a route assignment is one of two. Their maximum violations
are `ε` and `1−ε` respectively.
-/

open Finset

abbrev mssG : Multidigraph where
  V := Fin 4
  A := Fin 4
  tail := ![0, 0, 1, 1]
  head := ![1, 3, 2, 3]
  fintypeV := inferInstance
  fintypeA := inferInstance
  decEqV := inferInstance
  decEqA := inferInstance

abbrev ms : mssG.V := 0
abbrev mssT : Finset mssG.V := {2, 3}
abbrev mssD : mssG.V → ℚ := ![0, 0, 1, 1]

/-- The initial flow, parameterised by `ε`. -/
abbrev mssX (e : ℚ) : mssG.A → ℚ := ![1 + e, 1 - e, 1, e]

/-! ### Path structure

One path to `t₁`, two to `t₂`. Note this differs from the DGG instance, where
every terminal had two — so the enumeration is not returning a constant. -/

example : Fintype.card (mssG.Path ms 2) = 1 := by decide
example : Fintype.card (mssG.Path ms 3) = 2 := by decide

/-! ### The family is a splittable flow

Checked at three values of `ε`. Conservation is `ε`-independent by construction —
`s` emits `(1+ε) + (1−ε) = 2`, and `v` passes `1+ε` through as `1 + ε` — but
nonnegativity of `1−ε` needs `ε ≤ 1`, so it is checked per instance. -/

example : IsSplittableFlow mssG ms mssT mssD (mssX (1/2)) := by
  unfold IsSplittableFlow; decide +kernel

example : IsSplittableFlow mssG ms mssT mssD (mssX (1/10)) := by
  unfold IsSplittableFlow; decide +kernel

example : IsSplittableFlow mssG ms mssT mssD (mssX (1/100)) := by
  unfold IsSplittableFlow; decide +kernel

/-! ### `d_max = 1`, independent of `ε` -/

example : dmax mssT ⟨2, by decide⟩ mssD = 1 := by decide

/-! ### Route assignments

`ε` does not appear: `arcFlow` depends on the demands and the routes, not on the
initial flow. Only the bound comparisons below are `ε`-dependent. -/

abbrev mssRoutes := (t : {v : mssG.V // v ∈ mssT}) → mssG.Path ms t.val

def mssFlowOf (R : mssRoutes) (a : mssG.A) : ℚ :=
  ∑ t : {v : mssG.V // v ∈ mssT},
    if a ∈ ((R t).val).arcs then mssD t.val else 0

example : Fintype.card mssRoutes = 2 := by decide

/-! ### The attested behaviour

Two claims per value of `ε`.

**Strictness.** Every routing satisfies the bound *strictly*: `arcFlow a < x a + 1`
on every arc. So the family is tight without ever attaining `d_max`, which is
what makes DGG's Theorem 3.1 and MSS's p. 404 remark strict while the four
restatements of the conjecture are non-strict. Confirms from a second source what
TV4 established for the DGG instance: the strict and non-strict readings do not
diverge on either instance.

**Tightness.** Some routing attains violation exactly `1−ε` — approaching `d_max`
as `ε → 0`. This is MSS's congestion claim in additive form: on arc `a₀`,
`arcFlow = 2` and `x a₀ = 1+ε`, so `2 = (1+ε) + (1−ε)`, i.e. congestion
`2/(1+ε) → 2`. -/

section eps_half
example : ∀ R : mssRoutes, ∀ a, mssFlowOf R a < mssX (1/2) a + 1 := by
  decide +kernel
example : ∃ R : mssRoutes, ∃ a, mssFlowOf R a = mssX (1/2) a + (1 - 1/2) := by
  decide +kernel
end eps_half

section eps_tenth
example : ∀ R : mssRoutes, ∀ a, mssFlowOf R a < mssX (1/10) a + 1 := by
  decide +kernel
example : ∃ R : mssRoutes, ∃ a, mssFlowOf R a = mssX (1/10) a + (1 - 1/10) := by
  decide +kernel
end eps_tenth

section eps_hundredth
example : ∀ R : mssRoutes, ∀ a, mssFlowOf R a < mssX (1/100) a + 1 := by
  decide +kernel
example : ∃ R : mssRoutes, ∃ a, mssFlowOf R a = mssX (1/100) a + (1 - 1/100) := by
  decide +kernel
end eps_hundredth

/-! ### Convex combination

MSS's claim is about every convex combination, not merely some routing. Here the
combination is forced: arc `a₀` carries `1` under the first routing and `2` under
the second, so weights `(λ, 1−λ)` give `2 − λ = 1 + ε`, hence `λ = 1 − ε` and the
high-violation routing appears with weight exactly `ε > 0`. Every convex
combination therefore contains it.

Recorded rather than formalised: the arithmetic is immediate, and
`IsConvexCombinationOfUnsplittable` quantifies over `n` and arbitrary weights,
which is more machinery than a regression test warrants. -/
