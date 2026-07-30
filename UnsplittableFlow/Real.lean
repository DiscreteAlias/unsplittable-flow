/-
Copyright (c) 2026 <NAME>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <NAME>
-/
import UnsplittableFlow.Counterexample

/-!
The ℝ transport, and the last five refutations (C3).

`UnsplittableFlow dggG vs Tset` does not mention the ring — a route assignment
is paths plus `Nodup` proofs — so the eight-case ℚ-side analysis of
`Counterexample.lean` already covers the ℝ-side statements once the two bounds
are carried across `Rat.cast`.  `decide` is unavailable over ℝ (no computable
`DecidableEq`), so every ℝ-side fact below is proved through the cast:
`Rat.cast : ℚ → ℝ` is a ring hom and an order embedding, and `UpperBound` and
`CostBound` are inequalities between its images of ℚ-side quantities.

Contents: cast lemmas (`arcFlow_cast`, `netOut_cast`), the instance `dggIR`
over ℝ, the bound transports, the core `no_good_unsplittable_real`, and the
refutations of the five remaining §9 statements:
`not_goemansCore_real`, `not_goemans_STVZ`, `not_goemans_MSS_cost`,
`not_goemans_ALM_footnote`, `not_goemans_MSS_convexComb`,
`not_goemans_ALM_convexComb`.
-/

/-! ### The instance data over ℝ

The three vectors are `Rat.cast` images of the ℚ-side data.  Nothing else
about the instance changes, and the path data does not change at all. -/

abbrev dggDR : dggG.V → ℝ := fun v => ((dggD v : ℚ) : ℝ)
abbrev dggXR : dggG.A → ℝ := fun a => ((dggX a : ℚ) : ℝ)
abbrev dggCR : dggG.A → ℝ := fun a => ((dggC a : ℚ) : ℝ)

-- ℚ-side sign facts, still decidable; cast to ℝ where needed below.
theorem dggD_nonneg : ∀ v : dggG.V, (0 : ℚ) ≤ dggD v := by decide

theorem dggC_nonneg : ∀ a : dggG.A, (0 : ℚ) ≤ dggC a := by decide

/-! ### Step 1 — cast lemmas -/

/-- `arcFlow` commutes with `Rat.cast`: the flow of `P` under the cast demands
is the cast of the flow under the ℚ demands. -/
theorem arcFlow_cast (P : UnsplittableFlow dggG vs Tset) (a : dggG.A) :
    arcFlow dggDR P a = ((arcFlow dggD P a : ℚ) : ℝ) := by
  simp only [arcFlow, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]

/-- `netOut` commutes with `Rat.cast`. -/
theorem netOut_cast (x : dggG.A → ℚ) (v : dggG.V) :
    netOut dggG (fun a => ((x a : ℚ) : ℝ)) v = ((netOut dggG x v : ℚ) : ℝ) := by
  simp only [netOut, Rat.cast_sub, Rat.cast_sum]

/-! ### Step 2 — the ℝ instance -/

/-- Splittability transports across the cast: nonnegativity via
`Rat.cast_nonneg`, conservation by casting the ℚ-side equation termwise. -/
theorem dggXR_splittable : IsSplittableFlow dggG vs Tset dggDR dggXR := by
  obtain ⟨hpos, hcons⟩ := dggX_splittable
  unfold IsSplittableFlow
  refine ⟨fun a => Rat.cast_nonneg.mpr (hpos a), fun v => ?_⟩
  rw [netOut_cast dggX v, hcons v]
  simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_sum, Rat.cast_neg, Rat.cast_zero]

/-- The DGG instance over ℝ: identical graph, terminals, and demands pattern;
demands, flow, and costs are the `Rat.cast` images of the ℚ-side data. -/
abbrev dggIR : SSUFInstance ℝ where
  G := dggG
  s := vs
  T := Tset
  hT := ⟨4, by decide⟩
  hsT := by decide
  d := dggDR
  hd := fun t _ => Rat.cast_nonneg.mpr (dggD_nonneg t)
  x := dggXR
  hx := dggXR_splittable

/-! ### Step 3 — bound transport

`dggIR.d` is definitionally `dggDR` but not syntactically so; each proof below
therefore re-spells its hypotheses through an explicitly ascribed `have` or a
`change` (the `no_good_unsplittable` pattern) before rewriting. -/

/-- `Finset.sup'` commutes with `Rat.cast`, which preserves binary `⊔` by
monotonicity (`Rat.cast_mono.map_sup`). -/
theorem dmaxOf_cast : dggIR.dmaxOf = ((dggI.dmaxOf : ℚ) : ℝ) := by
  change Tset.sup' dggIR.hT dggDR = ((Tset.sup' dggI.hT dggD : ℚ) : ℝ)
  exact (Finset.apply_sup'_eq_sup'_comp dggI.hT (Rat.cast : ℚ → ℝ)
    fun x y => (Rat.cast_mono (K := ℝ)).map_sup x y).symm

/-- `d_max` of the ℝ instance.  `decide` is unavailable over ℝ, so this is the
cast of the ℚ-side value `dmaxOf_eq`. -/
theorem dmaxOfR_eq : dggIR.dmaxOf = 15 := by
  rw [dmaxOf_cast, dmaxOf_eq]
  norm_num

/-- The arc bound transports across the cast. -/
theorem upperBound_real (P : UnsplittableFlow dggG vs Tset) :
    dggIR.UpperBound P ↔ dggI.UpperBound P := by
  unfold SSUFInstance.UpperBound
  rw [dmaxOfR_eq, dmaxOf_eq]
  constructor
  · intro h a
    have ha : arcFlow dggDR P a ≤ dggXR a + 15 := h a
    rw [arcFlow_cast] at ha
    simp only [dggXR] at ha
    change arcFlow dggD P a ≤ dggX a + 15
    exact_mod_cast ha
  · intro h a
    have ha : arcFlow dggD P a ≤ dggX a + 15 := h a
    change arcFlow dggDR P a ≤ dggXR a + 15
    rw [arcFlow_cast]
    simp only [dggXR]
    exact_mod_cast ha

/-- The cost bound transports across the cast. -/
theorem costBound_real (P : UnsplittableFlow dggG vs Tset) :
    dggIR.CostBound dggCR P ↔ dggI.CostBound dggC P := by
  unfold SSUFInstance.CostBound
  constructor
  · intro h
    have h' : (∑ a : dggG.A, dggCR a * arcFlow dggDR P a)
        ≤ ∑ a : dggG.A, dggCR a * dggXR a := h
    simp only [dggCR, dggXR, arcFlow_cast, ← Rat.cast_mul, ← Rat.cast_sum] at h'
    change (∑ a : dggG.A, dggC a * arcFlow dggD P a) ≤ ∑ a : dggG.A, dggC a * dggX a
    exact_mod_cast h'
  · intro h
    have h' : (∑ a : dggG.A, dggC a * arcFlow dggD P a)
        ≤ ∑ a : dggG.A, dggC a * dggX a := h
    change (∑ a : dggG.A, dggCR a * arcFlow dggDR P a) ≤ ∑ a : dggG.A, dggCR a * dggXR a
    simp only [dggCR, dggXR, arcFlow_cast, ← Rat.cast_mul, ← Rat.cast_sum]
    exact_mod_cast h'

/-! ### Step 4 — the core -/

/-- No unsplittable flow on the ℝ instance satisfies both the arc bound and the
cost bound: transport of `no_good_unsplittable` through the two `Iff`s. -/
theorem no_good_unsplittable_real (P : UnsplittableFlow dggG vs Tset) :
    ¬ (dggIR.UpperBound P ∧ dggIR.CostBound dggCR P) := by
  rintro ⟨hub, hcost⟩
  exact no_good_unsplittable P ⟨(upperBound_real P).mp hub, (costBound_real P).mp hcost⟩

/-! ### Step 5 — the refutations, existential and polynomial-time -/

/-- The DGG instance refutes the existential core over `ℝ` with nonnegative
costs: some instance admits no unsplittable flow meeting both bounds. -/
theorem not_goemansCore_real : ¬ GoemansCore ℝ (fun r => 0 ≤ r) := by
  intro h
  obtain ⟨P, hub, hcost⟩ := h dggIR dggCR fun a => Rat.cast_nonneg.mpr (dggC_nonneg a)
  exact no_good_unsplittable_real P ⟨hub, hcost⟩

/-- Refutation of `GoemansConjecture_STVZ`.  As with `not_goemans_TVZ`, the
`PolyTime` component of the hypothesis is discarded unused, so the refutation
is independent of what `PolyTime` means — and `PolyTime` appears under
`#print axioms` for this theorem for the same reason (brief §0.2): the
statement mentions it, the proof does not use it. -/
theorem not_goemans_STVZ : ¬ GoemansConjecture_STVZ := by
  intro h
  obtain ⟨alg, -, halg⟩ := h
  obtain ⟨hub, hcost⟩ := halg ⟨dggIR, dggCR⟩ fun a => Rat.cast_nonneg.mpr (dggC_nonneg a)
  exact no_good_unsplittable_real (alg ⟨dggIR, dggCR⟩) ⟨hub, hcost⟩

/-- Refutation of `GoemansConjecture_MSS_cost`, i.e. of
`GoemansCore ℝ (fun _ => True)`: instantiating at `dggIR`, `dggCR` discharges
the trivial cost hypothesis directly, with no route through
`not_goemansCore_real`. -/
theorem not_goemans_MSS_cost : ¬ GoemansConjecture_MSS_cost := by
  intro h
  obtain ⟨P, hub, hcost⟩ := h dggIR dggCR fun _ => trivial
  exact no_good_unsplittable_real P ⟨hub, hcost⟩

/-- Refutation of `GoemansConjecture_ALM_footnote` — the same proposition as
`GoemansConjecture_MSS_cost` under ALM's unspecified cost domain, read widely
(`ambiguities.md` A14). -/
theorem not_goemans_ALM_footnote : ¬ GoemansConjecture_ALM_footnote := by
  intro h
  obtain ⟨P, hub, hcost⟩ := h dggIR dggCR fun _ => trivial
  exact no_good_unsplittable_real P ⟨hub, hcost⟩

/-! ### Step 6 — the convex-combination pair -/

/-- Refutation of the convex-combination form: no finite family of unsplittable
flows, all satisfying the arc bound, averages to `dggXR` under nonnegative
weights summing to `1`.

The argument is cost linearity.  Write `C := ∑ a, c a * x a` and
`cost i := ∑ a, c a * flow (P i) a`.  Every `P i` satisfies the arc bound by
hypothesis, so by `no_good_unsplittable_real` it must violate the cost bound:
`C < cost i` for every `i`.  Some weight `lam i₀` is positive (they are
nonnegative and sum to `1`), so

`C = ∑ i, lam i * cost i > ∑ i, lam i * C = C`,

a contradiction.  This is the easy direction of the equivalence MSS assert
between their Conjecture 2 and Conjecture 1 (printed p. 397) — the
convex-combination form implies the existential form — which `Statement.lean`
records as not verified there; what is formalized here is its instantiated
contrapositive at the DGG instance. -/
theorem not_convexComb :
    ¬ (∀ I : SSUFInstance ℝ, IsConvexCombinationOfUnsplittable I) := by
  intro h
  obtain ⟨n, lam, P, hlam0, hlam1, hx, hub⟩ := h dggIR
  -- re-spell the hypotheses through the syntactic ℝ-side data
  have hx' : ∀ a : dggG.A, dggXR a = ∑ i, lam i * arcFlow dggDR (P i) a := hx
  have hub' : ∀ i, dggIR.UpperBound (P i) := hub
  -- every witness violates the cost bound
  have hgt : ∀ i, (∑ a : dggG.A, dggCR a * dggXR a)
      < ∑ a : dggG.A, dggCR a * arcFlow dggDR (P i) a := by
    intro i
    by_contra hle
    rw [not_lt] at hle
    have hcb : dggIR.CostBound dggCR (P i) := hle
    exact no_good_unsplittable_real (P i) ⟨hub' i, hcb⟩
  -- cost is linear in the combination
  have key : (∑ a : dggG.A, dggCR a * dggXR a)
      = ∑ i, lam i * ∑ a : dggG.A, dggCR a * arcFlow dggDR (P i) a := by
    calc (∑ a : dggG.A, dggCR a * dggXR a)
        = ∑ a : dggG.A, ∑ i, dggCR a * (lam i * arcFlow dggDR (P i) a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hx' a, Finset.mul_sum]
      _ = ∑ i, ∑ a : dggG.A, dggCR a * (lam i * arcFlow dggDR (P i) a) :=
          Finset.sum_comm
      _ = ∑ i, lam i * ∑ a : dggG.A, dggCR a * arcFlow dggDR (P i) a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  -- some weight is positive, else the weights could not sum to 1
  have hsum : (∑ _i : Fin n, (0 : ℝ)) < ∑ i, lam i := by
    rw [hlam1]
    simp
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_lt_of_sum_lt hsum
  -- the strict convex-combination inequality
  have hlt : (∑ i, lam i * ∑ a : dggG.A, dggCR a * dggXR a)
      < ∑ i, lam i * ∑ a : dggG.A, dggCR a * arcFlow dggDR (P i) a := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hgt i).le (hlam0 i)
    · exact mul_lt_mul_of_pos_left (hgt i₀) hi₀
  have hcollapse : (∑ i, lam i * ∑ a : dggG.A, dggCR a * dggXR a)
      = ∑ a : dggG.A, dggCR a * dggXR a := by
    rw [← Finset.sum_mul, hlam1, one_mul]
  have habs : (∑ a : dggG.A, dggCR a * dggXR a)
      < ∑ a : dggG.A, dggCR a * dggXR a := by
    calc (∑ a : dggG.A, dggCR a * dggXR a)
        = ∑ i, lam i * ∑ a : dggG.A, dggCR a * dggXR a := hcollapse.symm
      _ < ∑ i, lam i * ∑ a : dggG.A, dggCR a * arcFlow dggDR (P i) a := hlt
      _ = ∑ a : dggG.A, dggCR a * dggXR a := key.symm
  exact lt_irrefl _ habs

/-- Refutation of `GoemansConjecture_MSS_convexComb`. -/
theorem not_goemans_MSS_convexComb : ¬ GoemansConjecture_MSS_convexComb :=
  fun h => not_convexComb h

/-- Refutation of `GoemansConjecture_ALM_convexComb` — the same proposition as
`GoemansConjecture_MSS_convexComb`. -/
theorem not_goemans_ALM_convexComb : ¬ GoemansConjecture_ALM_convexComb :=
  fun h => not_convexComb h
