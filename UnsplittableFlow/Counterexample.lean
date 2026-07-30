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
