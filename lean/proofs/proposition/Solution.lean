import Target
import Mathlib.Tactic.FinCases

/-- The two-element rack from Example 5.4 has a common right translation,
the transposition of its two elements. -/
theorem wishpool_solution : wishpool_target_prop := by
  let right : Fin 2 → Equiv.Perm (Fin 2) := fun _ => Equiv.swap 0 1
  refine ⟨Fin 2, inferInstance, right, Finset.univ, by decide, ?_, ?_, ?_, by decide⟩
  · intro x y z
    rfl
  · intro x y
    by_cases h : x = y
    · exact ⟨1, Subgroup.one_mem _, h⟩
    · refine ⟨right 0, Subgroup.subset_closure ⟨0, rfl⟩, ?_⟩
      fin_cases x <;> fin_cases y <;> first | contradiction | decide
  · refine ⟨?_, ?_⟩
    · intro a ha b hb
      rfl
    · intro D hD hCD
      exact Finset.Subset.antisymm (Finset.subset_univ D) hCD
