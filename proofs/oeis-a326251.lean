import OMAStatements.S_oeis_a326251
open Finset

open OMA.S_oeis_a326251

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326251.main) := by
  classical
  intro h
  let g : Digraph 4 := {(0, 3), (1, 2)}
  have hnc : Noncrossing g := by
    intro e he f hf
    simp only [g, mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> unfold Crosses <;> decide
  have hnest : ¬ Nonnesting g := by
    intro hn
    exact hn (0, 3) (by simp [g]) (1, 2) (by simp [g]) (by unfold Nests; decide)
  have hsub : noncrossingNonnestingGraphs 4 ⊂ noncrossingGraphs 4 := by
    apply lt_of_le_of_ne
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
    · intro heq
      have hg : g ∈ noncrossingGraphs 4 :=
        mem_filter.mpr ⟨mem_univ g, hnc⟩
      rw [← heq] at hg
      exact hnest (mem_filter.mp hg).2.2
  exact (card_lt_card hsub).ne (h 4).symm
