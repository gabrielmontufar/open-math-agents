import OMAStatements.S_mo_227954
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_227954.main := by
  intro n k g weight hw
  have hmin : ∀ t, ∃ i : Fin (k+1), ∀ v, g t i ≤ g t v := by
    intro t
    obtain ⟨i, _, hi⟩ := exists_min_image univ (g t) univ_nonempty
    exact ⟨i, fun v => hi v (mem_univ v)⟩
  choose u hu using hmin
  refine ⟨u, hu, fun v => ?_⟩
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (hu t (v t)) (hw t)
