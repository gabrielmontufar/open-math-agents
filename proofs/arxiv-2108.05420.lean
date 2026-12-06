import OMAStatements.S_arxiv_2108_05420
import Mathlib
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420.main := by
  intro E k hk
  have hsum : ∑ i ∈ range k, OMA.S_arxiv_2108_05420.stepError E i = E k - E 0 := by
    unfold OMA.S_arxiv_2108_05420.stepError
    exact sum_range_sub E k
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]; ring
  · rw [← hsum]; exact abs_sum_le_sum_abs _ _
  · have h := sum_le_card_nsmul (range k)
      (fun i => |OMA.S_arxiv_2108_05420.stepError E i|)
      (OMA.S_arxiv_2108_05420.maxStepError E k hk) (by
        intro i hi
        unfold OMA.S_arxiv_2108_05420.maxStepError
        exact le_max' _ _ (mem_image_of_mem (fun j => |OMA.S_arxiv_2108_05420.stepError E j|) hi))
    rw [card_range, nsmul_eq_mul] at h
    exact h
