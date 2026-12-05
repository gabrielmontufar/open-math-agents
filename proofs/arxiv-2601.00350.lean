import OMAStatements.S_arxiv_2601_00350
import Mathlib
open OMA.S_arxiv_2601_00350
open scoped NNReal
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_00350.main) := fun h => by
  obtain ⟨ψ, hψ, ho⟩ := h.1 Bool inferInstance inferInstance (fun _ => 1) (fun _ u => min (u : ℝ) 1) monotone_const (fun _ _ => one_pos) fun _ u => ⟨by positivity, min_le_right _ _⟩
  have s := (hψ.2 1).2
  rw [tsum_fintype, Fintype.sum_bool] at s
  obtain ⟨x₀, hx⟩ : ∃ x₀ : Bool, (ψ x₀ 1 : ℝ) ≤ 1 / 2 := by
    by_cases h : (ψ false 1 : ℝ) ≤ 1 / 2
    exacts [⟨false, h⟩, ⟨true, by push_cast at s; linarith⟩]
  have := ho x₀ 1 (fun x _ => if x = x₀ then 1 else 0) ⟨fun _ => monotone_const, fun t => ⟨(hasSum_fintype _).summable, by rw [tsum_fintype, Fintype.sum_bool]; cases x₀ <;> simp⟩⟩
  simp at this; linarith [min_le_left (ψ x₀ 1 : ℝ) 1]
