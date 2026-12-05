import OMAStatements.S_mo_220076
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_220076.main := fun X r C R hr hC hR => by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 ((Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hr)).eventually (ge_mem_nhds (div_pos (by linarith) (by linarith) : (0:ℝ) < -r / (8 * (C + 1)))))
  refine ⟨max T 0, le_max_right _ _, fun t ht x => ?_⟩
  have a := (le_abs_self _).trans (hR t (le_of_max_le_right ht) x)
  have : C * Real.exp (r * t) ≤ -r / 8 := calc
    _ ≤ (C + 1) * (-r / (8 * (C + 1))) := mul_le_mul (by linarith) (hT t (le_of_max_le_left ht)) (Real.exp_pos _).le (by linarith)
    _ = -r / 8 := by field_simp
  exact ⟨by linarith, fun q h d l hq hh hd => by nlinarith⟩
