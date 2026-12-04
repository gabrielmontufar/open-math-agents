import OMAStatements.S_mo_133708
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_133708.main := by
  intro s hs
  refine summable_of_ratio_test_tendsto_lt_one zero_lt_one (.of_forall fun n => by positivity) ?_
  have := (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine this.congr fun n => ?_
  simp [Nat.factorial_succ]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity)]
  field_simp
