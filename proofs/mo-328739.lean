import OMAStatements.S_mo_328739
import Mathlib
open Real
open OMA.S_mo_328739

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328739.main) := by
  intro h
  have hcase := (h 1 2 (fun _ => 0) (fun _ => (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by intro i; norm_num) (by norm_num [Fin.sum_univ_two])).1
    (1 / 2) (by norm_num) (by norm_num)
  have hroot : (4 / 3 : ℝ) < √ 2 := by
    have hsq := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hnonneg := sqrt_nonneg 2
    nlinarith
  have hinv : (√ 2)⁻¹ < (3 / 4 : ℝ) := by
    rw [inv_eq_one_div, div_lt_iff₀ (sqrt_pos.2 (by norm_num))]
    nlinarith
  norm_num [weightedVisits, visits, priorNorm, Fin.sum_univ_one, Fin.sum_univ_two,
    rpow_two, ← sqrt_eq_rpow] at hcase
  nlinarith