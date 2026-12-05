import OMAStatements.S_mo_133450
import Mathlib
open Real


lemma hs (x : ℝ) :
    exp (x ^ 2) =
      (1 / √ (4 * π)) * ∫ u : ℝ, exp (-(u ^ 2) / 4 - x * u) := by
  have h : ∀ u : ℝ, exp (-(u ^ 2) / 4 - x * u) =
      exp (x ^ 2) * exp (-(1 / 4 : ℝ) * (u + 2 * x) ^ 2) := by
    intro u
    rw [← exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add_right_eq_self (fun v : ℝ => exp (-(1 / 4 : ℝ) * v ^ 2))
    (2 * x)]
  rw [integral_gaussian]
  have h4 : π / (1 / 4 : ℝ) = 4 * π := by ring
  rw [h4]
  have hpos : 0 < √ (4 * π) := sqrt_pos.2 (by positivity)
  field_simp


theorem OMA.solution : type_of% @OMA.S_mo_133450.main := hs
