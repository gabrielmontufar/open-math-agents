import OMAStatements.S_mo_297454
import Mathlib
open Real

/-!
With `s = √(1 + x ^ 2)` one has `sin (arctan x) = x / s` and `cos (arctan x) = 1 / s`, so the
double-angle formula gives `2 x / (s * s) = 2 x / (1 + x ^ 2)`. The second identity is the
agreement of the real arctangent with the complex one, which is defined by this logarithm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297454.main := by
  intro x
  constructor
  · have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hs : √ (1 + x ^ 2) * √ (1 + x ^ 2) = 1 + x ^ 2 :=
      mul_self_sqrt hpos.le
    have key : 2 * (x / √ (1 + x ^ 2)) * (1 / √ (1 + x ^ 2)) =
        2 * x / (√ (1 + x ^ 2) * √ (1 + x ^ 2)) := by
      rw [mul_assoc, div_mul_div_comm, mul_one, mul_div_assoc]
    rw [sin_two_mul, sin_arctan, cos_arctan, key, hs]
  · exact Complex.ofReal_arctan x
