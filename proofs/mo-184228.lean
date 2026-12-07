import OMAStatements.S_mo_184228
import Mathlib
open Real

/-!
Taking the logarithm of the heat kernel gives `cost t x y = (x - y)² + t log (2 π t)`. With
`K = t log (2 π t)` the triangle-type inequality fails for the points `0, s, 2 s` as soon as
`2 s² > K + C`, which holds for `s = |K + C| + 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_184228.main := by
  have h1 : ∀ t x y : ℝ, 0 < t →
      OMA.S_mo_184228.cost t x y = (x - y) ^ 2 + t * log (2 * π * t) := by
    intro t x y ht
    have hp : 0 < 2 * π * t := by positivity
    unfold OMA.S_mo_184228.cost OMA.S_mo_184228.heat
    rw [log_div (exp_pos _).ne' (sqrt_pos.mpr hp).ne', log_exp,
      log_sqrt hp.le]
    linear_combination ((x - y) ^ 2) * (mul_inv_cancel₀ ht.ne')
  refine ⟨h1, fun t ht C => ?_⟩
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, 1 ≤ s ∧ t * log (2 * π * t) + C < 2 * s :=
    ⟨|t * log (2 * π * t) + C| + 1,
      by linarith [abs_nonneg (t * log (2 * π * t) + C)],
      by linarith [le_abs_self (t * log (2 * π * t) + C),
        abs_nonneg (t * log (2 * π * t) + C)]⟩
  have hs3 : s ≤ s ^ 2 := by nlinarith
  refine ⟨0, s, 2 * s, ?_⟩
  rw [h1 t _ _ ht, h1 t _ _ ht, h1 t _ _ ht]
  nlinarith
