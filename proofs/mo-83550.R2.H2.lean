import OMAReductions.R_mo_83550_R2
open Real

theorem OMA.solution : OMA.R_mo_83550_R2.H2 := by
  intro x
  let z := round x
  let y := π * (x - (z : ℝ))
  have hy : |y| = π * |x - (z : ℝ)| := by
    rw [abs_mul, abs_of_pos pi_pos]
  have hhalf : |y| ≤ π / 2 := by
    rw [hy, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le
  have hs : |sin y| = |sin (π * x)| := by
    rw [show y = π * x - (z : ℝ) * π by dsimp [y]; ring,
      sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h := mul_abs_le_abs_sin hhalf
  rw [hy, hs] at h
  calc
    2 * |x - (z : ℝ)| = 2 / π * (π * |x - (z : ℝ)|) := by field_simp
    _ ≤ _ := h
