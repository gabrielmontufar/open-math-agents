import OMAReductions.R_Bugeaud01_problem_10_3_R1_H1_R1
open Real Int

/-! Passing from the inequality for positive integers to the nearest integer. -/
-- Credit: @DTitovAI

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_3_R1_H1_R1.H1 := by
  rintro ⟨k, hk, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast (show 0 < k by omega), ?_⟩
  intro n hn
  have hexp : (1 : ℝ) ≤ exp (n : ℝ) := one_le_exp (Nat.cast_nonneg n)
  have hfloor : (1 : ℤ) ≤ ⌊exp (n : ℝ)⌋ := le_floor.mpr (by simpa using hexp)
  have hround : (1 : ℤ) ≤ round (exp (n : ℝ)) := by
    unfold round
    split_ifs
    · exact hfloor
    · exact hfloor.trans (floor_le_ceil _)
  let m : ℕ := (round (exp (n : ℝ))).toNat
  have hmZ : (m : ℤ) = round (exp (n : ℝ)) := toNat_of_nonneg (by omega)
  have hm : 1 ≤ m := by omega
  have hmR : (m : ℝ) = ((round (exp (n : ℝ)) : ℤ) : ℝ) := by exact_mod_cast hmZ
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [rpow_neg hnpos.le, rpow_natCast, inv_eq_one_div, distToNearestInt, ← hmR]
  exact (div_lt_iff₀ (pow_pos hnpos k)).2 (by simpa [mul_comm] using h n hn m hm)
