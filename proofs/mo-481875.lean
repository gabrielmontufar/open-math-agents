import OMAStatements.S_mo_481875
import Mathlib
open Real

namespace OMA.S_mo_481875

private theorem w_main :
    2 ^ 6 * (√ ((5 + √ 29) / 2) ^ (12 : ℤ) +
      √ ((5 + √ 29) / 2) ^ (-12 : ℤ)) ^ 2 = (396 : ℝ) ^ 4 := by
  set s : ℝ := √ 29
  have hs2 : s ^ 2 = 29 := sq_sqrt (by norm_num)
  have hs_pos : 0 ≤ s := sqrt_nonneg 29
  set u : ℝ := (5 + s) / 2
  set v : ℝ := (s - 5) / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have huv : u * v = 1 := by
    dsimp [u, v]
    linear_combination hs2 / 4
  have hg2 : √ u ^ 2 = u := sq_sqrt hu_pos.le
  have h12 : √ u ^ (12 : ℤ) = u ^ 6 := by
    have hnat : √ u ^ (12 : ℤ) = √ u ^ (12 : ℕ) := zpow_natCast _ 12
    rw [hnat, show (12 : ℕ) = 2 * 6 by rfl, pow_mul, hg2]
  have hm12 : √ u ^ (-12 : ℤ) = v ^ 6 := by
    rw [zpow_neg, h12]
    have hinv : u⁻¹ = v := inv_eq_of_mul_eq_one_right huv
    rw [← inv_pow, hinv]
  rw [h12, hm12]
  have hsum2 : u ^ 2 + v ^ 2 = 27 := by
    have hdiff : u - v = 5 := by dsimp [u, v]; ring
    linear_combination (u - v + 5) * hdiff + 2 * huv
  have hsum6 : u ^ 6 + v ^ 6 = 19602 := by
    have h1 : (u ^ 2 + v ^ 2) ^ 3 = u ^ 6 + v ^ 6 + 3 * (u * v) ^ 2 * (u ^ 2 + v ^ 2) := by ring
    rw [hsum2, huv] at h1
    linarith
  rw [hsum6]
  norm_num

end OMA.S_mo_481875

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := OMA.S_mo_481875.w_main
