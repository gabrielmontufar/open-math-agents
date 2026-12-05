import OMAStatements.S_mo_236297
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_236297.main := fun h => by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : √2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have key (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) / 3 ≤ n * Int.fract (n * √2) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Int.fract]
    set m := ⌊(n : ℝ) * √2⌋
    have h1 : (m : ℝ) ≤ n * √2 := Int.floor_le _
    have h0 : (0 : ℝ) ≤ m := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
    have hlt : (m : ℝ) < n * √2 := h1.lt_of_ne ((irrational_sqrt_two.natCast_mul (by omega)).ne_int m).symm
    have : m ^ 2 + 1 ≤ 2 * (n : ℤ) ^ 2 := by have : m ^ 2 < 2 * (n : ℤ) ^ 2 := (by exact_mod_cast (by nlinarith : (m : ℝ) ^ 2 < 2 * n ^ 2)); omega
    have : (m : ℝ) ^ 2 + 1 ≤ 2 * n ^ 2 := by exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left (show n * √2 + m ≤ 3 * n by nlinarith) (sub_nonneg.2 h1)]
  obtain ⟨n, hn⟩ := h √2 irrational_sqrt_two (1 / 10) (by norm_num) (1 / 20) (by norm_num)
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · norm_num at hn
  · linarith [key n hn1, (abs_lt.1 hn).2]
