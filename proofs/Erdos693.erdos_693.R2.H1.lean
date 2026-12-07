import OMAReductions.R_Erdos693_erdos_693_R2
import Mathlib
open Real

open Filter

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨2 * C, fun k hk => ?_⟩
  obtain ⟨N, hN⟩ := hC k hk
  rw [eventually_atTop]
  refine ⟨max N 8, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  intro x y hxy
  have hgap := hN n hnN x y hxy
  have hlt : x < y := hxy.2.2.1
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl2' : 0.69 < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hln : 3 * log 2 ≤ log n := by
    rw [← log_rpow (by norm_num)]
    apply log_le_log (by norm_num)
    have : (8:ℝ) ≤ n := by exact_mod_cast hn8
    norm_num
    linarith
  have hlnpos : 0 < log n := by linarith
  have hL : ((Nat.log 2 n : ℕ) : ℝ) ≤ log n / log 2 := by
    have := natLog_le_logb n 2
    simpa [logb] using this
  have hL2 : log n / log 2 ≤ log n ^ 2 := by
    rw [div_le_iff₀ hl2, sq]
    have : 1 ≤ log n * log 2 := by nlinarith
    nlinarith
  have hcast : ((y - x : ℕ) : ℝ) = (y : ℝ) - x := by
    rw [Nat.cast_sub hlt.le]
  calc (y : ℝ) - x = ((y - x : ℕ) : ℝ) := hcast.symm
    _ ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ C := by exact_mod_cast hgap
    _ ≤ (log n ^ 2) ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) (hL.trans hL2) C
    _ = log n ^ (2 * C) := by rw [← pow_mul]
