import OMAReductions.R_GapConjecture_gap_conjecture_R1
open Real
-- Credit: @LordMike

/-!
Exponential growth beats exp(sqrt n): take C = 1. If c > 1 and n ≥ (1 / log c) ^ 2, then
sqrt n * log c ≥ 1, so sqrt n ≤ sqrt n * sqrt n * log c = n * log c, and
exp(sqrt n) ≤ exp(n * log c) = c ^ n ≤ GrowthFunction S n.
-/

open Filter GromovPolynomialGrowth in
theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R1.H1 := by
  intro G _ S _ _ _ hexp
  obtain ⟨c, hc, hev⟩ := hexp
  refine ⟨1, one_pos, ?_⟩
  have hl : 0 < log c := log_pos hc
  filter_upwards [hev, eventually_ge_atTop ⌈(1 / log c) ^ 2⌉₊] with n hn hN
  rw [one_mul]
  refine le_trans ?_ hn
  rw [← rpow_natCast, rpow_def_of_pos (by linarith)]
  apply exp_le_exp.mpr
  have hN' : (1 / log c) ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hN
  have hs : 0 ≤ √ n := sqrt_nonneg _
  have hsq : √ n * √ n = n := mul_self_sqrt (Nat.cast_nonneg _)
  have h1 : 1 / log c ≤ √ n := by
    rw [← sqrt_sq (le_of_lt (one_div_pos.mpr hl))]
    exact sqrt_le_sqrt hN'
  have h2 : 1 ≤ √ n * log c := by
    rw [div_le_iff₀ hl] at h1
    linarith
  nlinarith [mul_nonneg hs (sub_nonneg.mpr h2)]
