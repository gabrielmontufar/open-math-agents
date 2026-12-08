import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1
open Real

-- Credit: @DTitovAI

open Filter

theorem OMA.solution :
    OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1.H1 := by
  rintro ⟨C, N, hC, h⟩
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hCpos : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let K : ℝ := C / log 2
  have hK : 0 < K := div_pos hCpos hlog₂
  have hKroot : 0 < √ K := sqrt_pos.2 hK
  refine ⟨(√ K)⁻¹, inv_pos.mpr hKroot, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn₂ : 2 ≤ n := (le_max_right N 2).trans hn
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < log (n : ℝ) := log_pos hn₁
  have hlog_le : (Nat.log 2 n : ℝ) ≤ log (n : ℝ) / log 2 := by
    apply (le_div_iff₀ hlog₂).2
    have hpow_nat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow_nat
    have hpow_pos : 0 < (2 : ℝ) ^ Nat.log 2 n := by positivity
    simpa only [log_pow] using log_le_log hpow_pos hpow
  let d := minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n)
  have hnat : n ^ 2 ≤ C * Nat.log 2 n * d ^ 2 := h n ((le_max_left N 2).trans hn)
  have hreal : (n : ℝ) ^ 2 ≤ (C : ℝ) * (Nat.log 2 n : ℝ) * (d : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hquad : (n : ℝ) ^ 2 ≤ K * log (n : ℝ) * (d : ℝ) ^ 2 := calc
    (n : ℝ) ^ 2 ≤ (C : ℝ) * (Nat.log 2 n : ℝ) * (d : ℝ) ^ 2 := hreal
    _ ≤ (C : ℝ) * (log (n : ℝ) / log 2) * (d : ℝ) ^ 2 := by gcongr
    _ = K * log (n : ℝ) * (d : ℝ) ^ 2 := by dsimp [K]; ring
  have hroot : (n : ℝ) ≤ √ K * √ (log (n : ℝ)) * (d : ℝ) := by
    have hs := sqrt_le_sqrt hquad
    rwa [sqrt_sq (by positivity : 0 ≤ (n : ℝ)),
      sqrt_mul (mul_nonneg hK.le hlogn.le), sqrt_mul hK.le,
      sqrt_sq (by positivity : 0 ≤ (d : ℝ))] at hs
  have hdiv : (n : ℝ) / √ (log (n : ℝ)) ≤ √ K * (d : ℝ) := by
    apply (div_le_iff₀ (sqrt_pos.2 hlogn)).2
    simpa only [mul_right_comm] using hroot
  change (√ K)⁻¹ * ((n : ℝ) / √ (log (n : ℝ))) ≤ (d : ℝ)
  calc
    (√ K)⁻¹ * ((n : ℝ) / √ (log (n : ℝ))) ≤
        (√ K)⁻¹ * (√ K * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hKroot.le)
    _ = (d : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hKroot.ne', one_mul]
