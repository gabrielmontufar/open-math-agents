import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3
open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3.H2 := by
  intro p x hp hx
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp1 : exp 1 < (p : ℝ) := lt_of_lt_of_le (lt_trans exp_one_lt_d9 (by norm_num)) hpR
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog1 : 1 < log (p : ℝ) := (lt_log_iff_exp_lt hp_pos).mpr hexp1
  have hx_le : x ≤ (p : ℝ) / log (p : ℝ) ^ (3 : ℝ) := by
    have h1 := (div_le_iff₀ hp_pos).mp hx
    grind
  have hpow : log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ log (p : ℝ) ^ (3 : ℝ) :=
    rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
  have hden_pos : 0 < log (p : ℝ) ^ (1 + (1 : ℝ)) := rpow_pos_of_pos (by linarith) _
  exact hx_le.trans (div_le_div_of_nonneg_left hp_pos.le hden_pos hpow)
