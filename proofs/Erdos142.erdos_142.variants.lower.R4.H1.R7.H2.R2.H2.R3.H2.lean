import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3
open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H2 := by
  intro p x hp hx
  have g : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have c : exp 1 < (p : ℝ) := lt_of_lt_of_le (lt_trans exp_one_lt_d9 (by norm_num)) g
  have a : (0 : ℝ) < (p : ℝ) := by linarith
  have d : 1 < log (p : ℝ) := (lt_log_iff_exp_lt a).mpr c
  have e : x ≤ (p : ℝ) / log (p : ℝ) ^ (3 : ℝ) := by
    have h := (div_le_iff₀ a).mp hx
    linarith [show (1 / log (p : ℝ) ^ (3 : ℝ)) * (p : ℝ) = (p : ℝ) / log (p : ℝ) ^ (3 : ℝ) by ring]
  have f : log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ log (p : ℝ) ^ (3 : ℝ) :=
    rpow_le_rpow_of_exponent_le d.le (by norm_num)
  have b : 0 < log (p : ℝ) ^ (1 + (1 : ℝ)) := rpow_pos_of_pos (by linarith) _
  exact e.trans (div_le_div_of_nonneg_left a.le b f)
