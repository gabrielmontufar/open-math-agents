import OMAReductions.R_Erdos359_erdos_359_parts_i_R2
import Mathlib
open Real

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_i_R2.H1 := by
  intro h A hA
  have key : Tendsto (fun u : ℝ => u / log u) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    have hb := isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (|M| + 1) by positivity)
    filter_upwards [hb, eventually_gt_atTop (exp 1)] with u hu hue
    have hu0 : 0 < u := lt_trans (exp_pos 1) hue
    have hlog : 1 < log u := by
      rw [lt_log_iff_exp_lt hu0]; exact hue
    rw [norm_of_nonneg (by linarith), id, norm_of_nonneg hu0.le] at hu
    have hM1 : 0 < |M| + 1 := by positivity
    have hu' : (|M| + 1) * log u ≤ u := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM1] at hu
      linarith
    rw [le_div_iff₀ (by linarith)]
    nlinarith [le_abs_self M]
  have hg : Tendsto (fun k : ℕ => log k / log (log k)) atTop atTop :=
    key.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hk : (fun k : ℕ => (k : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ)) := IsEquivalent.refl
  have hdiv := (h A hA).div hk
  have hcongr : (fun k : ℕ => (A k : ℝ)) / (fun k : ℕ => (k : ℝ)) ~[atTop]
      (fun k : ℕ => log k / log (log k)) := by
    refine hdiv.congr_right ?_
    filter_upwards [eventually_ne_atTop 0] with k hk0
    have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    simp only [Pi.div_apply]
    field_simp
  exact hcongr.symm.tendsto_atTop hg
