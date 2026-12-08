-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R1.H1.R1.H2.R2.H1
-- Credit: @filandra (clone of merged proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3.R2.H1)

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2
import Mathlib
open Real
-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3.R2
-- Credit: @weed1231

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2.H1 := by
  intro C c A hc hA
  have hlog : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hX : Tendsto (fun N : ℕ => log (log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA).comp hlog
  have hY : Tendsto (fun N : ℕ => (c / 2) * log (log (N : ℝ)) ^ A) atTop atTop :=
    hX.const_mul_atTop (by positivity)
  have hE : Tendsto (fun N : ℕ => exp ((c / 2) * log (log (N : ℝ)) ^ A)) atTop atTop :=
    tendsto_exp_atTop.comp hY
  filter_upwards [hE.eventually_ge_atTop (max C 1)] with N hN
  set X := log (log (N : ℝ)) ^ A
  have hp0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsplit : exp (-c * X) = exp (-(c / 2) * X) * exp (-(c / 2) * X) := by
    rw [← exp_add]; ring_nf
  have hinv : exp (-(c / 2) * X) * exp ((c / 2) * X) = 1 := by
    rw [← exp_add]; ring_nf; simp
  have hCle : C ≤ exp ((c / 2) * X) := le_trans (le_max_left _ _) hN
  have hpos : 0 < exp (-(c / 2) * X) := exp_pos _
  have key : C * exp (-(c / 2) * X) ≤ 1 := by
    calc C * exp (-(c / 2) * X) ≤ exp ((c / 2) * X) * exp (-(c / 2) * X) :=
          mul_le_mul_of_nonneg_right hCle hpos.le
      _ = 1 := by rw [mul_comm]; exact hinv
  rw [hsplit]
  have hq : 0 ≤ (N : ℝ) * exp (-(c / 2) * X) := mul_nonneg hp0 hpos.le
  calc C * (N : ℝ) * (exp (-(c / 2) * X) * exp (-(c / 2) * X))
        = ((N : ℝ) * exp (-(c / 2) * X)) * (C * exp (-(c / 2) * X)) := by ring
    _ ≤ ((N : ℝ) * exp (-(c / 2) * X)) * 1 := mul_le_mul_of_nonneg_left key hq
    _ = (N : ℝ) * exp (-(c / 2) * X) := by ring
