import OMAStatements.S_mo_355623
import Mathlib
open Real Complex Matrix


open OMA.S_mo_355623

theorem OMA.solution : type_of% @OMA.S_mo_355623.main := by
  intro f p k hp hf
  have hnorm_real : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := by
    intro r
    have h : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_ofReal]
      ring
    calc
      ‖(r : ℂ)‖ = √ (‖(r : ℂ)‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
      _ = √ (r ^ 2) := by rw [h]
      _ = |r| := sqrt_sq_eq_abs r
  have hω : omega f p - star (omega f p) = Complex.I * (√ p : ℂ) := by
    simp [omega]
    ring
  have hdetNum : detNum f p k = (f : ℂ)^3 * (omega f p - star (omega f p)) := by
    simp [detNum, det_fin_two]
    ring
  have hdetDen : detDen f p = (f : ℂ) * (omega f p - star (omega f p)) := by
    simp [detDen, det_fin_two]
    ring
  rw [hdetNum, hdetDen, hω]
  have hnorm_num : ‖(f : ℂ)^3 * (Complex.I * (√ p : ℂ))‖ = |f|^3 * √ p := by
    rw [norm_mul, norm_pow, hnorm_real f, norm_mul, norm_I, one_mul,
      hnorm_real (√ p), abs_of_nonneg (sqrt_nonneg p)]
  have hnorm_den : ‖(f : ℂ) * (Complex.I * (√ p : ℂ))‖ = |f| * √ p := by
    rw [norm_mul, hnorm_real f, norm_mul, norm_I, one_mul,
      hnorm_real (√ p), abs_of_nonneg (sqrt_nonneg p)]
  rw [hnorm_num, hnorm_den]
  have hs : 0 < √ p := sqrt_pos.mpr hp
  have hsne : √ p ≠ 0 := ne_of_gt hs
  have habsf : |f| ≠ 0 := abs_ne_zero.mpr hf
  have hprod : |f| * √ p ≠ 0 := mul_ne_zero habsf hsne
  have hratio : (|f|^3 * √ p) / (|f| * √ p) = |f|^2 := by
    rw [div_eq_iff hprod]
    ring
  rw [hratio]
  have hsq : |f|^2 = f^2 := by rw [sq_abs]
  rw [hsq]
  have hf2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf
  simpa [one_div] using inv_mul_cancel₀ hf2
