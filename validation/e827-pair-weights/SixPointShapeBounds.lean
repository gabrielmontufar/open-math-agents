module

public import RectangularHyperbolaRadius
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace RichHyperbola

private theorem comparison_of_tie {a b c d s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s)
    (hcd : c < d) (tie : radiusScore a d s = radiusScore b c s) :
    a * (1 + b*s) * (b*c - a*d) < (1 + a*d) * (b-a) := by
  unfold radiusScore at tie
  have raw := (div_eq_div_iff (by positivity : a*d*s ≠ 0)
    (by positivity : b*c*s ≠ 0)).mp tie
  let l := b*(1+a*d)*(1+a*s)
  let r := a*(1+b*c)*(1+b*s)
  have cross : l*(c*(1+d*s)) = r*(d*(1+c*s)) := by
    apply mul_left_cancel₀ hs.ne'
    dsimp only [l, r]
    linear_combination raw
  have ht : 0 < c*(1+d*s) := by positivity
  have hr : 0 < r := by
    dsimp only [r]
    positivity
  have hsmall : c*(1+d*s) < d*(1+c*s) := by nlinarith only [hcd]
  have hprod : r*(c*(1+d*s)) < l*(c*(1+d*s)) := by
    calc
      _ < r*(d*(1+c*s)) := mul_lt_mul_of_pos_left hsmall hr
      _ = _ := cross.symm
  have hrl : r < l := by
    by_contra! he
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right he ht.le)) hprod
  dsimp only [l, r] at hrl
  nlinarith only [hrl]

private theorem tie_bounds_at_scale {a b c d s : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hs : 1 ≤ s)
    (tie : radiusScore a d s = radiusScore b c s) :
    (0 < a*b*d - b*b*c + (b*d-a*d)) ∧
      (0 < a*b*(d-c) + (b-a) - a*b*s*(b*c-a*d)) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb := ha0.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h := comparison_of_tie ha0 hb hc hd hs0 hcd tie
  have hP : b < a*d := calc
    b < d := hbc.trans hcd
    _ ≤ a*d := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hd.le]
  have hcoef : (1+a*d)*b < (1+b*s)*(a*d) := by
    nlinarith only [hP, mul_nonneg (show 0 ≤ a*d*b by positivity) (sub_nonneg.mpr hs)]
  have hba : 0 < b-a := sub_pos.mpr hab
  have hfactor : 0 < 1+b*s := by positivity
  have hmul : a*b*(b*c-a*d)*(1+b*s) < (a*d)*(b-a)*(1+b*s) := calc
    _ = (a*(1+b*s)*(b*c-a*d))*b := by ring
    _ < ((1+a*d)*(b-a))*b := mul_lt_mul_of_pos_right h hb
    _ = ((1+a*d)*b)*(b-a) := by ring
    _ < ((1+b*s)*(a*d))*(b-a) := mul_lt_mul_of_pos_right hcoef hba
    _ = _ := by ring
  have hratio : a*b*(b*c-a*d) < (a*d)*(b-a) := by
    by_contra! he
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right he hfactor.le)) hmul
  constructor
  · apply pos_of_mul_pos_right (a := a) _ ha0.le
    nlinarith only [hratio]
  · nlinarith only [h]

/-- The product ratio of a tied quartet is strictly below two minus the
reciprocal of its second squared coordinate. -/
theorem tied_product_ratio_lt {a b c d s : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hs : 1 ≤ s)
    (tie : radiusScore a d s = radiusScore b c s) : b*c/(a*d) < 2-b⁻¹ := by
  have a0 : 0 < a := zero_lt_one.trans_le ha
  have b0 := a0.trans hab
  have d0 := b0.trans (hbc.trans hcd)
  have positive := (tie_bounds_at_scale ha hab hbc hcd hs tie).1
  have hExtra : 0 ≤ (a-1)*b*d := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) b0.le) d0.le
  have identity : ((2-b⁻¹)*(a*d)-b*c)*b = (a*b*d-b*b*c+(b*d-a*d)) + (a-1)*b*d := by
    field_simp [b0.ne'] <;> ring
  have h : 0 < ((2-b⁻¹)*(a*d)-b*c)*b := by
    rw [identity]
    exact add_pos_of_pos_of_nonneg positive hExtra
  apply (div_lt_iff₀ (mul_pos a0 d0)).2
  exact sub_pos.mp (pos_of_mul_pos_right h b0.le)

/-- Two rows used in the six-point shape certificates follow from a radius tie. -/
theorem tie_shape_ratio_and_difference {t a b c d s : ℝ}
    (ht : 1 ≤ t) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hscaledA : 1 ≤ t*a) (hscaledS : 1 ≤ t*s)
    (tie : radiusScore (t*a) (t*d) (t*s) = radiusScore (t*b) (t*c) (t*s)) :
    (0 < (a*b*d-b*b*c) + (b*d-a*d)) ∧
      (0 < a*b*(d-c) + (b-a) - a*b*s*(b*c-a*d)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hb := ha.trans hab
  have hd := hb.trans (hbc.trans hcd)
  have hscaled := tie_bounds_at_scale hscaledA
    (mul_lt_mul_of_pos_left hab ht0) (mul_lt_mul_of_pos_left hbc ht0)
    (mul_lt_mul_of_pos_left hcd ht0) hscaledS tie
  constructor
  · let R := a*b*d-b*b*c
    let S := b*d-a*d
    have hh : 0 < t^2*(t*R+S) := by
      dsimp only [R, S]
      convert hscaled.1 using 1 <;> ring
    have hpos := pos_of_mul_pos_right hh (sq_nonneg t)
    change 0 < R+S
    by_cases hR : 0 ≤ R
    · apply add_pos_of_nonneg_of_pos hR
      dsimp only [S]
      nlinarith only [mul_pos (sub_pos.mpr hab) hd]
    · have hle := mul_le_mul_of_nonpos_right ht (le_of_not_ge hR)
      linarith only [hpos, hle]
  · let A := a*b*(d-c)
    let B := b-a
    let C := a*b*s*(b*c-a*d)
    let u := t^2
    have hh : 0 < t*(u*A+B-u^2*C) := by
      dsimp only [A, B, C, u]
      convert hscaled.2 using 1 <;> ring
    have hpos := pos_of_mul_pos_right hh ht0.le
    have hu : 1 ≤ u := by
      dsimp only [u]
      nlinarith only [ht, mul_nonneg (sub_nonneg.mpr ht) ht0.le]
    have hu0 : 0 ≤ u := zero_le_one.trans hu
    have hsq : u ≤ u^2 := by nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr hu)]
    have hA : 0 ≤ A := by
      dsimp only [A]
      exact mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hcd.le)
    have hB : 0 ≤ B := sub_nonneg.mpr hab.le
    have hle : u*A+B-u^2*C ≤ u^2*(A+B-C) := by
      have hA' := mul_le_mul_of_nonneg_right hsq hA
      have hB' := mul_le_mul_of_nonneg_right (hu.trans hsq) hB
      nlinarith only [hA', hB']
    exact pos_of_mul_pos_right (hpos.trans_le hle) (sq_nonneg u)

end RichHyperbola
