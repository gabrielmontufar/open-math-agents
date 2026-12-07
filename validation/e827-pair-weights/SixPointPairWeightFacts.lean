import RectangularHyperbolaRadius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RichHyperbola

/-- The logarithmic contribution of a pair with product `p` to a triangle score. -/
noncomputable def pairLogWeight (p : ℝ) : ℝ := Real.log (1 + p) - Real.log p / 2

theorem log_radiusScore_pair_sum {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (radiusScore a b c) =
      pairLogWeight (a*b) + pairLogWeight (a*c) + pairLogWeight (b*c) := by
  have hab : 1+a*b ≠ 0 := by positivity
  have hac : 1+a*c ≠ 0 := by positivity
  have hbc : 1+b*c ≠ 0 := by positivity
  unfold radiusScore pairLogWeight
  rw [Real.log_div (mul_ne_zero (mul_ne_zero hab hac) hbc)
      (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'),
    Real.log_mul (mul_ne_zero hab hac) hbc, Real.log_mul hab hac,
    Real.log_mul (mul_ne_zero ha.ne' hb.ne') hc.ne', Real.log_mul ha.ne' hb.ne',
    Real.log_mul ha.ne' hc.ne', Real.log_mul hb.ne' hc.ne']
  ring

private theorem twice_pairLogWeight {p : ℝ} (hp : 0 < p) :
    2 * pairLogWeight p = Real.log ((1+p)^2/p) := by
  unfold pairLogWeight
  rw [Real.log_div (by positivity : (1+p)^2 ≠ 0) hp.ne', Real.log_pow]
  ring

theorem pairLogWeight_strict {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    pairLogWeight a < pairLogWeight b := by
  have a0 := zero_lt_one.trans_le ha
  have b0 := a0.trans hab
  have ab : 1 < a*b := calc
    1 < b := ha.trans_lt hab
    _ ≤ a*b := by simpa using mul_le_mul_of_nonneg_right ha b0.le
  have numerator : 0 < (b-a)*(a*b-1) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr ab)
  have diff : (1+b)^2/b - (1+a)^2/a = (b-a)*(a*b-1)/(a*b) := by
    field_simp [a0.ne', b0.ne'] <;> ring
  have h : (1+a)^2/a < (1+b)^2/b := by
    apply sub_pos.mp
    rw [diff]
    exact div_pos numerator (mul_pos a0 b0)
  have logs := Real.log_lt_log (by positivity : 0 < (1+a)^2/a) h
  rw [← twice_pairLogWeight a0, ← twice_pairLogWeight b0] at logs
  linarith only [logs]

theorem pairLogWeight_mono {a b : ℝ} (ha : 1 ≤ a) (h : a ≤ b) :
    pairLogWeight a ≤ pairLogWeight b := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (pairLogWeight_strict ha h).le
  · exact le_rfl

private theorem pairLogWeight_step {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    pairLogWeight (a*r) - pairLogWeight a = Real.log ((1+a*r)/(1+a)) - Real.log r / 2 := by
  unfold pairLogWeight
  rw [Real.log_mul ha.ne' hr.ne',
    Real.log_div (by positivity : 1+a*r ≠ 0) (by positivity : 1+a ≠ 0)]
  ring

private theorem pairLogWeight_step_strict {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : 1 < r) :
    pairLogWeight (a*r) - pairLogWeight a < pairLogWeight (b*r) - pairLogWeight b := by
  have hb := ha.trans hab
  have r0 := zero_lt_one.trans hr
  have inequality : (1+a*r)/(1+a) < (1+b*r)/(1+b) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 1+a) (by positivity : 0 < 1+b)).2
    nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hr)]
  have hlog := Real.log_lt_log (by positivity : 0 < (1+a*r)/(1+a)) inequality
  rw [pairLogWeight_step ha r0, pairLogWeight_step hb r0]
  exact sub_lt_sub_right hlog _

/-- A logarithmic pair-weight increment grows with its starting product and
with its endpoint-to-start ratio. At least one comparison must be strict. -/
theorem pairLogWeight_increment_strict {a b c d : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hac : a ≤ c) (ratios : b/a ≤ d/c)
    (strict : a < c ∨ b/a < d/c) :
    pairLogWeight b - pairLogWeight a < pairLogWeight d - pairLogWeight c := by
  have a0 := zero_lt_one.trans_le ha
  have c1 := ha.trans hac
  have c0 := zero_lt_one.trans_le c1
  let r := b/a
  have r1 : 1 < r := (lt_div_iff₀ a0).2 (by simpa using hab)
  have start : a*r = b := by
    dsimp only [r]
    field_simp [a0.ne']
  have finish : c*r ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ c0).1 ratios
  have cr1 : 1 ≤ c*r := c1.trans (by simpa using mul_le_mul_of_nonneg_left r1.le c0.le)
  rw [← start]
  rcases strict with base | ratio
  · exact (pairLogWeight_step_strict a0 base r1).trans_le
      (sub_le_sub_right (pairLogWeight_mono cr1 finish) _)
  · have step : pairLogWeight (a*r) - pairLogWeight a ≤ pairLogWeight (c*r) - pairLogWeight c := by
      rcases lt_or_eq_of_le hac with h | h
      · exact (pairLogWeight_step_strict a0 h r1).le
      · rw [h]
    have hc_r : c*r < d := by
      rw [mul_comm]
      exact (lt_div_iff₀ c0).1 ratio
    exact step.trans_lt (sub_lt_sub_right (pairLogWeight_strict cr1 hc_r) _)

/-- A product-order certificate may be expressed in logarithms of the products. -/
theorem pairLogWeight_lt_of_log {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : Real.log a < Real.log b) : pairLogWeight a < pairLogWeight b :=
  pairLogWeight_strict ha ((Real.log_lt_log_iff (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb)).1 h)

theorem pairLogWeight_increment_of_logs {a b c d : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (interval : Real.log a < Real.log b) (base : Real.log a ≤ Real.log c)
    (ratio : Real.log b - Real.log a ≤ Real.log d - Real.log c)
    (strict : Real.log a < Real.log c ∨ Real.log b - Real.log a < Real.log d - Real.log c) :
    pairLogWeight b - pairLogWeight a < pairLogWeight d - pairLogWeight c := by
  have a0 := zero_lt_one.trans_le ha
  have b0 := zero_lt_one.trans_le hb
  have c0 := zero_lt_one.trans_le hc
  have d0 := zero_lt_one.trans_le hd
  have logRatioLe : Real.log (b/a) ≤ Real.log (d/c) := by
    simpa only [Real.log_div b0.ne' a0.ne', Real.log_div d0.ne' c0.ne'] using ratio
  have ratioLe := (Real.log_le_log_iff (div_pos b0 a0) (div_pos d0 c0)).1 logRatioLe
  apply pairLogWeight_increment_strict ha ((Real.log_lt_log_iff a0 b0).1 interval)
    ((Real.log_le_log_iff a0 c0).1 base) ratioLe
  rcases strict with h | h
  · exact Or.inl ((Real.log_lt_log_iff a0 c0).1 h)
  · have logRatioLt : Real.log (b/a) < Real.log (d/c) := by
      simpa only [Real.log_div b0.ne' a0.ne', Real.log_div d0.ne' c0.ne'] using h
    exact Or.inr ((Real.log_lt_log_iff (div_pos b0 a0) (div_pos d0 c0)).1 logRatioLt)

end RichHyperbola
