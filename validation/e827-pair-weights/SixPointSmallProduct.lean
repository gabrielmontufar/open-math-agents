import SixPointPairSemantics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RichHyperbola

private noncomputable def logCorrection (p : ℝ) : ℝ := Real.log (1+p) - Real.log p

private theorem logCorrection_as_log_inv {p : ℝ} (hp : 0 < p) :
    logCorrection p = Real.log (1+p⁻¹) := by
  unfold logCorrection
  rw [← Real.log_div (by positivity : 1+p ≠ 0) hp.ne']
  congr 1
  field_simp [hp.ne'] <;> ring

private theorem logCorrection_decreasing {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    logCorrection q < logCorrection p := by
  rw [logCorrection_as_log_inv (hp.trans hpq), logCorrection_as_log_inv hp]
  have hq := hp.trans hpq
  have h := one_div_lt_one_div_of_lt hp hpq
  rw [one_div, one_div] at h
  exact Real.log_lt_log (by positivity : 0 < 1+q⁻¹) (add_lt_add_right h 1)

/-- The decrease in the logarithmic correction is bounded by the logarithmic
length of the interval divided by one plus its lower product bound. -/
private theorem logCorrection_drop_lt {p q m : ℝ} (hp : 0 < p) (hpq : p < q)
    (hm : 0 < m) (hmp : m ≤ p) :
    logCorrection p - logCorrection q < (Real.log q - Real.log p)/(1+m) := by
  have hq := hp.trans hpq
  have baseNe : 1+p ≠ 0 := by positivity
  have ratio_one : 1 < q/p := (lt_div_iff₀ hp).2 (by simpa using hpq)
  have total : 1/(1+p) + p/(1+p) = 1 := by
    field_simp [baseNe] <;> ring
  have average : (1/(1+p) : ℝ) • (1 : ℝ) + (p/(1+p)) • (q/p) = (1+q)/(1+p) := by
    simp only [smul_eq_mul]
    field_simp [hp.ne', baseNe] <;> ring
  have concavity := Real.strictConcaveOn_log_Ioi.2
    (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (show q/p ∈ Set.Ioi 0 from zero_lt_one.trans ratio_one)
    (ne_of_lt ratio_one) (by positivity : 0 < 1/(1+p)) (by positivity : 0 < p/(1+p)) total
  rw [average, Real.log_div (by positivity : 1+q ≠ 0) (by positivity : 1+p ≠ 0)] at concavity
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, Real.log_div hq.ne' hp.ne'] at concavity
  have coefficient : (Real.log q - Real.log p) - (p/(1+p))*(Real.log q - Real.log p) =
      (Real.log q - Real.log p)/(1+p) := by
    field_simp [baseNe] <;> ring
  have hlocal : logCorrection p - logCorrection q < (Real.log q - Real.log p)/(1+p) := by
    have h := sub_lt_sub_left concavity (Real.log q - Real.log p)
    rw [coefficient] at h
    unfold logCorrection
    linarith only [h]
  have hnonneg : 0 ≤ Real.log q - Real.log p := sub_nonneg.mpr (Real.log_le_log hp hpq.le)
  exact hlocal.trans_le (div_le_div_of_nonneg_left hnonneg (by positivity) (by linarith only [hmp]))

/-- A tied quartet bounds the product lower bound by the quotient of its two
positive logarithmic gaps. The conclusion is stated without a quotient. -/
theorem tied_log_gap_bound {a b c d s m : ℝ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hs : 1 ≤ s) (hm : 0 < m) (had : m ≤ a*d) (has : m ≤ a*s)
    (tie : radiusScore a d s = radiusScore b c s) :
    m * (Real.log (b*c) - Real.log (a*d)) < Real.log b - Real.log a := by
  have a0 : 0 < a := zero_lt_one.trans_le ha
  have b0 := a0.trans hab
  have c0 := b0.trans hbc
  have d0 := c0.trans hcd
  have s0 := zero_lt_one.trans_le hs
  have pairOrder := outer_product_lt_of_tie ha hab hbc hcd hs tie
  have first := logCorrection_drop_lt (mul_pos a0 d0) pairOrder hm had
  have second := logCorrection_drop_lt (mul_pos a0 s0) (mul_lt_mul_of_pos_right hab s0) hm has
  have third := logCorrection_decreasing (mul_pos c0 s0) (mul_lt_mul_of_pos_right hcd s0)
  rw [Real.log_mul b0.ne' s0.ne', Real.log_mul a0.ne' s0.ne'] at second
  rw [show Real.log b + Real.log s - (Real.log a + Real.log s) =
    Real.log b - Real.log a by ring] at second
  have identity : Real.log (b*c) - Real.log (a*d) =
      logCorrection (a*d) - logCorrection (b*c) +
        (logCorrection (a*s) - logCorrection (b*s)) +
        (logCorrection (d*s) - logCorrection (c*s)) := by
    have logs := congrArg Real.log tie
    rw [log_radiusScore_pair_sum a0 d0 s0, log_radiusScore_pair_sum b0 c0 s0] at logs
    unfold pairLogWeight at logs
    unfold logCorrection
    simp only [Real.log_mul a0.ne' d0.ne', Real.log_mul b0.ne' c0.ne',
      Real.log_mul a0.ne' s0.ne', Real.log_mul b0.ne' s0.ne',
      Real.log_mul c0.ne' s0.ne', Real.log_mul d0.ne' s0.ne'] at logs ⊢
    linarith only [logs]
  have bound : Real.log (b*c) - Real.log (a*d) <
      (Real.log (b*c) - Real.log (a*d) + (Real.log b - Real.log a))/(1+m) := by
    rw [add_div]
    linarith only [identity, first, second, third]
  have h := (lt_div_iff₀ (by positivity : 0 < 1+m)).1 bound
  nlinarith only [h]

private theorem min_pair_product {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {i j : ℕ} (hi : i < 6) (hj : j < 6) (distinct : i ≠ j) : x 0*x 1 ≤ x i*x j := by
  have compare {a b : ℕ} (hm : a ≤ b) (hb : b < 6) : x a ≤ x b := by
    rcases lt_or_eq_of_le hm with h | rfl
    · exact (increasing h hb).le
    · exact le_rfl
  have first (i : ℕ) (h : i < 6) : x 0 ≤ x i := compare (Nat.zero_le i) h
  have second {i j : ℕ} (ij : i < j) (h : j < 6) : x 1 ≤ x j :=
    compare (Nat.succ_le_of_lt ((Nat.zero_le i).trans_lt ij)) h
  rcases lt_or_gt_of_ne distinct with h | h
  · exact mul_le_mul (first i hi) (second h hj) (zero_lt_one.trans_le (hone 1 (by decide))).le
      (zero_lt_one.trans_le (hone i hi)).le
  · rw [mul_comm (x i) (x j)]
    exact mul_le_mul (first j hj) (second h hi) (zero_lt_one.trans_le (hone 1 (by decide))).le
      (zero_lt_one.trans_le (hone j hj)).le

theorem tied_six_log_gap_bound {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {a b c d s : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 6) (hs : s < 6)
    (hsa : s ≠ a) (tie : EqualAt (codedScore x) a b c d s) :
    (x 0*x 1) * (Real.log (x b*x c) - Real.log (x a*x d)) < Real.log (x b) - Real.log (x a) := by
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have below_seven {i : ℕ} (h : i < 6) : i < 7 := h.trans (by decide)
  have radiusTie : radiusScore (x a) (x d) (x s) = radiusScore (x b) (x c) (x s) := by
    simpa only [EqualAt, codedScore_at_apex x (below_seven ha) (below_seven hd) (below_seven hs),
      codedScore_at_apex x (below_seven hb) (below_seven hc) (below_seven hs)] using tie
  exact tied_log_gap_bound (hone a ha) (increasing hab hb) (increasing hbc hc) (increasing hcd hd)
    (hone s hs) (zero_lt_one.trans_le (six_product_one_le hone (a := 0) (b := 1) (by decide) (by decide)))
    (min_pair_product increasing hone ha hd (hab.trans (hbc.trans hcd)).ne)
    (min_pair_product increasing hone ha hs hsa.symm) radiusTie

end RichHyperbola
