import SixPointPairSemantics
import SixPointShapeBounds
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace RichHyperbola

theorem tied_log_ratio_upper {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {a b c d s : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 6) (hs : s < 6)
    (tie : EqualAt (codedScore x) a b c d s) {limit : ℝ} (majorant : 2-(x b)⁻¹ ≤ limit) :
    Real.log (x b*x c) - Real.log (x a*x d) < Real.log limit := by
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have below_seven {i : ℕ} (h : i < 6) : i < 7 := h.trans (by decide)
  have radiusTie : radiusScore (x a) (x d) (x s) = radiusScore (x b) (x c) (x s) := by
    simpa only [EqualAt, codedScore_at_apex x (below_seven ha) (below_seven hd) (below_seven hs),
      codedScore_at_apex x (below_seven hb) (below_seven hc) (below_seven hs)] using tie
  have ratio := tied_product_ratio_lt (hone a ha) (increasing hab hb) (increasing hbc hc)
    (increasing hcd hd) (hone s hs) radiusTie
  have numerator : 0 < x b*x c := zero_lt_one.trans_le (six_product_one_le hone hb hc)
  have denominator : 0 < x a*x d := zero_lt_one.trans_le (six_product_one_le hone ha hd)
  simpa only [Real.log_div numerator.ne' denominator.ne'] using
    Real.log_lt_log (div_pos numerator denominator) (ratio.trans_le majorant)

private theorem log_product_powers (factors : List (ℝ × ℕ)) (positive : ∀ t ∈ factors, 0 < t.1) :
    0 < (factors.map fun (value, exponent) => value^exponent).prod ∧
      Real.log ((factors.map fun (value, exponent) => value^exponent).prod) =
        (factors.map fun (value, exponent) => (exponent : ℝ)*Real.log value).sum := by
  induction factors with
  | nil => simp
  | cons head tail ih =>
    have hhead := positive head (by simp)
    obtain ⟨htail, heq⟩ := ih (fun t ht => positive t (List.mem_cons_of_mem _ ht))
    rcases head with ⟨value, exponent⟩
    have hpow := pow_pos hhead exponent
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_pos hpow htail, by rw [Real.log_mul hpow.ne' htail.ne', Real.log_pow, heq]⟩

/-- A checked comparison of positive rational products supplies an exact
comparison of weighted sums of their logarithms. -/
theorem weighted_logs_of_product_le (factors : List (ℝ × ℕ))
    (positive : ∀ t ∈ factors, 0 < t.1) {target : ℝ} {exponent : ℕ}
    (products : (factors.map fun (value, power) => value^power).prod ≤ target^exponent) :
    (factors.map fun (value, power) => (power : ℝ)*Real.log value).sum ≤
      (exponent : ℝ)*Real.log target := by
  obtain ⟨hpos, heq⟩ := log_product_powers factors positive
  have bound := Real.log_le_log hpos products
  rwa [heq, Real.log_pow] at bound

end RichHyperbola
