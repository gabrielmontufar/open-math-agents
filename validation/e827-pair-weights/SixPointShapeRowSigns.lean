import SixPointCubicBrackets
import SixPointShapeCoordinates
import Mathlib.Tactic.FieldSimp

namespace Erdos827Shape

theorem normalizedCoordinates_scale_back {x : Fin 6 → ℝ} (h0 : x 0 ≠ 0) (i : Fin 6) :
    x 0 * coordinatesFromGaps (normalizedGaps x) i = x i := by
  rw [coordinatesFromGaps_normalized h0]
  field_simp [h0]

/-- The cubic at a rational endpoint, with its denominator cleared. -/
noncomputable def shapeCubicNumerator (a b c d s n v : ℝ) : ℝ :=
  let p := a*b*c*d*s
  (b*c-a*d)*v^3 + s*((a+d)*(b*c)-(b+c)*(a*d))*n*v^2 +
    p*(a+d-b-c)*n^2*v + p*s*(a*d-b*c)*n^3

theorem shapeCubicNumerator_eval {a b c d s n v : ℝ} (hv : v ≠ 0) :
    shapeCubicNumerator a b c d s n v = v^3*clearedShapeCubic a b c d s (n/v) := by
  unfold shapeCubicNumerator clearedShapeCubic
  exact (cubicAt_clear_scale_denominator hv).symm

theorem clearedShapeCubic_lower {a b c d s t u k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (order : a*d < b*c) (hu : 0 < u) (lower : u ≤ t^2) (hk : 0 < k) (apex : k ≤ s)
    (tie : RichHyperbola.radiusScore (t*a) (t*d) (t*s) =
      RichHyperbola.radiusScore (t*b) (t*c) (t*s)) :
    0 ≤ clearedShapeCubic a b c d k u := by
  have bounds := clearedShapeCubic_brackets_tie ha hb hc hd hs ht order hu lower le_rfl tie
  rcases lt_or_eq_of_le apex with h | rfl
  · exact (bounds.2.1 k hk h).le
  · exact bounds.1.1

theorem clearedShapeCubic_upper {a b c d s t u k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (order : a*d < b*c) (upper : t^2 ≤ u) (apex : s ≤ k)
    (tie : RichHyperbola.radiusScore (t*a) (t*d) (t*s) =
      RichHyperbola.radiusScore (t*b) (t*c) (t*s)) :
    clearedShapeCubic a b c d k u ≤ 0 := by
  have bounds := clearedShapeCubic_brackets_tie ha hb hc hd hs ht order (pow_pos ht 2) le_rfl upper tie
  rcases lt_or_eq_of_le apex with h | h
  · exact (bounds.2.2 k h).le
  · rw [← h]
    exact bounds.1.2

theorem shapeCubicNumerator_nonneg {a b c d k n v : ℝ} (hv : 0 < v)
    (h : 0 ≤ clearedShapeCubic a b c d k (n/v)) : 0 ≤ shapeCubicNumerator a b c d k n v := by
  rw [shapeCubicNumerator_eval hv.ne']
  exact mul_nonneg (pow_nonneg hv.le _) h

theorem shapeCubicNumerator_neg_nonneg {a b c d k n v : ℝ} (hv : 0 < v)
    (h : clearedShapeCubic a b c d k (n/v) ≤ 0) : 0 ≤ -shapeCubicNumerator a b c d k n v := by
  rw [shapeCubicNumerator_eval hv.ne']
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hv.le _) h)

end Erdos827Shape
