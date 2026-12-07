import RectangularHyperbolaRadius
import SixPointCubicSign
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos827Shape

/-- The cubic in the square of the common scale, after clearing
the five positive squared coordinates from the radius difference. -/
noncomputable def clearedShapeCubic (a b c d s u : ℝ) : ℝ :=
  cubicAt (b*c-a*d) (s*((a+d)*(b*c)-(b+c)*(a*d)))
    ((a*b*c*d*s)*(a+d-b-c)) ((a*b*c*d*s)*s*(a*d-b*c)) u

theorem clearedShapeCubic_radius_difference {a b c d s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t) :
    clearedShapeCubic a b c d s (t^2) =
      (a*b*c*d*s*t^3) *
        (RichHyperbola.radiusScore (t*a) (t*d) (t*s) -
          RichHyperbola.radiusScore (t*b) (t*c) (t*s)) := by
  rw [RichHyperbola.radiusScore_sum (mul_ne_zero ht.ne' ha.ne')
        (mul_ne_zero ht.ne' hd.ne') (mul_ne_zero ht.ne' hs.ne'),
    RichHyperbola.radiusScore_sum (mul_ne_zero ht.ne' hb.ne')
        (mul_ne_zero ht.ne' hc.ne') (mul_ne_zero ht.ne' hs.ne')]
  unfold clearedShapeCubic cubicAt RichHyperbola.reciprocalWeight
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne', hs.ne', ht.ne'] <;> ring

theorem clearedShapeCubic_sign_across_tie {a b c d s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (hpq : a*d < b*c)
    (tie : RichHyperbola.radiusScore (t*a) (t*d) (t*s) =
      RichHyperbola.radiusScore (t*b) (t*c) (t*s)) :
    (∀ u : ℝ, 0 < u → u < t^2 → 0 < clearedShapeCubic a b c d s u) ∧
      ∀ u : ℝ, t^2 < u → clearedShapeCubic a b c d s u < 0 := by
  have root : clearedShapeCubic a b c d s (t^2) = 0 := by
    rw [clearedShapeCubic_radius_difference ha hb hc hd hs ht, tie, sub_self, mul_zero]
  have denom : 0 < a*b*c*d*s := by positivity
  have leading : (a*b*c*d*s)*s*(a*d-b*c) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos denom hs) (sub_neg.mpr hpq)
  have middle : 0 ≤ (a*b*c*d*s)*(a+d-b-c) →
      0 ≤ s*((a+d)*(b*c)-(b+c)*(a*d)) := by
    intro h
    have hsum : b+c ≤ a+d := by
      by_contra! wrong
      have hn : a+d-b-c < 0 := by linarith only [wrong]
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg denom hn)
    have key : (b+c)*(a*d) < (a+d)*(b*c) := calc
      _ < (b+c)*(b*c) := mul_lt_mul_of_pos_left hpq (add_pos hb hc)
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hb.le hc.le)
    exact mul_nonneg hs.le (sub_pos.mpr key).le
  unfold clearedShapeCubic at root ⊢
  exact cubic_sign_across_positive_root (sub_pos.mpr hpq) leading middle (pow_pos ht _) root

end Erdos827Shape
