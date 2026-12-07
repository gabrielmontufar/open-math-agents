import SixPointCubicLink

namespace Erdos827Shape

/-- At a fixed positive scale the cubic divided by its apex decreases strictly
as the apex increases. The conclusion clears the positive apex denominators. -/
theorem clearedShapeCubic_apex_order {a b c d s v u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : 0 < s) (hv : 0 < v) (hu : 0 < u) (hsv : s < v) (hpq : a*d < b*c) :
    s * clearedShapeCubic a b c d v u < v * clearedShapeCubic a b c d s u := by
  have hfactor :
      v * clearedShapeCubic a b c d s u - s * clearedShapeCubic a b c d v u =
        (v-s)*(b*c-a*d)*(1+a*b*c*d*s*v*u^3) := by
    unfold clearedShapeCubic cubicAt
    ring
  apply sub_pos.mp
  rw [hfactor]
  exact mul_pos (mul_pos (sub_pos.mpr hsv) (sub_pos.mpr hpq)) (by positivity)

/-- A closed interval containing the tie scale gives the endpoint signs for
the tied apex and the strict signs for every smaller or larger apex. -/
theorem clearedShapeCubic_brackets_tie {a b c d s t lo hi : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (hpq : a*d < b*c) (hlo_pos : 0 < lo) (hlo : lo ≤ t^2) (hhi : t^2 ≤ hi)
    (tie : RichHyperbola.radiusScore (t*a) (t*d) (t*s) =
      RichHyperbola.radiusScore (t*b) (t*c) (t*s)) :
    (0 ≤ clearedShapeCubic a b c d s lo ∧ clearedShapeCubic a b c d s hi ≤ 0) ∧
      (∀ v, 0 < v → v < s → 0 < clearedShapeCubic a b c d v lo) ∧
      ∀ v, s < v → clearedShapeCubic a b c d v hi < 0 := by
  have root : clearedShapeCubic a b c d s (t^2) = 0 := by
    rw [clearedShapeCubic_radius_difference ha hb hc hd hs ht, tie, sub_self, mul_zero]
  have signs := clearedShapeCubic_sign_across_tie ha hb hc hd hs ht hpq tie
  have lo_sign : 0 ≤ clearedShapeCubic a b c d s lo := by
    rcases lt_or_eq_of_le hlo with h | h
    · exact (signs.1 lo hlo_pos h).le
    · rw [h, root]
  have hi_sign : clearedShapeCubic a b c d s hi ≤ 0 := by
    rcases lt_or_eq_of_le hhi with h | h
    · exact (signs.2 hi h).le
    · rw [← h, root]
  refine ⟨⟨lo_sign, hi_sign⟩, ?_, ?_⟩
  · intro v hv hvs
    have order := clearedShapeCubic_apex_order ha hb hc hd hv hs hlo_pos hvs hpq
    have positive : 0 < s * clearedShapeCubic a b c d v lo :=
      lt_of_le_of_lt (mul_nonneg hv.le lo_sign) order
    by_contra! wrong
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le wrong)) positive
  · intro v hsv
    have hv : 0 < v := hs.trans hsv
    have hhi_pos : 0 < hi := lt_of_lt_of_le (pow_pos ht 2) hhi
    have order := clearedShapeCubic_apex_order ha hb hc hd hs hv hhi_pos hsv hpq
    have negative : s * clearedShapeCubic a b c d v hi < 0 :=
      lt_of_lt_of_le order (mul_nonpos_of_nonneg_of_nonpos hv.le hi_sign)
    by_contra! wrong
    exact (not_lt_of_ge (mul_nonneg hs.le wrong)) negative

end Erdos827Shape
