import OMAStatements.S_mo_420243
import Mathlib
open OMA.S_mo_420243
theorem OMA.solution : type_of% @OMA.S_mo_420243.main := by
  refine ⟨fun a b c z w h hz => ?_, fun a b c x y h hn => ?_, fun a b c z w dz dw h hz ht => ?_, fun a b c z w h hz hw => ?_, fun a b c x y h hx => ⟨?_, fun dx => ?_⟩, fun a b c => ?_⟩
  · have := sub_ne_zero.2 hz
    unfold cubic at h; unfold quartic X Y Z W
    exact ⟨by field_simp; linear_combination -256 * (z - a) ^ 3 * h, by field_simp; ring, by field_simp; ring⟩
  · have hz : Z a x y ≠ a := fun he => hn (by unfold Z at he; linear_combination 2 * he)
    have := sub_ne_zero.2 hz
    unfold quartic at h
    refine ⟨by unfold cubic Z W; linear_combination (y - x ^ 2 + 3 * a) / 2 * h, hz, ?_, ?_⟩ <;> simp only [X, Y] <;> field_simp <;> simp only [W, Z] <;> ring
  · have := sub_ne_zero.2 hz
    unfold cubic at h; unfold Y; field_simp; linear_combination 2 * (z - a) * ht - 2 * dz * h
  · unfold X; field_simp [sub_ne_zero.2 hz, hw]; unfold cubic at h; linear_combination h
  · unfold quartic at h; field_simp; linear_combination h
  · rcases eq_or_ne y 0 with hy | hy
    · simp [hy]
    · field_simp
  · simp [H]
    have h : HasDerivAt (fun t : ℂ => t^2-c*t^4) (2*(0:ℂ)^1*1-c*(4*(0:ℂ)^3*1)) 0 := ((hasDerivAt_id (0:ℂ)).pow 2).sub (((hasDerivAt_id (0:ℂ)).pow 4).const_mul c)
    simpa using h.deriv
