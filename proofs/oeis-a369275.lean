import OMAStatements.S_oeis_a369275
import Mathlib
open Real
theorem OMA.solution : type_of% @OMA.S_oeis_a369275.main := fun k ⟨a, _, b, _⟩ ⟨_, _, _, c⟩ => by
  have s (y : ℝ) : sin (y + 2) + sin (y - 2) = 2 * sin y * cos 2 := by rw [sin_add, sin_sub]; ring
  have := s (k+3); have := s (k+2); have := mul_neg_of_pos_of_neg (sub_pos.2 b) cos_two_neg
  push_cast at c; ring_nf at *; linarith
