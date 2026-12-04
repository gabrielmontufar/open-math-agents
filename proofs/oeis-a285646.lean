import OMAStatements.S_oeis_a285646
import Mathlib
open OMA.S_oeis_a285646 PowerSeries
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285646.main) := fun ⟨g, _, _, r⟩ => by
  have e : mk a - 5•(mk a*X^2) + 4•(mk a*X^4) = 1+X-X^2-2•X^3+4•X^5+32•X^6-32•X^8 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat, ← g]; ring
  have := congrArg (coeff 5) e
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, coeff_mk] at this
  norm_num at this
  linarith [r 5 (by norm_num)]
