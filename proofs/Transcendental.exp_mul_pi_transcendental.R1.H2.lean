import OMAReductions.R_Transcendental_exp_mul_pi_transcendental_R1
open Real

/-!
If `exp 1 * π` and `π` are algebraically independent over `ℚ`, then `exp 1 * π`
is transcendental over `ℚ`: every member of an algebraically independent family
is transcendental (`AlgebraicIndependent.transcendental`), applied at index 0.
-/

namespace OMAStepExpMulPiH2

lemma bridge (h : AlgebraicIndependent ℚ ![exp 1 * π, π]) :
    Transcendental ℚ (exp 1 * π) := by
  simpa using h.transcendental 0

end OMAStepExpMulPiH2

theorem OMA.solution : OMA.R_Transcendental_exp_mul_pi_transcendental_R1.H2 :=
  fun h => OMAStepExpMulPiH2.bridge h
