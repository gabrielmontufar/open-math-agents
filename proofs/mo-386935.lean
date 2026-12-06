import OMAStatements.S_mo_386935
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hA hB
  set A : Matrix n n ℝ := P - a • (1 : Matrix n n ℝ)
  set B : Matrix n n ℝ := Q - b • (1 : Matrix n n ℝ)
  have hdecomp : hadamard P Q - (a * b) • (1 : Matrix n n ℝ) =
      hadamard A B + a • hadamard (1 : Matrix n n ℝ) B +
        b • hadamard A (1 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, B, hadamard_apply]
      ring
    · simp [A, B, hadamard_apply, hij]
  rw [hdecomp]
  have h1 : (1 : Matrix n n ℝ).PosSemidef := Matrix.PosSemidef.one
  exact ((hA.hadamard hB).add ((h1.hadamard hB).smul ha)).add ((hA.hadamard h1).smul hb)
