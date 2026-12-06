import OMAStatements.S_mo_68354
import Mathlib
open Real

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro c₁₁ c₁₂ c₂₂
  constructor
  · rintro ⟨a, b, ha, hb, h1, h2, h3⟩
    subst h1 h2 h3
    refine ⟨by positivity, by positivity, by positivity, by ring⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨√ c₁₁, √ c₂₂, sqrt_nonneg _, sqrt_nonneg _, sq_sqrt h1, ?_, sq_sqrt h3⟩
    rw [← sqrt_mul h1, ← h4, sqrt_sq h2]
