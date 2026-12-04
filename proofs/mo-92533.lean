import OMAStatements.S_mo_92533
open OMA.S_mo_92533 MeasureTheory
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) := fun h => by
  have o (R : Rot 1) : R = 1 := Subtype.ext <| by ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_fin_one] using R.2.2
  have : (Measure.dirac (1 : Rot 1)).IsMulLeftInvariant := ⟨fun g => by rw [o g]; simp [Measure.map_id']⟩
  exact h 1 one_pos (.dirac 1) 0 (integrable_zero _ _ _) (fun ε hε => ⟨0, Fin.elim0, Fin.elim0, by simpa [radial]⟩) 0 (by simp [S_mo_92533.fourier])
