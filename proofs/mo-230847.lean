import OMAStatements.S_mo_230847
open Complex

open OMA.S_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hd : (Q z w).det = ((normSq z + normSq w : ℝ) : ℂ) := by
    rw [Q, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add,
      mul_conj z, mul_conj w, ofReal_add]
  refine ⟨hd, ?_⟩
  intro h
  have hpos : 0 < normSq z + normSq w := by
    rcases h with hz | hw
    · exact add_pos_of_pos_of_nonneg (normSq_pos.mpr hz) (normSq_nonneg w)
    · exact add_pos_of_nonneg_of_pos (normSq_nonneg z) (normSq_pos.mpr hw)
  rw [hd]
  exact_mod_cast hpos.ne'
