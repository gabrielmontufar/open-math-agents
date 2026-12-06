import OMAStatements.S_oeis_a135611
open Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135611.main) := by
  have h₂ : (1.414 : ℝ) < √ 2 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have h₃ : (1.732 : ℝ) < √ 3 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  intro h
  linarith [pi_lt_d4]
