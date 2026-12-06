import OMAStatements.S_mo_435313
open Real

theorem OMA.solution : type_of% @OMA.S_mo_435313.main := by
  intro x y
  have hp (a : ℝ) : rpow |a| (3 / 2) = (√ |a|) ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (abs_nonneg a)]
    norm_num
  rw [hp x, hp y]
  constructor
  · intro h
    exact ⟨√ |x|, √ |y|, sqrt_nonneg _, sqrt_nonneg _,
      sq_sqrt (abs_nonneg x), sq_sqrt (abs_nonneg y), h⟩
  · rintro ⟨u, v, hu, hv, hux, hvy, h⟩
    have hu' : u = √ |x| := by
      have h1 := sq_sqrt (abs_nonneg x)
      have h2 := sqrt_nonneg |x|
      nlinarith
    have hv' : v = √ |y| := by
      have h1 := sq_sqrt (abs_nonneg y)
      have h2 := sqrt_nonneg |y|
      nlinarith
    simpa [hu', hv'] using h