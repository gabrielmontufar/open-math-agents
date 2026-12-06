import OMAStatements.S_mo_250669
open Real

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  have h2 : √ 2 ≠ 0 := by positivity
  have h2' : √ 2 * √ 2 = 2 := mul_self_sqrt (by norm_num)
  refine ⟨1, 1, π / 3, -(π / 3), 1 / √ 2, 1 / √ 2, π / 4,
    -(π / 4), one_ne_zero, one_ne_zero, by positivity, by positivity, ?_, fun t => ?_,
    fun t => ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    have := h.1
    have hs : √ 2 = 1 := by field_simp at this; linarith
    have := sqrt_eq_one.mp hs
    norm_num at this
  · rw [cos_add, cos_add, cos_neg, sin_neg, cos_pi_div_three]
    ring
  · rw [cos_add, cos_add, cos_neg, sin_neg, cos_pi_div_four]
    field_simp
    ring_nf
