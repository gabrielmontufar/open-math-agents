import OMAStatements.S_mo_258686
import Mathlib
open OMA.S_mo_258686 in
theorem OMA.solution : type_of% @OMA.S_mo_258686.main := by
  have hpi : Circle.exp Real.pi ≠ 1 := fun h => by
    have := congrArg ((↑) : Circle → ℂ) h; simp only [Circle.coe_exp, Circle.coe_one, Complex.exp_pi_mul_I] at this; norm_num at this
  have key U (hU : IsOpen U) (h1 : (1 : G) ∈ U) : ∃ z ∈ U, z ≠ 1 ∧ z ^ 2 = 1 := by
    obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.1 hU 1 h1
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
    refine ⟨Function.update 1 j (Circle.exp Real.pi), hs fun i hi => ?_, fun h => hpi (by simpa using congrFun h j), funext fun i => ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hj hi)]; exact (hu i hi).2
    · by_cases hij : i = j
      · subst hij; rw [Pi.pow_apply, Function.update_self, pow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]; rfl
      · rw [Pi.pow_apply, Function.update_of_ne hij]; exact one_pow 2
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun _ => let ⟨z, hz, hne, _⟩ := key {1} (isOpen_discrete _) rfl; hne hz, fun ⟨U, hU, h1, hu⟩ => ?_⟩
  obtain ⟨z, hz, hne, hzsq⟩ := key U hU h1
  obtain ⟨y, -, hy⟩ := hu 1 h1 2 (by norm_num)
  exact hne ((hy z ⟨hz, hzsq⟩).trans (hy 1 ⟨h1, one_pow 2⟩).symm)
