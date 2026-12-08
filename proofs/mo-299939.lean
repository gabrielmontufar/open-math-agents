import OMAStatements.S_mo_299939
import Mathlib
open Finset Matrix Equiv

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro h
    have hrow : ∀ i, ∃ j, (A i j = 1 ∨ A i j = -1) ∧ ∀ k, k ≠ j → A i k = 0 := by
      intro i
      have hs : ∑ j, A i j * A i j = 1 := by
        have := congrFun (congrFun h i) i
        simpa [mul_apply] using this
      obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
        by_contra hne
        push_neg at hne
        simp [hne] at hs
      have hsplit : A i j * A i j + ∑ k ∈ univ.erase j, A i k * A i k = 1 :=
        (add_sum_erase univ (fun k => A i k * A i k) (mem_univ j)).trans hs
      have hnn : 0 ≤ ∑ k ∈ univ.erase j, A i k * A i k :=
        sum_nonneg (fun k _ => mul_self_nonneg _)
      have key : ∀ a b : ℤ, a + b = 1 → 0 ≤ b → 0 < a → a = 1 ∧ b = 0 := by
        intro a b h1 h2 h3
        omega
      obtain ⟨hjj, hrest⟩ := key _ _ hsplit hnn (mul_self_pos.2 hj)
      refine ⟨j, mul_self_eq_one_iff.1 hjj, fun k hk => ?_⟩
      have := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (A i k))).1 hrest k
        (mem_erase.2 ⟨hk, mem_univ k⟩)
      exact mul_self_eq_zero.1 this
    choose f hf using hrow
    have hinj : Function.Injective f := by
      intro i i' hii
      by_contra hne
      have hsum : ∑ k, A i k * A i' k = A i (f i) * A i' (f i) :=
        sum_eq_single (f i) (fun b _ hb => by simp [(hf i).2 b hb]) (by simp)
      have := congrFun (congrFun h i) i'
      simp only [mul_apply, transpose_apply, one_apply_ne hne] at this
      rw [hsum] at this
      have e1 := (hf i).1
      have e2 := (hf i').1
      rw [← hii] at e2
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> simp [e1, e2] at this
    refine ⟨ofBijective f (Finite.injective_iff_bijective.mp hinj), fun i => A i (f i),
      fun i => (hf i).1, fun i j => ?_⟩
    simp only [ofBijective_apply]
    split_ifs with hj
    · rw [hj]
    · exact (hf i).2 j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    rw [mul_apply, one_apply]
    simp only [transpose_apply, hA]
    rw [sum_eq_single (σ i)]
    · by_cases h : i = k
      · subst h
        rcases hε i with h1 | h1 <;> simp [h1]
      · have : σ i ≠ σ k := fun e => h (σ.injective e)
        simp [h, this]
    · intro j _ hj
      simp [hj]
    · simp
