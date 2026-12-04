import OMAStatements.S_oeis_a373487
import Mathlib

open OMA.S_oeis_a373487

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := by
  intro h
  have hK : primorial 113 > 559469993635709872356669612125495026320977730 := by decide +kernel
  have hE : primorialExp 559469993635709872356669612125495026320977730 = 855523 := by
    unfold primorialExp
    rw [← Finset.prod_subset (s₁ := (Finset.range 114).filter Nat.Prime)
      (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by norm_num)))]
    · decide +kernel
    · intro p hp hn
      simp only [Finset.mem_filter, Finset.mem_range, not_and] at hp hn
      have : 114 ≤ p := by by_contra; exact hn (by omega) hp.2
      rw [digit, Nat.div_eq_of_lt (hK.trans_le (primorial_monotone (by omega))), Nat.zero_mod,
        pow_zero]
  have h67 : Nat.Prime 67 := by norm_num
  have h113 : Nat.Prime 113 := by norm_num
  have hn : (855523:ℕ) = 67 * 113 ^ 2 := by norm_num
  have hf : (855523:ℕ).factorization = Finsupp.single 67 1 + Finsupp.single 113 2 := by
    rw [hn, Nat.factorization_mul (by norm_num) (by norm_num), h113.factorization_pow,
      h67.factorization]
  have hp : (855523:ℕ).primeFactors = {67, 113} := by
    rw [hn, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow _ (by norm_num),
      h67.primeFactors, h113.primeFactors]; rfl
  have hA : a327860 559469993635709872356669612125495026320977730 = 27911 := by
    rw [a327860, hE, arithDeriv, hp, Finset.sum_pair (by norm_num), hf]
    simp
  have := h _ (by rw [hA]; decide +kernel) 113 h113
  revert this
  decide +kernel
