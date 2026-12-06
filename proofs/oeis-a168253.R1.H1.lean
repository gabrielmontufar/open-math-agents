import OMAReductions.R_oeis_a168253_R1
open Nat

open OMA.S_oeis_a168253

private lemma count_prime_3 : count Nat.Prime 3 = 1 := by
  rw [count_eq_card_filter_range]; decide

private lemma count_prime_5 : count Nat.Prime 5 = 2 := by
  rw [count_eq_card_filter_range]; decide

private lemma count_prime_7 : count Nat.Prime 7 = 3 := by
  rw [count_eq_card_filter_range]; decide

theorem OMA.solution : OMA.R_oeis_a168253_R1.H1 := by
  refine ⟨by decide, by decide, ?_⟩
  have h1 : nth Nat.Prime 1 = 3 := by
    rw [← count_prime_3]; exact nth_count (by decide)
  have h3 : nth Nat.Prime 3 = 7 := by
    rw [← count_prime_7]; exact nth_count (by decide)
  rw [count_prime_5]
  simp only [reduceSub, reduceAdd, h1, h3]
  norm_num
