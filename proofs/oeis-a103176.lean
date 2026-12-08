import OMAStatements.S_oeis_a103176
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic
open Nat Finset

namespace OMA.P_oeis_a103176

open OMA.S_oeis_a103176
open scoped ArithmeticFunction.sigma

private theorem prove_main : type_of% @OMA.S_oeis_a103176.main := by
  intro n hn hd
  have I := infinite_setOfPred_prime
  have M : StrictMono (nth Nat.Prime) := nth_strictMono I
  have h : ∀ j, nth Nat.Prime j < nth Nat.Prime (j + 1) := fun j => M (lt_succ_self j)
  have O : ∀ k, Odd (nth Nat.Prime (k + 1)) := fun k =>
    (nth_mem_of_infinite I _).odd_of_ne_two (by
      have := M (show 0 < k + 1 by omega)
      rw [nth_prime_zero_eq_two] at this
      exact this.ne')
  have G : ∀ k, nth Nat.Prime k + 9 ≤ nth Nat.Prime (k + 5) := fun k => by
    obtain ⟨a, _⟩ := O k
    obtain ⟨b, _⟩ := O (k + 1)
    obtain ⟨c, _⟩ := O (k + 2)
    obtain ⟨d, _⟩ := O (k + 3)
    obtain ⟨e, _⟩ := O (k + 4)
    have := h k
    have := h (k + 1)
    have := h (k + 2)
    have := h (k + 3)
    have := h (k + 4)
    simp only [add_assoc, reduceAdd] at *
    omega
  by_cases hp : n.Prime
  · refine ⟨?_, hp⟩
    rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors, totient_prime hp]
    have := hp.two_le
    omega
  exfalso
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · simp at hd
  obtain ⟨m, hm, hm2, hmn⟩ := exists_dvd_of_not_prime2 h2 hp
  have hs : n + 3 ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self]
    have := sum_le_sum_of_subset (f := id) (show {1, m} ⊆ n.properDivisors from by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [mem_properDivisors] <;> omega)
    rw [sum_pair (by omega)] at this
    simp only [id] at this
    omega
  have ht := totient_lt n (by omega)
  have := (totient_eq_iff_prime (by omega)).not.mpr hp
  have := totient_pos.mpr (show 0 < n by omega)
  have := M.monotone (show totient n - 1 + 5 ≤ σ 1 n - 1 by omega)
  have := G (totient n - 1)
  omega

end OMA.P_oeis_a103176

theorem OMA.solution : type_of% @OMA.S_oeis_a103176.main :=
  OMA.P_oeis_a103176.prove_main
