import OMAStatements.S_oeis_a163198
import Mathlib
open Nat

open OMA.S_oeis_a163198

/-- Cassini-type identity for consecutive Fibonacci numbers at odd/even indices. -/
theorem OMA.a163198_cassini (n : ℕ) :
    (fib (2 * n + 1) : ℚ) ^ 2 + (fib (2 * n + 1) : ℚ) * fib (2 * n + 2)
      - (fib (2 * n + 2) : ℚ) ^ 2 = 1 := by
  induction n with
  | zero => norm_num [fib]
  | succ n ih =>
    have e1 : fib (2 * (n + 1) + 1) = fib (2 * n + 1) + fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, fib_add_two]
    have e2 : fib (2 * (n + 1) + 2) = fib (2 * n + 2) + fib (2 * (n + 1) + 1) := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, fib_add_two,
        show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring]
    rw [e2, e1]
    push_cast
    linear_combination ih

theorem OMA.solution : type_of% @OMA.S_oeis_a163198.main := by
  intro n
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have hs : a (n + 1) = a n + fib (2 * (n + 1)) ^ 3 := by
      unfold a
      rw [Finset.sum_Icc_succ_top (by omega)]
    have e1 : fib (2 * (n + 1) + 1) = fib (2 * n + 1) + fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, fib_add_two]
    have hc := OMA.a163198_cassini n
    rw [hs, e1, show 2 * (n + 1) = 2 * n + 2 by ring]
    push_cast
    rw [ih]
    linear_combination (-3 * (fib (2 * n + 2) : ℚ) / 4) * hc
