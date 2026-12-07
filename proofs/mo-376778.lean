import OMAStatements.S_mo_376778
import Mathlib
open Nat

theorem OMA.key376778 (n : ℕ) :
    (fib (2 * n) : ℤ) * ((fib (2 * n) : ℤ) + fib (2 * n + 1)) =
      (fib (2 * n + 1) : ℤ) ^ 2 - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : fib (2 * (n + 1)) = fib (2 * n) + fib (2 * n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, fib_add_two]
    have e2 : fib (2 * (n + 1) + 1) =
        fib (2 * n + 1) + (fib (2 * n) + fib (2 * n + 1)) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, fib_add_two,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, fib_add_two]
    rw [e1, e2]
    push_cast
    linear_combination ih

theorem OMA.solution : type_of% @OMA.S_mo_376778.main := by
  intro n hn
  have k := OMA.key376778 n
  have e1 : fib (2 * n + 2) = fib (2 * n) + fib (2 * n + 1) := fib_add_two
  have e2 : fib (2 * n + 3) = fib (2 * n + 1) + (fib (2 * n) + fib (2 * n + 1)) := by
    rw [show 2 * n + 3 = (2 * n + 1) + 2 by ring, fib_add_two,
      show 2 * n + 1 + 1 = 2 * n + 2 by ring, fib_add_two]
  have e3 : fib (2 * n + 1) = fib (2 * n - 1) + fib (2 * n) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, fib_add_two,
      show 2 * n - 1 + 1 = 2 * n by omega]
  have e3z : (fib (2 * n + 1) : ℤ) = (fib (2 * n - 1) : ℤ) + fib (2 * n) := by
    exact_mod_cast e3
  constructor
  · rw [e1]
    push_cast
    linear_combination k
  · rw [e2]
    push_cast
    linear_combination k + ((fib (2 * n) : ℤ) + 2 * fib (2 * n + 1)) * e3z
