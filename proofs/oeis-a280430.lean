import OMAStatements.S_oeis_a280430
open Nat Finset

namespace OMA.A280430P
open OMA.S_oeis_a280430

theorem key (m c : ℕ) : a (3 * m + c) =
    (((3 * m + c : ℕ) : ℤ) - 1) * ((fib (2 * m) : ℤ) * fib (2 * c / 3 + 2) +
      (fib (2 * m + 1) : ℤ) * fib (2 * c / 3 + 3)) -
    2 * ((fib (2 * m) : ℤ) * fib (2 * c / 3 + 1) +
      (fib (2 * m + 1) : ℤ) * fib (2 * c / 3 + 2)) +
    2 * ((2 * m + 2 * c / 3 : ℕ) : ℤ) + 6 := by
  unfold a fibAt idx
  rw [show 2 * (3 * m + c) / 3 = 2 * m + 2 * c / 3 by omega,
    show 2 * m + 2 * c / 3 + 3 = 2 * m + (2 * c / 3 + 2) + 1 by ring,
    show 2 * m + 2 * c / 3 + 2 = 2 * m + (2 * c / 3 + 1) + 1 by ring,
    fib_add (2 * m) (2 * c / 3 + 2), fib_add (2 * m) (2 * c / 3 + 1)]
  generalize 2 * c / 3 = d
  push_cast
  ring

theorem numz (n : ℕ) (h : 15 ≤ n) : numerator n = 0 := by
  unfold numerator
  rw [List.getElem?_eq_none (by simp; omega)]
  rfl

theorem small : ∀ j < 17, (∑ i ∈ range 17, denominator i * (if i ≤ j then a (j - i) else 0)) =
      numerator j := by
  decide +kernel

end OMA.A280430P

open OMA.S_oeis_a280430 OMA.A280430P in
theorem OMA.solution : type_of% @OMA.S_oeis_a280430.main := by
  intro j
  rcases lt_or_ge j 17 with hj | hj
  · exact small j hj
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ j = 3 * m + 17 + r := ⟨(j - 17) / 3, (j - 17) % 3, mod_lt _ (by norm_num), by omega⟩
  rw [numz _ (by omega)]
  rw [sum_congr rfl (g := fun i => denominator i * a (3 * m + (17 + r - i)))
    (fun i hi => by
      have : i < 17 := mem_range.mp hi
      rw [if_pos (by omega), show 3 * m + 17 + r - i = 3 * m + (17 + r - i) by omega])]
  interval_cases r <;>
  · simp only [sum_range_succ, sum_range_zero, key]
    norm_num [denominator, fib_add_two]
    ring
