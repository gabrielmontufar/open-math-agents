import OMAStatements.S_mo_440972
import Mathlib
open Finset

open OMA.S_mo_440972 in
theorem OMA.solution : type_of% @OMA.S_mo_440972.main := by
  have key : ∀ n ∈ range 300,
      ((¬ ∃ a ∈ range (n + 1), IsPal a ∧ IsPal (n - a)) ↔
        n ∈ ({21, 32, 43, 54, 65, 76, 87, 98, 201} : Finset ℕ)) := by
    decide +kernel
  intro n hn
  rw [← key n (mem_range.2 hn)]
  constructor
  · rintro h ⟨a, ha, h1, h2⟩
    exact h ⟨a, n - a, h1, h2, by have := mem_range.1 ha; omega⟩
  · rintro h ⟨a, b, h1, h2, rfl⟩
    exact h ⟨a, mem_range.2 (by omega), h1, by simpa using h2⟩
