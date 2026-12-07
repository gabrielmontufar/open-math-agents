import SixPointWeightCertificates
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RichHyperbola

noncomputable def PairWeightRow.unscaledValue (row : PairWeightRow) (weights : ℕ → ℝ) : ℝ :=
  (row.coefficients.map fun term => (term.2 : ℝ) * weights term.1).sum

noncomputable def PairWeightRow.value (row : PairWeightRow) (weights : ℕ → ℝ) : ℝ :=
  (row.multiplier : ℝ) * row.unscaledValue weights

private theorem fold_coefficients (terms : List (ℕ × ℤ)) (m : ℤ) (i : ℕ) (base : ℤ) :
    terms.foldl (fun acc (j, c) => if i = j then acc + m*c else acc) base =
      base + (terms.map fun (j, c) => if i = j then m*c else 0).sum := by
  induction terms generalizing base with
  | nil => simp
  | cons term terms ih =>
    rcases term with ⟨j, c⟩
    by_cases h : i = j <;> simp [h, ih, add_assoc]

private theorem evaluate_coefficients (terms : List (ℕ × ℤ)) (m : ℤ) (weights : ℕ → ℝ)
    (bounded : ∀ t ∈ terms, t.1 < 15) :
    (∑ i ∈ Finset.range 15, (↑((terms.map fun (j, c) => if i = j then m*c else 0).sum) : ℝ) * weights i) =
      (m : ℝ) * (terms.map fun t => (t.2 : ℝ) * weights t.1).sum := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
    have hb : term.1 ∈ Finset.range 15 := Finset.mem_range.mpr (bounded term (by simp))
    have single :
        (∑ i ∈ Finset.range 15, (↑(if i = term.1 then m*term.2 else 0 : ℤ) : ℝ) * weights i) =
          (m : ℝ) * (term.2 : ℝ) * weights term.1 := by
      rw [Finset.sum_eq_single term.1]
      · simp
      · intro i _ h
        simp [h]
      · exact fun h => (h hb).elim
    have tailBounded : ∀ t ∈ terms, t.1 < 15 := fun t ht => bounded t (List.mem_cons_of_mem _ ht)
    rcases term with ⟨j, c⟩
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    change (∑ i ∈ Finset.range 15, (↑(if i = j then m*c else 0 : ℤ) : ℝ) * weights i) +
      (∑ i ∈ Finset.range 15, (↑((terms.map fun (k, d) => if i = k then m*d else 0).sum) : ℝ) * weights i) =
      (m : ℝ) * ((c : ℝ) * weights j + (terms.map fun t => (t.2 : ℝ) * weights t.1).sum)
    rw [single, ih tailBounded]
    ring

private theorem value_as_column_sum (row : PairWeightRow) (weights : ℕ → ℝ)
    (bounded : ∀ t ∈ row.coefficients, t.1 < 15) :
    row.value weights = ∑ i ∈ Finset.range 15, (row.coefficient i : ℝ) * weights i := by
  unfold PairWeightRow.coefficient PairWeightRow.value PairWeightRow.unscaledValue
  simp only [fold_coefficients, zero_add]
  exact (evaluate_coefficients row.coefficients row.multiplier weights bounded).symm

private theorem sum_values_by_column (rows : List PairWeightRow) (weights : ℕ → ℝ)
    (bounded : ∀ row ∈ rows, ∀ t ∈ row.coefficients, t.1 < 15) :
    (rows.map fun row => row.value weights).sum =
      ∑ i ∈ Finset.range 15, (↑((rows.map fun row => row.coefficient i).sum) : ℝ) * weights i := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [value_as_column_sum row weights (bounded row (by simp)),
      ih (fun r hr => bounded r (List.mem_cons_of_mem _ hr))]

private theorem list_sum_pos_of_member (values : List ℝ)
    (nonneg : ∀ v ∈ values, 0 ≤ v) (positive : ∃ v ∈ values, 0 < v) : 0 < values.sum := by
  induction values with
  | nil => simp at positive
  | cons v values ih =>
    rcases positive with ⟨w, hw, hw0⟩
    have tailNonneg : ∀ t ∈ values, 0 ≤ t := fun t ht => nonneg t (List.mem_cons_of_mem _ ht)
    rw [List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | ht
    · exact add_pos_of_pos_of_nonneg hw0 (List.sum_nonneg tailNonneg)
    · exact add_pos_of_nonneg_of_pos (nonneg v (by simp)) (ih tailNonneg ⟨w, ht, hw0⟩)

private theorem list_sum_zero_of_all_zero (values : List ℝ) (h : ∀ v ∈ values, v = 0) :
    values.sum = 0 := by
  induction values with
  | nil => rfl
  | cons v values ih =>
    simp only [List.sum_cons, h v (by simp), ih (fun t ht => h t (List.mem_cons_of_mem _ ht)), add_zero]

/-- A checked integer weight certificate rules out any weights that satisfy its rows. -/
theorem PairWeightWitness.contradiction (witness : PairWeightWitness) (weights : ℕ → ℝ)
    (checked : witness.valid = true)
    (strict : ∀ row ∈ witness.strict, 0 < row.unscaledValue weights)
    (equal : ∀ row ∈ witness.equal, row.unscaledValue weights = 0) : False := by
  simp only [PairWeightWitness.valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range] at checked
  rcases checked with ⟨⟨⟨somePositive, nonneg⟩, bounded⟩, columns⟩
  have indices : ∀ row ∈ witness.strict ++ witness.equal, ∀ t ∈ row.coefficients, t.1 < 15 := by
    intro row hr t ht
    rcases t with ⟨i, c⟩
    exact (bounded row hr (i, c) ht).1
  have totalZero : ((witness.strict ++ witness.equal).map fun row => row.value weights).sum = 0 := by
    rw [sum_values_by_column _ _ indices]
    apply Finset.sum_eq_zero
    intro i hi
    rw [columns i (Finset.mem_range.mp hi)]
    simp
  have equalZero : (witness.equal.map fun row => row.value weights).sum = 0 := by
    apply list_sum_zero_of_all_zero
    intro value hv
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
    simp [PairWeightRow.value, equal row hr]
  have strictlyPositive : 0 < (witness.strict.map fun row => row.value weights).sum := by
    apply list_sum_pos_of_member
    · intro value hv
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
      have h : (0 : ℝ) ≤ row.multiplier := by exact_mod_cast nonneg row hr
      exact mul_nonneg h (strict row hr).le
    · obtain ⟨row, hr, hm⟩ := somePositive
      have hm' : (0 : ℝ) < row.multiplier := by exact_mod_cast hm
      exact ⟨row.value weights, List.mem_map.mpr ⟨row, hr, rfl⟩, mul_pos hm' (strict row hr)⟩
  rw [List.map_append, List.sum_append, equalZero, add_zero] at totalZero
  exact (ne_of_gt strictlyPositive) totalZero

end RichHyperbola
