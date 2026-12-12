import Mathlib

/-! Counting two-step triangle paths with the multiplicity from four-cycles removed. -/

open Finset
open scoped BigOperators Classical

namespace Erdos827.WedgeBudget

private theorem card_filter_indicators {α : Type} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp

/-- A near-complete six-set leaves six unreserved pairs of equal-radius triangles
once the possible duplicate wedges of its unique four-cycle are counted. -/
theorem six_unreserved_pairs {V W : Type} [DecidableEq W]
    (vertices : Finset V) (degree : V → ℕ) (edges : ℕ) (ends picked : Finset W)
    (multiplicity : W → ℕ) (cycle : Prop) [Decidable cycle]
    (vertex_count : vertices.card = 20)
    (degree_bound : ∀ v ∈ vertices, degree v ≤ 3)
    (degree_sum : (∑ v ∈ vertices, degree v) = 2 * edges)
    (minimum_edges : 14 ≤ edges) (cycle_edges : cycle → 15 ≤ edges)
    (count_wedges : (∑ v ∈ vertices, (degree v).choose 2) = ∑ w ∈ ends, multiplicity w)
    (at_most_two : ∀ w ∈ ends, multiplicity w ≤ 2)
    (repetitions : (ends.filter (fun w => multiplicity w = 2)).card ≤ if cycle then 2 else 0)
    (reserved : (ends ∩ picked).card ≤ 2) : 6 ≤ (ends \ picked).card := by
  have lower : 2 * edges ≤ (∑ v ∈ vertices, (degree v).choose 2) + 20 := by
    calc
      2 * edges = ∑ v ∈ vertices, degree v := degree_sum.symm
      _ ≤ ∑ v ∈ vertices, ((degree v).choose 2 + 1) := by
        apply sum_le_sum
        intro v hv
        have small := degree_bound v hv
        generalize h : degree v = d at small ⊢
        interval_cases d <;> decide
      _ = _ := by rw [sum_add_distrib]; simp [vertex_count]
  have upper : (∑ w ∈ ends, multiplicity w) ≤
      ends.card + (ends.filter (fun w => multiplicity w = 2)).card := by
    calc
      _ ≤ ∑ w ∈ ends, (1 + if multiplicity w = 2 then 1 else 0) := by
        apply sum_le_sum
        intro w hw
        have small := at_most_two w hw
        split <;> omega
      _ = _ := by rw [sum_add_distrib, ← card_filter_indicators]; simp
  have partition := card_sdiff_add_card_inter ends picked
  rw [count_wedges] at lower
  by_cases hc : cycle
  · have more := cycle_edges hc
    rw [if_pos hc] at repetitions
    omega
  · rw [if_neg hc] at repetitions
    omega

/-- Sum the local count over near-complete six-sets with a face-multiplicity bound. -/
theorem residual_pairs_charge {H W : Type} [DecidableEq W]
    (near : Finset H) (allPairs picked : Finset W) (pairs : H → Finset W) (m : ℕ)
    (picked_inside : picked ⊆ allPairs) (inside : ∀ C ∈ near, pairs C ⊆ allPairs)
    (minimum : ∀ C ∈ near, 6 ≤ (pairs C \ picked).card)
    (multiplicity : ∀ s ∈ allPairs \ picked, (near.filter (fun C => s ∈ pairs C)).card ≤ m) :
    6 * near.card ≤ m * (allPairs.card - picked.card) := by
  classical
  have filtered (C : H) (hC : C ∈ near) :
      pairs C \ picked = (allPairs \ picked).filter (fun s => s ∈ pairs C) := by
    ext s
    simp only [mem_sdiff, mem_filter]
    exact ⟨fun h => ⟨⟨inside C hC h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  calc
    6 * near.card = ∑ _C ∈ near, (6 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ C ∈ near, (pairs C \ picked).card := sum_le_sum minimum
    _ = ∑ C ∈ near, ∑ s ∈ allPairs \ picked, if s ∈ pairs C then 1 else 0 := by
      apply sum_congr rfl
      intro C hC
      rw [filtered C hC, card_filter_indicators]
    _ = ∑ s ∈ allPairs \ picked, ∑ C ∈ near, if s ∈ pairs C then 1 else 0 := sum_comm
    _ = ∑ s ∈ allPairs \ picked, (near.filter (fun C => s ∈ pairs C)).card := by
      apply sum_congr rfl
      intro s _
      rw [card_filter_indicators]
    _ ≤ ∑ _s ∈ allPairs \ picked, m := sum_le_sum multiplicity
    _ = _ := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset picked_inside, Nat.mul_comm]

/-- The strengthened charge also covers 153 active bases, and it lowers the
deficit by another two when the total number of parallelograms is at least 156. -/
theorem cycle_wedge_deficit
    (D P A H Q T X F K B complete incidences L m : ℕ)
    (triangles : T = Q + P + 5 * H)
    (parity : 2 * T + D = 22644)
    (active : 153 ≤ A) (active_subset : A ≤ P)
    (B_eq : B + 458 * D + 596 * P + 2980 * H = 5802192)
    (budget : 8 * X + 12 * F + 20 * K ≤ B)
    (cycle_budget : 1820 * D + 2360 * P + 11800 * H + 17 * X + 60 * K + 40 * A ≤ 23030280)
    (pairs : 2 * A + 6 * complete ≤ K)
    (complete_count : incidences ≤ 20 * complete)
    (degree_count : H = 0 → 8 * Q ≤ 2 * incidences + 31080 + 5 * X + 13 * F + 6 * L)
    (charge : H = 0 → 6 * L ≤ m * (K - 2 * A))
    (multiplicity_cost : 3 * m * (m - 1) ≤ X) :
    D ≤ 12438 ∧ (154 ≤ P → D ≤ 12436) ∧ (156 ≤ P → D ≤ 12434) := by
  by_cases high : 12436 ≤ D
  · have no_orthocentric : H = 0 := by omega
    let k := K - 2 * A
    have K_eq : K = 2 * A + k := by dsimp [k]; omega
    have slack : 17 * X + 60 * k ≤ 11200 := by omega
    have m_small : m ≤ 15 := by
      by_contra! large
      have hm : 16 ≤ m := by omega
      have hm' : 15 ≤ m - 1 := by omega
      have minimum : 720 ≤ 3 * m * (m - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 hm) hm'
      omega
    have outside_pairs : 24 * incidences ≤ 80 * k := by omega
    have extension_cost : 72 * L ≤ 180 * k := by
      calc
        72 * L = 12 * (6 * L) := by ring
        _ ≤ 12 * (m * k) := Nat.mul_le_mul_left _ (charge no_orthocentric)
        _ = (12 * m) * k := by ring
        _ ≤ 180 * k := Nat.mul_le_mul_right _ (by omega)
    have degree := degree_count no_orthocentric
    have combined : 96 * Q + 520 * A ≤ 372960 + 13 * B := by omega
    have rigidity : 5906 * D + 7652 * P + 520 * A ≤ 74714544 := by omega
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · omega

end Erdos827.WedgeBudget

#print axioms Erdos827.WedgeBudget.six_unreserved_pairs
#print axioms Erdos827.WedgeBudget.residual_pairs_charge
#print axioms Erdos827.WedgeBudget.cycle_wedge_deficit
