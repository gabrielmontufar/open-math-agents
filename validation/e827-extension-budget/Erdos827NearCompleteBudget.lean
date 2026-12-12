import Mathlib

/-! The residual collision budget and the deficit bound for the high-cycle branch. -/

open Finset
open scoped BigOperators Classical

namespace Erdos827.NearCompleteBudget

private theorem card_filter_indicators {α : Type} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp

/-- Every near-complete six-set requires at least three collisions outside the pairs
selected for the four-cycle faces. The same remaining pair is used at most m times. -/
theorem residual_collision_charge {H W : Type} [DecidableEq W]
    (near : Finset H) (allPairs picked : Finset W) (pairs : H → Finset W) (m : ℕ)
    (picked_inside : picked ⊆ allPairs) (inside : ∀ C ∈ near, pairs C ⊆ allPairs)
    (four : ∀ C ∈ near, 4 ≤ (pairs C).card)
    (five_if_picked : ∀ C ∈ near, 0 < (pairs C ∩ picked).card → 5 ≤ (pairs C).card)
    (at_most_two_picked : ∀ C ∈ near, (pairs C ∩ picked).card ≤ 2)
    (multiplicity : ∀ s ∈ allPairs \ picked, (near.filter (fun C => s ∈ pairs C)).card ≤ m) :
    3 * near.card ≤ m * (allPairs.card - picked.card) := by
  classical
  have minimum (C : H) (hC : C ∈ near) : 3 ≤ (pairs C \ picked).card := by
    have count := card_sdiff_add_card_inter (pairs C) picked
    by_cases used : 0 < (pairs C ∩ picked).card
    · have many := five_if_picked C hC used
      have at_most_two := at_most_two_picked C hC
      omega
    · have many := four C hC
      omega
  have filtered (C : H) (hC : C ∈ near) :
      pairs C \ picked = (allPairs \ picked).filter (fun s => s ∈ pairs C) := by
    ext s
    simp only [mem_sdiff,mem_filter]
    exact ⟨fun h => ⟨⟨inside C hC h.1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  calc
    3 * near.card = ∑ _C ∈ near, (3 : ℕ) := by simp [Nat.mul_comm]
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

private theorem absorb_multiplicity (m X k : ℕ)
    (cost : 3*m*(m-1) ≤ X) (slack : 17*X+60*k ≤ 5040) :
    24*m*k ≤ 180*k+44*X := by
  have m_small : m ≤ 10 := by
    by_contra! large
    have hm : 11 ≤ m := by omega
    have hm' : 10 ≤ m-1 := by omega
    have minimum : 330 ≤ 3*m*(m-1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hm) hm'
    omega
  interval_cases m <;> norm_num at cost ⊢ <;> omega

/-- The high four-cycle branch has deficit at most 12436 after reserving the
selected pairs and charging the remaining pairs to nearly complete six-sets. -/
theorem cycle_near_complete_bound
    (D P A H Q T X F K B complete incidences L m : ℕ)
    (triangles : T = Q+P+5*H)
    (parity : 2*T+D = 22644)
    (active : 154 ≤ A) (active_subset : A ≤ P)
    (B_eq : B+458*D+596*P+2980*H = 5802192)
    (budget : 8*X+12*F+20*K ≤ B)
    (cycle_budget : 1820*D+2360*P+11800*H+17*X+60*K+40*A ≤ 23030280)
    (pairs : 2*A+6*complete ≤ K)
    (complete_count : incidences ≤ 20*complete)
    (degree_count : H = 0 → 8*Q ≤ 2*incidences+31080+5*X+13*F+6*L)
    (charge : H = 0 → 3*L ≤ m*(K-2*A))
    (multiplicity_cost : 3*m*(m-1) ≤ X) :
    D ≤ 12436 := by
  by_contra! large
  have at_least : 12438 ≤ D := by omega
  have no_orthocentric : H = 0 := by omega
  let k := K-2*A
  have K_eq : K = 2*A+k := by dsimp [k]; omega
  have slack : 17*X+60*k ≤ 5040 := by omega
  have absorb := absorb_multiplicity m X k multiplicity_cost slack
  have outside_pairs : 24*incidences ≤ 80*k := by omega
  have extension_cost : 72*L ≤ 180*k+44*X := by
    calc
      _ = 24*(3*L) := by ring
      _ ≤ 24*(m*k) := Nat.mul_le_mul_left _ (charge no_orthocentric)
      _ = 24*m*k := by ring
      _ ≤ _ := absorb
  have degree := degree_count no_orthocentric
  have nearly : 96*Q + 520*A ≤ 372960+13*B := by omega
  have rigidity : 5906*D+7652*P+520*A ≤ 74714544 := by omega
  omega

end Erdos827.NearCompleteBudget

#print axioms Erdos827.NearCompleteBudget.residual_collision_charge
#print axioms Erdos827.NearCompleteBudget.cycle_near_complete_bound
