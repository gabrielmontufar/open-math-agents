import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1
import Mathlib
open Finset

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1
-- Credit: @futurum-dev

/-! Purely combinatorial (the lines are labels). For a label L with fibre size s(L) in {1, 2, 3} let t(L)
be the size of the fibre inside W' (equal to s(L) if s(L) <= 2). Then 6 <= 4 t(L) + 2 s(L) for every L, so
6 |P| <= 4 |W'| + 2 |W|, and with |W| <= 2 |P| this gives |W| <= 4 |W'|. A fibre of W' lies inside a fibre
of W of size at most 2. -/

namespace OMA101Fib

lemma gen {α β : Type*} [DecidableEq α] [DecidableEq β] (W : Finset α) (ℓ : α → β)
    (h3 : ∀ L ∈ W.image ℓ, (W.filter (fun p => ℓ p = L)).card ≤ 3)
    (hav : W.card ≤ 2 * (W.image ℓ).card) :
    W.card ≤ 4 * (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).card ∧
      ∀ L ∈ (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).image ℓ,
        ((W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun p => ℓ p = L)).card ≤ 2 := by
  have hW : W.card = ∑ L ∈ W.image ℓ, (W.filter (fun p => ℓ p = L)).card :=
    card_eq_sum_card_image ℓ W
  have hW' : (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).card
      = ∑ L ∈ W.image ℓ, ((W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun p => ℓ p = L)).card :=
    card_eq_sum_card_fiberwise
      (fun p hp => mem_image_of_mem ℓ (filter_subset _ _ hp))
  have hterm : ∀ L ∈ W.image ℓ, 6 ≤
      4 * ((W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun p => ℓ p = L)).card + 2 * (W.filter (fun p => ℓ p = L)).card := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hL
    have hpos : 0 < (W.filter (fun r => ℓ r = ℓ p)).card :=
      card_pos.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
    by_cases h : (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2
    · have he : (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun r => ℓ r = ℓ p) = W.filter (fun r => ℓ r = ℓ p) := by
        ext r
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hr, -⟩, e⟩
          exact ⟨hr, e⟩
        · rintro ⟨hr, e⟩
          exact ⟨⟨hr, by rw [e]; exact h⟩, e⟩
      rw [he]
      omega
    · omega
  have hsum := sum_le_sum hterm
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← hW, ← hW'] at hsum
  refine ⟨by omega, ?_⟩
  intro L hL
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hL
  exact le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    (mem_filter.1 hp).2

end OMA101Fib

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H2 := by
  intro W q
  intro P h3 hav W'
  have key := OMA101Fib.gen W (fun p => line[ℝ, q, p]) h3 hav
  exact key
