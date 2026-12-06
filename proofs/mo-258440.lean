import OMAStatements.S_mo_258440
import Mathlib
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have key : ∑ T ∈ (univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card
      = ∑ B ∈ 𝓑, (B.powersetCard t).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun B _ => ?_)
    rw [← card_filter]
    congr 1
    ext T
    simp [mem_powersetCard, and_comm]
  have h1 : ∑ T ∈ (univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card
      = ∑ T ∈ (univ : Finset V).powersetCard t, l :=
    sum_congr rfl (fun T hT => hl T (mem_powersetCard.mp hT).2)
  have h2 : ∑ B ∈ 𝓑, (B.powersetCard t).card = ∑ B ∈ 𝓑, k.choose t :=
    sum_congr rfl (fun B hB => by rw [card_powersetCard, hk B hB])
  rw [h1, h2] at key
  simp only [sum_const, card_powersetCard, card_univ, smul_eq_mul] at key
  rw [mul_comm]; exact key
