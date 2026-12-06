import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib
open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro T C G hG hC
  refine ⟨range T \ G, sdiff_subset, ?_, ?_⟩
  · have hcard : (range T \ G).card = T - G.card := by
      rw [card_sdiff_of_subset hG, card_range]
    have hle : G.card ≤ T := by
      simpa [card_range] using card_le_card hG
    omega
  · intro t ht hnotE
    by_contra hnotG
    exact hnotE (mem_sdiff.mpr ⟨mem_range.mpr ht, hnotG⟩)
