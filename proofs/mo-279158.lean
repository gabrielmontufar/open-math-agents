import OMAStatements.S_mo_279158
open Finset

open OMA.S_mo_279158



theorem OMA.solution : type_of% @OMA.S_mo_279158.main := by
  classical
  intro A B _ _ left right N d hsub hcard
  let choices (a : A) := ((right \ N a).powerset).image (fun t => right \ t)
  have incl : unions left N ⊆ insert ∅ (left.biUnion choices) := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hw
    have hs' := mem_powerset.mp hs
    by_cases h : s.Nonempty
    · obtain ⟨a, ha⟩ := h
      have hwR : s.biUnion N ⊆ right := by
        intro x hx
        obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
        exact hsub b (hs' hb) hx
      apply mem_insert_of_mem
      apply mem_biUnion.mpr
      refine ⟨a, hs' ha, mem_image.mpr ⟨right \ s.biUnion N, ?_, ?_⟩⟩
      · apply mem_powerset.mpr
        intro x hx
        simp only [mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun hxa => hx.2 (mem_biUnion.mpr ⟨a,ha,hxa⟩)⟩
      · ext x
        simp only [mem_sdiff]
        exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,
          fun h => ⟨hwR h, fun hn => hn.2 h⟩⟩
    · have hnil := not_nonempty_iff_eq_empty.mp h
      simp [hnil]
  calc
    _ ≤ (insert ∅ (left.biUnion choices)).card := card_le_card incl
    _ ≤ (left.biUnion choices).card + 1 := card_insert_le _ _
    _ ≤ (∑ a ∈ left, (choices a).card) + 1 := Nat.add_le_add_right card_biUnion_le _
    _ ≤ (∑ _a ∈ left, 2^d) + 1 := by
      apply Nat.add_le_add_right
      apply sum_le_sum
      intro a ha
      exact (card_image_le.trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (hcard a ha)))
    _ = _ := by simp [Nat.add_comm]
