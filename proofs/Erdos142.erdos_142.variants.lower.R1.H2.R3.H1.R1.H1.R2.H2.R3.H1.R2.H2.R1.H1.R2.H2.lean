import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H2 := by
  intro N A hN hA
  refine ⟨fun r hr => by omega, ?_⟩
  have hsub : A ⊆ ((range 3).biUnion fun r =>
      ((range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)) ∪
      Finset.Ico (3 * (N / 3)) N := by
    intro a ha
    have haN : a < N := mem_range.mp (hA ha)
    by_cases hlt : a < 3 * (N / 3)
    · apply mem_union_left
      rw [mem_biUnion]
      refine ⟨a % 3, mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
      rw [mem_image]
      have hdecomp : a % 3 + a / 3 * 3 = a := by omega
      refine ⟨a / 3, ?_, hdecomp⟩
      rw [mem_filter, mem_range]
      exact ⟨by omega, by rw [hdecomp]; exact ha⟩
    · apply mem_union_right
      rw [mem_Ico]
      omega
  calc A.card ≤ (((range 3).biUnion fun r =>
      ((range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)) ∪
      Finset.Ico (3 * (N / 3)) N).card := card_le_card hsub
    _ ≤ ((range 3).biUnion fun r =>
      ((range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)).card +
      (Finset.Ico (3 * (N / 3)) N).card := card_union_le _ _
    _ ≤ (∑ r ∈ range 3, ((range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card)
        + 2 := by
      apply Nat.add_le_add
      · refine card_biUnion_le.trans ?_
        exact sum_le_sum fun r _ => card_image_le
      · rw [Nat.card_Ico]
        omega
