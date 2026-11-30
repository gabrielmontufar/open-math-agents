import OMAReductions.R_mo_75585_R1

open Finset OMA.S_mo_75585

private theorem generated_members (U : Finset ℕ) (k : ℕ) (hk : k ≠ 0) :
    gen (U.powersetCard k) = (Icc k U.card).biUnion (fun j => U.powersetCard j) := by
  ext B
  unfold gen
  constructor
  · intro hB
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hB
    obtain ⟨hG, hne⟩ := mem_filter.mp hG
    have hsub := mem_powerset.mp hG
    have hU : G.sup id ⊆ U :=
      Finset.sup_le_iff.mpr fun A hA => (mem_powersetCard.mp (hsub hA)).1
    obtain ⟨A, hA⟩ := hne
    have hA_le : A ⊆ G.sup id := Finset.le_sup (f := id) hA
    have hkA := (mem_powersetCard.mp (hsub hA)).2
    have hkG : k ≤ (G.sup id).card := hkA ▸ card_le_card hA_le
    exact mem_biUnion.mpr ⟨(G.sup id).card, mem_Icc.mpr ⟨hkG, card_le_card hU⟩,
      mem_powersetCard.mpr ⟨hU, rfl⟩⟩
  · intro hB
    obtain ⟨j, hj, hB⟩ := mem_biUnion.mp hB
    obtain ⟨hBU, hBj⟩ := mem_powersetCard.mp hB
    have hBk : k ≤ B.card := hBj ▸ (mem_Icc.mp hj).1
    have hsub : B.powersetCard k ⊆ U.powersetCard k := by
      intro A hA
      obtain ⟨hAB, hAk⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨hAB.trans hBU, hAk⟩
    have hsup : (B.powersetCard k).sup id = B := by
      rw [sup_eq_biUnion]
      exact powersetCard_biUnion hk hBk
    exact mem_image.mpr ⟨B.powersetCard k,
      mem_filter.mpr ⟨mem_powerset.mpr hsub, powersetCard_nonempty.mpr hBk⟩, hsup⟩

theorem OMA.solution : OMA.R_mo_75585_R1.H1 := by
  intro n k hk hkn F hF hmembers hbound
  let U := F.sup id
  have hsub : F ⊆ U.powersetCard k := by
    intro A hA
    exact mem_powersetCard.mpr ⟨Finset.le_sup (f := id) hA, hmembers A hA⟩
  have hchoose := card_le_card hsub
  rw [hF, card_powersetCard] at hchoose
  have hkU : k ≤ U.card := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at hchoose
    have := Nat.choose_pos hkn
    omega
  have hUn : U.card = n := by
    have hUle : U.card ≤ n := hbound
    by_contra he
    have hstep : U.card + 1 ≤ n := by omega
    cases k with
    | zero => omega
    | succ j =>
      have hmono := (Nat.choose_mono (j + 1)) hstep
      change (U.card + 1).choose (j + 1) ≤ n.choose (j + 1) at hmono
      rw [Nat.choose_succ_succ] at hmono
      have hupper : U.card.choose j + U.card.choose (j + 1) ≤ U.card.choose (j + 1) :=
        hmono.trans hchoose
      have := Nat.choose_pos (show j ≤ U.card by omega)
      omega
  have hF_eq : F = U.powersetCard k := eq_of_subset_of_card_le hsub (by
    rw [card_powersetCard, hUn, hF])
  have hcount : (gen F).card = ∑ j ∈ Icc k n, n.choose j := by
    rw [hF_eq, generated_members U k (by omega), card_biUnion
      (U.pairwise_disjoint_powersetCard.set_pairwise _)]
    simp only [card_powersetCard, hUn]
  exact ⟨hcount.ge, fun _ => ⟨U, hUn, hF_eq⟩, fun _ => hcount⟩
