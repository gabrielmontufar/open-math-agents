import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2
open Finset Function

-- Step opg-coloring-the-union-of-degenerate-graphs.R2.H1: hypothesis H1 of reduction opg-coloring-the-union-of-degenerate-graphs.R2
-- Credit: @circular-reference-101
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)     [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],     IsDegenerate G₁ 1 → IsDegenerate G₂ 2 →     (∀ v, (univ.filter (fun w => G₁.Adj v w)).card ≤ 2) →     (G₁ ⊔ G₂).Colorable 5

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1 := by
  intro V _ _ G₁ G₂ _ _ _ h2 hmax
  have key : ∀ S : Finset V, ∃ c : V → Fin 5,
      ∀ a ∈ S, ∀ b ∈ S, (G₁.Adj a b ∨ G₂.Adj a b) → c a ≠ c b := by
    intro S
    induction S using strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h2 S hS
      obtain ⟨c, hc⟩ := ih (S.erase v) (erase_ssubset hv)
      let N := (univ.filter fun w => G₁.Adj v w) ∪ (S.filter fun w => G₂.Adj v w)
      have hcard : (N.image c).card < 5 := by
        have h3 : N.card ≤ 4 :=
          le_trans (card_union_le _ _) (Nat.add_le_add (hmax v) hdeg)
        exact lt_of_le_of_lt (le_trans card_image_le h3) (by omega)
      have hex : ∃ x : Fin 5, x ∉ N.image c := by
        by_contra hcon
        push Not at hcon
        have : (univ : Finset (Fin 5)) ⊆ N.image c := fun x _ => hcon x
        have := card_le_card this
        simp at this
        omega
      obtain ⟨x, hx⟩ := hex
      have good : ∀ b ∈ S, (G₁.Adj v b ∨ G₂.Adj v b) → b ≠ v → x ≠ c b := by
        intro b hb hab _ heq
        apply hx
        rw [heq]
        apply mem_image_of_mem
        rcases hab with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hb, h⟩)
      refine ⟨update c v x, ?_⟩
      intro a ha b hb hab
      have hne : a ≠ b := by
        rcases hab with h | h
        · exact h.ne
        · exact h.ne
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := hne.symm
        rw [update_self, update_of_ne hbv]
        exact good b hb hab hbv
      · by_cases hbv : b = v
        · subst hbv
          rw [update_self, update_of_ne hav]
          exact (good a ha (hab.imp (fun h => h.symm) (fun h => h.symm)) hav).symm
        · rw [update_of_ne hav, update_of_ne hbv]
          exact hc a (mem_erase.mpr ⟨hav, ha⟩) b (mem_erase.mpr ⟨hbv, hb⟩) hab
  obtain ⟨c, hc⟩ := key univ
  exact ⟨SimpleGraph.Coloring.mk c fun {a b} h =>
    hc a (mem_univ _) b (mem_univ _) h⟩
