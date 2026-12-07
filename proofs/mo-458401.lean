import OMAStatements.S_mo_458401
import Mathlib
open Finset List

open OMA.S_mo_458401

theorem OMA.solution : type_of% @OMA.S_mo_458401.main := by
  intro n _ G
  have every (p : Equiv.Perm (Fin n)) : p ∈ orders n :=
    mem_permsOfList_of_mem fun x _ => by simp
  refine ⟨by simp [orders, length_permsOfList], ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ hg ha => (mem_sdiff.mp ha).2 hg
  · intro e he
    by_cases hg : e ∈ G
    · exact mem_union_left _ hg
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he, hg⟩)
  · rintro H ⟨p, hp⟩
    let cost := fun q : Equiv.Perm (Fin n) => (tour q \ G).card
    have hs : (orders n).argmin cost ≠ none := by
      intro h
      have hn := argmin_eq_none.mp h
      have := every p
      simp [hn] at this
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hs
    have hbest : bestOrder G = q := by
      change ((orders n).argmin cost).getD 1 = q
      simp [hq]
    change cost (bestOrder G) ≤ H.card
    rw [hbest]
    have hqmem : q ∈ (orders n).argmin cost := by simp [hq]
    calc
      cost q ≤ cost p := le_of_mem_argmin (every p) hqmem
      _ ≤ H.card := by
        apply card_le_card
        intro e he
        obtain ⟨ht, hn⟩ := mem_sdiff.mp he
        exact (mem_union.mp (hp ht)).resolve_left hn
