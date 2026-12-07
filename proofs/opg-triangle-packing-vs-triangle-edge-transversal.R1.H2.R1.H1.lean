import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1
open Finset SimpleGraph

-- Step opg-triangle-packing-vs-triangle-edge-transversal.R1.H2.R1.H1: hypothesis H1 of reduction opg-triangle-packing-vs-triangle-edge-transversal.R1.H2.R1

/-! All triangles form an edge-disjoint packing, so there are at most k of them; deleting one chosen edge of each (at most k <= 2k edges) leaves no triangle. -/

theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H1 := by
  intro V _ _ G k hk hpack hdisj
  classical
  let Tri : Finset (Finset V) := univ.filter (fun t => G.IsNClique 3 t)
  have hTri : Tri.card ≤ k := by
    apply hpack
    · intro t ht
      exact (mem_filter.mp ht).2
    · intro t ht s hs hts
      exact hdisj t s (mem_filter.mp ht).2 (mem_filter.mp hs).2 hts
  have hex : ∀ t ∈ Tri, ∃ p : V × V, p.1 ∈ t ∧ p.2 ∈ t ∧ p.1 ≠ p.2 := by
    intro t ht
    have h3 := (mem_filter.mp ht).2.card_eq
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < t.card)
    exact ⟨(a, b), ha, hb, hab⟩
  let φ : Tri → Sym2 V := fun t => s((hex t.1 t.2).choose.1, (hex t.1 t.2).choose.2)
  refine ⟨Tri.attach.image φ, ?_, ?_⟩
  · calc (Tri.attach.image φ).card ≤ Tri.attach.card := card_image_le
      _ = Tri.card := card_attach
      _ ≤ k := hTri
      _ ≤ 2 * k := by omega
  · intro t ht
    have htG : G.IsNClique 3 t := ht.mono (deleteEdges_le _)
    have tmem : t ∈ Tri := mem_filter.mpr ⟨mem_univ _, htG⟩
    obtain ⟨h1, h2, hne⟩ := (hex t tmem).choose_spec
    have hadj := ht.1 h1 h2 hne
    rw [deleteEdges_adj] at hadj
    apply hadj.2
    rw [mem_coe, mem_image]
    exact ⟨⟨t, tmem⟩, mem_attach _ _, rfl⟩
