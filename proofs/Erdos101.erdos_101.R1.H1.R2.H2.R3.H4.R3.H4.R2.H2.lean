import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2
open Finset Set
-- Credit: @Oceanswave

/-!
Double-counting incidences `(p, L) ∈ S × A` yields `∑ p ∈ S, d(p) = 4 |A|` since each line in `A`
contains four points of `S`. For any `p ∈ S`, distinct lines in `A` through `p` meet only at `p`,
so their remaining triples in `S.erase p` are pairwise disjoint, giving `3 * d(p) ≤ |S| - 1`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2.H2 := by
  classical
  intro S A hA
  have hfour : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have he : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [mem_filter, mem_inter_iff, SetLike.mem_coe, and_comm]
    rw [← ncard_coe_finset, he]
    exact (hA L hL).2
  have hline : ∀ L ∈ A, ∀ {p q : EuclideanSpace ℝ (Fin 2)},
      p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hne
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne
  refine ⟨?_, ?_⟩
  · calc ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
        = ∑ p ∈ S, ∑ L ∈ A, if p ∈ L then 1 else 0 :=
            sum_congr rfl fun p _ => card_filter (fun L => p ∈ L) A
      _ = ∑ L ∈ A, ∑ p ∈ S, if p ∈ L then 1 else 0 := sum_comm
      _ = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card :=
            sum_congr rfl fun L _ => (card_filter (fun p => p ∈ L) S).symm
      _ = ∑ _L ∈ A, 4 := sum_congr rfl fun L hL => hfour L hL
      _ = 4 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    let P := A.filter (fun L => p ∈ L)
    let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun L => (S.filter (fun q => q ∈ L)).erase p
    have hdisj : (P : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint f := by
      intro L hL M hM hne
      obtain ⟨hLA, hpL⟩ := mem_filter.mp (mem_coe.mp hL)
      obtain ⟨hMA, hpM⟩ := mem_filter.mp (mem_coe.mp hM)
      refine disjoint_left.mpr fun q hqL hqM => ?_
      obtain ⟨hqp, hqL'⟩ := mem_erase.mp hqL
      have hqM' := (mem_erase.mp hqM).2
      exact hne ((hline L hLA hpL (mem_filter.mp hqL').2 hqp.symm).symm.trans
        (hline M hMA hpM (mem_filter.mp hqM').2 hqp.symm))
    have hsub : P.biUnion f ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hqf⟩ := mem_biUnion.mp hq
      obtain ⟨hqp, hqS⟩ := mem_erase.mp hqf
      exact mem_erase.mpr ⟨hqp, (mem_filter.mp hqS).1⟩
    calc 3 * P.card
        = ∑ _L ∈ P, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ L ∈ P, (f L).card := sum_congr rfl fun L hL => by
            obtain ⟨hLA, hpL⟩ := mem_filter.mp hL
            dsimp only [f]
            rw [card_erase_of_mem (mem_filter.mpr ⟨hp, hpL⟩), hfour L hLA]
      _ = (P.biUnion f).card := (card_biUnion hdisj).symm
      _ ≤ (S.erase p).card := card_le_card hsub
      _ = S.card - 1 := card_erase_of_mem hp
