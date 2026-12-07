import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1
open Finset

/-! Proof of Erdos142.erdos_142.variants.lower.R50.H1.R2.H2.R1.H3. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H3

theorem h3_93116 :
    ∀ N m : ℕ, 0 < m → ∀ color : ℕ → Fin m, ∃ c : Fin m,
      N ≤ m * ((range N).filter fun x => color x = c).card := by
  intro N m hm color
  by_contra h
  push Not at h
  have hsum : ∑ c : Fin m, ((range N).filter fun x => color x = c).card = N := by
    have := sum_card_fiberwise_eq_card_filter (range N) (univ : Finset (Fin m)) color
    simpa using this
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  have hmul : ∑ c : Fin m, m * ((range N).filter fun x => color x = c).card <
      ∑ _c : Fin m, N :=
    sum_lt_sum_of_nonempty hne fun c _ => h c
  rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hmul
  exact lt_irrefl (m * N) hmul


end OMA.P_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1.H3 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H3.h3_93116
