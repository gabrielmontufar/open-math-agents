import OMAStatements.S_mo_26663
import Mathlib
open Finset

open OMA.S_mo_26663

theorem OMA.solution : type_of% @OMA.S_mo_26663.main := by
  classical
  intro S hn hgen hT
  have single (t : Cells) (ht : t ∈ triangulations S) :
      (∑ v ∈ S, degree v t) ≤ 2 * S.card.choose 3 := by
    have sub : t ⊆ S.powersetCard 4 := mem_powerset.mp (mem_filter.mp ht).1
    have mesh : IsMesh S t := (mem_filter.mp ht).2
    calc
      _ = ∑ v ∈ S, ∑ c ∈ t, if v ∈ c then 1 else 0 := by simp only [degree, card_filter]
      _ = ∑ c ∈ t, ∑ v ∈ S, if v ∈ c then 1 else 0 := sum_comm
      _ = ∑ c ∈ t, ∑ f ∈ S.powersetCard 3, if f ⊆ c then 1 else 0 := by
        apply sum_congr rfl
        intro c hc
        obtain ⟨hs, hk⟩ := mem_powersetCard.mp (sub hc)
        have hcS : S.filter (fun i => i ∈ c) = c := by
          ext i
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun hi => hs hi
        have he : ((S.powersetCard 3).filter (fun f => f ⊆ c)) = c.powersetCard 3 := by
          ext f
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
          · rintro ⟨h', h⟩; exact ⟨⟨h'.trans hs, h⟩, h'⟩
        rw [← card_filter, hcS, ← card_filter, he, card_powersetCard, hk]
        decide
      _ = ∑ f ∈ S.powersetCard 3, ∑ c ∈ t, if f ⊆ c then 1 else 0 := sum_comm
      _ ≤ ∑ _f ∈ S.powersetCard 3, 2 := by
        apply sum_le_sum
        intro f hf
        rw [← card_filter]
        exact mesh.2.2.2 f hf
      _ = _ := by simp [mul_comm]
  have total := sum_le_sum single
  simp only [sum_const, smul_eq_mul] at total
  have hs : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have ht : (0 : ℝ) < (triangulations S).card := by exact_mod_cast card_pos.mpr hT
  rw [div_le_div_iff₀ (mul_pos ht hs) hs]
  have hh : ((∑ t ∈ triangulations S, ∑ v ∈ S, degree v t : ℕ) : ℝ) ≤ (triangulations S).card * (2 * (S.card.choose 3 : ℝ)) := by exact_mod_cast total
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hs.le
    _ = _ := by ring
