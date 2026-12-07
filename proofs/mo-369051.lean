import OMAStatements.S_mo_369051
open Finset

namespace OMA.P369051

theorem deg_le (n k : ℕ) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = k)
    (i : Fin n) : (E.filter (fun e => i ∈ e)).card ≤ (n - 1).choose (k - 1) := by
  have h1 : ((univ : Finset (Fin n)).erase i).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [← h1, ← card_powersetCard]
  apply card_le_card_of_injOn (fun e => e.erase i)
  · intro e he
    rw [mem_coe, mem_filter] at he
    rw [mem_coe, mem_powersetCard]
    refine ⟨erase_subset_erase i (subset_univ e), ?_⟩
    rw [card_erase_of_mem he.2, hE e he.1]
  · intro e1 he1 e2 he2 h
    rw [mem_coe, mem_filter] at he1 he2
    have := congrArg (insert i) h
    simp only at this
    rwa [insert_erase he1.2, insert_erase he2.2] at this

theorem sum_deg (n k : ℕ) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = k) :
    ∑ i : Fin n, (E.filter (fun e => i ∈ e)).card = k * E.card := by
  simp only [card_filter]
  rw [sum_comm]
  have : ∀ e ∈ E, (∑ i : Fin n, if i ∈ e then 1 else 0) = k := by
    intro e he
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hE e he]
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

end OMA.P369051

open OMA.P369051 in
theorem OMA.solution : type_of% @OMA.S_mo_369051.main := by
  intro n k E hE
  refine ⟨deg_le n k E hE, ?_⟩
  rw [sum_deg n k E hE]
  exact dvd_mul_right k _
