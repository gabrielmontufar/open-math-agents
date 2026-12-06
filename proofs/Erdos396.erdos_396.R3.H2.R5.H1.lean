import OMAReductions.R_Erdos396_erdos_396_R3_H2_R5
open Finset Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R5.H1 := fun p n _ =>
  card_le_card_of_injOn (· + 1) (fun r hr => by
    simp only [mem_coe, mem_filter, mem_range, mem_Ico] at hr ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [mod_pow_succ, pow_succ]
    calc p ^ r * p = p * p ^ r := mul_comm _ _
      _ ≤ 2 * (n / p ^ r % p) * p ^ r := mul_le_mul_right _ hr.2
      _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
      _ ≤ _ := mul_le_mul_left 2 (le_add_left _ _))
    (fun _ _ _ _ h => by dsimp at h; omega)
