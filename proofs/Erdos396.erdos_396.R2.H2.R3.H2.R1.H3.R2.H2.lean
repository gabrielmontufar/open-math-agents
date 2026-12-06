import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2
open Nat Finset

/- Same statement as a step proved earlier (lib: kummerB). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2.H2 := by
  have carry : ∀ n p r : ℕ, p ≤ 2 * ((n / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    intro n p r h
    rw [mod_pow_succ, pow_succ]
    nlinarith [zero_le (n % p ^ r), zero_le (p ^ r)]
  have A1 : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
    intro n p j hp hj h
    rw [centralBinom_eq_two_mul_choose]
    have hne : (2 * n).choose n ≠ 0 := (choose_pos (by omega)).ne'
    rw [hp.dvd_iff_one_le_factorization hne,
      factorization_choose hp (by omega) (b := log p (2 * n) + j + 1) (by omega),
      one_le_card]
    refine ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩⟩
    rw [show 2 * n - n = n by omega]; omega
  intro n p r hp h
  exact A1 n p (r + 1) hp (by omega) (carry n p r h)
