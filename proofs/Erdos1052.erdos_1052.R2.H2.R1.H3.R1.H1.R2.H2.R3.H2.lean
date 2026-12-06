import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3
import Mathlib
open Finset Nat

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3.H2 := by
  intro P e
  let F := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
  have h1 : ∏ _p ∈ F, 3 ∣ ∏ p ∈ F, (1 + p ^ e p) := by
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨_, hp3, k, hk⟩ := mem_filter.mp hp
    have h4 : 4 ^ k % 3 = 1 := by rw [pow_mod]; norm_num
    rw [hk, dvd_iff_mod_eq_zero, add_mod, pow_mod, hp3, pow_succ, pow_mul,
      mul_mod, show (2 : ℕ) ^ 2 = 4 by norm_num, h4]
  have h2 : ∏ p ∈ F, (1 + p ^ e p) ∣ ∏ p ∈ P, (1 + p ^ e p) :=
    prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  rw [prod_const] at h1
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by positivity
  exact (prime_three.pow_dvd_iff_le_factorization hne).mp (h1.trans h2)
