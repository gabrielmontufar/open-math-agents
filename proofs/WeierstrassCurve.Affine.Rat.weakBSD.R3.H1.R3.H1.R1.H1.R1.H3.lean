import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1
import Mathlib
open Nat Real Finset

/-! Multiply the prime-power bounds over the factorization. -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H3 := by
  intro f hf hb n hn
  have hn0 : n ≠ 0 := hn.ne'
  have hcard : (n.divisorsAntidiagonal.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [← map_div_right_divisors, card_map, card_divisors hn0, cast_prod]
    simp only [cast_add, cast_one]
  have hpow : ∀ p k : ℕ, √ ((p : ℝ) ^ k) = √ p ^ k := by
    intro p k
    rw [show ((p : ℝ)) ^ k = (√ p ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (cast_nonneg _)]]
    exact sqrt_sq (by positivity)
  have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) =
      ∏ p ∈ n.primeFactors, √ p ^ n.factorization p := by
    have hn' : (n : ℝ) = ((n.factorization.prod fun p k => p ^ k : ℕ) : ℝ) := by
      rw [factorization_prod_pow_eq_self hn0]
    rw [← sqrt_eq_rpow, hn', Finsupp.prod, support_factorization, cast_prod,
      sqrt_prod _ (fun i _ => by positivity)]
    refine prod_congr rfl (fun p _ => ?_)
    rw [cast_pow, hpow]
  rw [hcard, hsqrt, ← prod_mul_distrib,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn0,
    Finsupp.prod, support_factorization, Int.cast_prod, abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _)
    (fun p hp => hb p _ (prime_of_mem_primeFactors hp))
