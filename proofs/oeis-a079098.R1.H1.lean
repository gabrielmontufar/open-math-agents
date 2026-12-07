import OMAReductions.R_oeis_a079098_R1
open Real Nat

-- Step oeis-a079098.R1.H1: hypothesis H1 of reduction oeis-a079098.R1

/-! Primes increase, so the next prime is p + 1 + d with d^2 < 4p, hence d < 2 sqrt p and the next prime is below (sqrt p + 1)^2. -/

theorem OMA.solution : OMA.R_oeis_a079098_R1.H1 := by
  intro h i hi
  have key := h i hi
  have hlt : OMA.S_oeis_a079098.prime i < OMA.S_oeis_a079098.prime (i + 1) := by
    unfold OMA.S_oeis_a079098.prime
    apply nth_strictMono infinite_setOfPred_prime
    omega
  set p := OMA.S_oeis_a079098.prime i with hp
  set q := OMA.S_oeis_a079098.prime (i + 1) with hq
  obtain ⟨d, hd⟩ : ∃ d, q = p + 1 + d := ⟨q - p - 1, by omega⟩
  have hd' : q - p - 1 = d := by omega
  rw [hd'] at key
  have keyR : (d : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast key
  have hp0 : (0 : ℝ) ≤ p := cast_nonneg _
  have hs := sq_sqrt hp0
  have hs0 := sqrt_nonneg (p : ℝ)
  have hd0 : (0 : ℝ) ≤ d := cast_nonneg _
  have hdlt : (d : ℝ) < 2 * √ p := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul hc hc (by positivity) hd0]
  have hq' : √ (q : ℝ) < √ p + 1 := by
    rw [sqrt_lt' (by linarith)]
    rw [hd]
    push_cast
    nlinarith
  linarith
