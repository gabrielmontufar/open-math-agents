import OMAReductions.R_mse_3271457_R1
import Mathlib.Tactic

/-! Odd alternating partial sums are negative. The even partial sums grow,
so beyond the two known prime values a small prime divisor certifies compositeness. -/

namespace OMA.R_mse_3271457_R1_H2_R1

open OMA.S_mse_3271457

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n % 4 = 0 →
    (∀ p : ℕ, p.Prime → p ≤ 97 → ¬ p ∣ (alternatingPrimePowerSum n).toNat) →
    ¬ (alternatingPrimePowerSum n).toNat.Prime

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → n % 4 = 2 →
    (∀ p : ℕ, p.Prime → p ≤ 97 → ¬ p ∣ (alternatingPrimePowerSum n).toNat) →
    ¬ (alternatingPrimePowerSum n).toNat.Prime

section

private theorem increasing_weight :
    StrictMono (fun i : ℕ => (Nat.nth Nat.Prime i : ℤ) ^ Nat.nth Nat.Prime i) := by
  intro i j hij
  have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime j :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime hij
  have hp : (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have h1 : (Nat.nth Nat.Prime i) ^ (Nat.nth Nat.Prime i) <
      (Nat.nth Nat.Prime j) ^ (Nat.nth Nat.Prime i) :=
    Nat.pow_lt_pow_left hlt (by have := hp.pos; omega)
  have h2 : (Nat.nth Nat.Prime j) ^ (Nat.nth Nat.Prime i) ≤
      (Nat.nth Nat.Prime j) ^ (Nat.nth Nat.Prime j) :=
    Nat.pow_le_pow_right (by omega) hlt.le
  change (Nat.nth Nat.Prime i : ℤ) ^ Nat.nth Nat.Prime i <
    (Nat.nth Nat.Prime j : ℤ) ^ Nat.nth Nat.Prime j
  exact_mod_cast (h1.trans_le h2)

private theorem alternating_succ (n : ℕ) :
    alternatingPrimePowerSum (n + 1) = alternatingPrimePowerSum n +
      (-1 : ℤ) ^ (n + 1) * (Nat.nth Nat.Prime n : ℤ) ^ Nat.nth Nat.Prime n := by
  unfold alternatingPrimePowerSum
  rw [Finset.sum_range_succ]

private theorem alternating_two (n : ℕ) :
    alternatingPrimePowerSum (n + 2) = alternatingPrimePowerSum n +
      (-1 : ℤ) ^ (n + 1) *
        ((Nat.nth Nat.Prime n : ℤ) ^ Nat.nth Nat.Prime n -
          (Nat.nth Nat.Prime (n + 1) : ℤ) ^ Nat.nth Nat.Prime (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, alternating_succ (n + 1), alternating_succ n,
    pow_succ (-1 : ℤ) (n + 1)]
  ring

private theorem sign_even (k : ℕ) : (-1 : ℤ) ^ (2 * k) = 1 := by
  norm_num [pow_mul]

private theorem sign_odd (k : ℕ) : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
  simp only [pow_succ, sign_even, one_mul]

private theorem odd_negative (k : ℕ) : alternatingPrimePowerSum (2 * k + 1) < 0 := by
  induction k with
  | zero => norm_num [alternatingPrimePowerSum, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two]
  | succ k ih =>
    have he := alternating_two (2 * k + 1)
    have hs : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sign_even]
    rw [hs] at he
    have hw := increasing_weight (Nat.lt_succ_self (2 * k + 1))
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
    linarith only [ih, he, hw]

private theorem even_increases : StrictMono (fun k : ℕ => alternatingPrimePowerSum (2 * k)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change alternatingPrimePowerSum (2 * k) < alternatingPrimePowerSum (2 * (k + 1))
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, alternating_two, sign_odd]
  have hw := increasing_weight (Nat.lt_succ_self (2 * k))
  linarith only [hw]

private theorem alternating_two_value : alternatingPrimePowerSum 2 = 23 := by
  norm_num [alternatingPrimePowerSum, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three]

private theorem alternating_four_value : alternatingPrimePowerSum 4 = 820441 := by
  have h5 := Nat.nth_count (show Nat.Prime 5 by decide)
  have h7 := Nat.nth_count (show Nat.Prime 7 by decide)
  rw [show Nat.count Nat.Prime 5 = 2 by decide] at h5
  rw [show Nat.count Nat.Prime 7 = 3 by decide] at h7
  norm_num [alternatingPrimePowerSum, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, h5, h7]

set_option maxRecDepth 16384 in
private theorem prime_820441 : Nat.Prime 820441 := by
  decide +kernel

end

theorem main : H1 → H2 → OMA.R_mse_3271457_R1.H2 := by
  intro h0 h2 n hn
  by_cases hSmall : n = 2 ∨ n = 4
  · rcases hSmall with rfl | rfl
    · rw [alternating_two_value]
      refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
      change Nat.Prime 23
      decide
    · rw [alternating_four_value]
      refine ⟨fun _ => Or.inr rfl, fun _ => ?_⟩
      change Nat.Prime 820441
      exact prime_820441
  · refine ⟨?_, fun h => (hSmall h).elim⟩
    intro hPrime
    exfalso
    by_cases hOdd : n % 2 = 1
    · have hEq : 2 * (n / 2) + 1 = n := by omega
      have hNeg := odd_negative (n / 2)
      rw [hEq] at hNeg
      have hZero : (alternatingPrimePowerSum n).toNat = 0 := by omega
      simpa [hZero] using hPrime
    · have h4 : 4 < n := by omega
      have hEvenEq : 2 * (n / 2) = n := by omega
      have hVal := even_increases.monotone (show 2 ≤ n / 2 by omega)
      change alternatingPrimePowerSum (2 * 2) ≤ alternatingPrimePowerSum (2 * (n / 2)) at hVal
      rw [show 2 * 2 = 4 by decide, hEvenEq, alternating_four_value] at hVal
      have hSurvivor (p : ℕ) (hp : p.Prime) (hpSmall : p ≤ 97) :
          ¬ p ∣ (alternatingPrimePowerSum n).toNat := by
        intro hd
        have hp2 := hp.two_le
        rcases (Nat.dvd_prime hPrime).mp hd with h | h <;> omega
      rcases (show n % 4 = 0 ∨ n % 4 = 2 by omega) with hn0 | hn2
      · exact h0 n h4 hn0 hSurvivor hPrime
      · exact h2 n h4 hn2 hSurvivor hPrime

end OMA.R_mse_3271457_R1_H2_R1
