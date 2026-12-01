import OMAReductions.R_arxiv_2603_17434_R1_H2_R1
import Mathlib

/-! Collisions with a quadratic term cannot have smaller-base index three
or a positive multiple of four. The latter exclusion uses a coprime
factorization into evaluations of the two rescaled Chebyshev polynomials. -/

namespace OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1

open Polynomial.Chebyshev

private noncomputable def second (x i : ℤ) : ℤ := (S ℤ i).eval x

private noncomputable def first (x i : ℤ) : ℤ := (C ℤ i).eval x

def H1 : Prop := ∀ a b i : ℕ, 3 ≤ a → a < b → 4 < i → i % 4 ≠ 0 →
  (S ℤ (i : ℤ)).eval (a : ℤ) = (S ℤ 2).eval (b : ℤ) →
  ∃ p e : ℕ, p.Prime ∧ 2 < p ∧ (S ℤ (i : ℤ)).eval (a : ℤ) = (p : ℤ) ^ e

def H2 : Prop := ∀ a b i j : ℕ, 3 ≤ a → a < b → 2 ≤ i → 3 ≤ j →
  (S ℤ (i : ℤ)).eval (a : ℤ) = (S ℤ (j : ℤ)).eval (b : ℤ) →
  ∃ p e : ℕ, p.Prime ∧ 2 < p ∧ (S ℤ (i : ℤ)).eval (a : ℤ) = (p : ℤ) ^ e

section

private theorem second_next (x i : ℤ) :
    second x (i + 1) = x * second x i - second x (i - 1) := by
  simpa only [second, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    using congrArg (Polynomial.eval x) (S_add_one ℤ i)

private theorem second_add (x i : ℤ) (j : ℕ) :
    second x (i + j) = second x i * second x j - second x (i - 1) * second x ((j : ℤ) - 1) ∧
    second x (i + j - 1) = second x i * second x ((j : ℤ) - 1) -
      second x (i - 1) * second x ((j : ℤ) - 2) := by
  induction j with
  | zero => norm_num [second]
  | succ j ih =>
    simp only [Nat.cast_succ]
    rcases ih with ⟨h, hp⟩
    have h₀ : (j : ℤ) + 1 - 1 = j := by omega
    have h₁ : (j : ℤ) + 1 - 2 = (j : ℤ) - 1 := by omega
    rw [h₀, h₁, show i + ((j : ℤ) + 1) - 1 = i + j by ring]
    refine ⟨?_, h⟩
    rw [show i + ((j : ℤ) + 1) = (i + j) + 1 by ring,
      second_next x (i + j), h, hp, second_next x j]
    ring

private theorem second_invariant (x i : ℤ) :
    second x (i - 1) ^ 2 + second x i ^ 2 - x * second x (i - 1) * second x i = 1 := by
  have h := congrArg (Polynomial.eval x) (S_sq_add_S_sq ℤ (i - 1))
  rw [show i - 1 + 1 = i by ring] at h
  simpa only [second, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] using h

private theorem first_eq (x i : ℤ) :
    first x i = 2 * second x i - x * second x (i - 1) := by
  simpa only [first, second, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] using congrArg (Polynomial.eval x) (C_eq_S_sub_X_mul_S ℤ i)

private theorem second_double (x : ℤ) (i : ℕ) :
    second x ((i : ℤ) + i) + 1 = second x i * first x i := by
  rw [(second_add x i i).1, first_eq]
  linear_combination -(second_invariant x i)

private theorem first_double (x i : ℤ) : first x (i + i) = first x i ^ 2 - 2 := by
  have h := congrArg (Polynomial.eval x) (C_mul_C ℤ i i)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, sub_self, C_zero,
    Polynomial.eval_ofNat] at h
  unfold first
  linear_combination -h

private theorem second_positive (x : ℤ) (hx : 2 ≤ x) (i : ℕ) :
    0 < second x i ∧ second x i ≤ second x ((i : ℤ) + 1) := by
  induction i with
  | zero => simpa [second] using (show (0 : ℤ) < 1 ∧ 1 ≤ x by omega)
  | succ i ih =>
    simp only [Nat.cast_succ]
    have hp : 0 < second x ((i : ℤ) + 1) := ih.1.trans_le ih.2
    refine ⟨hp, ?_⟩
    rw [second_next x ((i : ℤ) + 1), show (i : ℤ) + 1 - 1 = i by omega]
    have hm := mul_nonneg (show 0 ≤ x - 2 by omega) hp.le
    linarith [ih.2]

private theorem coprime_even (x : ℤ) (m : ℕ) : IsCoprime (second x (2 * (m : ℤ))) x := by
  induction m with
  | zero => simp [second]
  | succ m ih =>
    obtain ⟨u, v, huv⟩ := ih
    refine ⟨-u, v + u * second x (2 * (m : ℤ) + 1), ?_⟩
    simp only [Nat.cast_succ]
    rw [show 2 * ((m : ℤ) + 1) = (2 * (m : ℤ) + 1) + 1 by ring, second_next,
      show 2 * (m : ℤ) + 1 - 1 = 2 * (m : ℤ) by ring]
    linear_combination huv

private theorem coprime_trace (x : ℤ) (m : ℕ) :
    IsCoprime (first x (2 * (m : ℤ))) (second x (2 * (m : ℤ))) := by
  let i : ℤ := 2 * (m : ℤ)
  have hconsecutive : IsCoprime (second x i) (second x (i - 1)) := by
    refine ⟨second x i, second x (i - 1) - x * second x i, ?_⟩
    linear_combination second_invariant x i
  obtain ⟨u, v, huv⟩ := (coprime_even x m).mul_right hconsecutive
  change u * second x i + v * (x * second x (i - 1)) = 1 at huv
  change IsCoprime (first x i) (second x i)
  refine ⟨-v, u + 2 * v, ?_⟩
  rw [first_eq]
  linear_combination huv

private theorem not_square_trace (y z : ℤ) : y ^ 2 - 2 ≠ z ^ 2 := by
  intro h
  have hm := congrArg (fun t : ℤ => t % 4) (show y ^ 2 = z ^ 2 + 2 by linarith)
  change y ^ 2 % 4 = (z ^ 2 + 2) % 4 at hm
  rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four] at hm
  omega

private theorem no_multiple_of_four (x b : ℤ) (hx : 2 ≤ x) (m : ℕ) :
    second x (4 * (m : ℤ)) + 1 ≠ b ^ 2 := by
  intro h
  have hd := second_double x (2 * m)
  push_cast at hd
  rw [show 2 * (m : ℤ) + 2 * (m : ℤ) = 4 * (m : ℤ) by ring, h] at hd
  have hp := (second_positive x hx (2 * m)).1
  push_cast at hp
  have hc : 0 ≤ first x (2 * (m : ℤ)) := by
    by_contra! hneg
    have hmul := mul_neg_of_pos_of_neg hp hneg
    linarith [sq_nonneg b]
  have heq : first x (2 * (m : ℤ)) * second x (2 * (m : ℤ)) = b ^ 2 := by
    rw [mul_comm, ← hd]
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime (coprime_trace x m) heq
  · rw [show 2 * (m : ℤ) = (m : ℤ) + m by ring, first_double] at hz
    exact not_square_trace _ _ hz
  · have hz0 : z ^ 2 = 0 := by nlinarith [sq_nonneg z]
    have hc0 : first x (2 * (m : ℤ)) = 0 := by linarith
    rw [show 2 * (m : ℤ) = (m : ℤ) + m by ring, first_double] at hc0
    exact not_square_trace _ 0 (by simpa using hc0)

private theorem no_three (x b : ℤ) (hx : 3 ≤ x) : second x 3 + 1 ≠ b ^ 2 := by
  intro h
  have h₃ : second x 3 = x * (x ^ 2 - 1) - x := by
    simpa [second, S_two] using second_next x 2
  have heq : (x ^ 2 + x - 1) * (x - 1) = b ^ 2 := by rw [← h, h₃]; ring
  have hg : IsCoprime (x ^ 2 + x - 1) (x - 1) := ⟨1, -(x + 2), by ring⟩
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime hg heq
  · have hn := abs_nonneg z
    rw [← sq_abs z] at hz
    by_cases hl : |z| ≤ x
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ x + |z| by omega)]
    · have hu : x + 1 ≤ |z| := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ |z| + (x + 1) by omega)]
  · nlinarith [sq_nonneg z, sq_nonneg x]

end

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R1_H2_R1.H2 := by
  intro h₁ h₂ a b i j ha hab hi hj heq
  by_cases hj' : j = 2
  · subst j
    have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℤ) < b := by exact_mod_cast hab
    have hs : second (a : ℤ) (i : ℤ) + 1 = (b : ℤ) ^ 2 := by
      change second (a : ℤ) (i : ℤ) = second (b : ℤ) 2 at heq
      rw [heq]
      simp [second, S_two]
    have hn2 : i ≠ 2 := by
      intro h
      subst i
      norm_num [second, S_two] at hs
      nlinarith [mul_pos (show (0 : ℤ) < b - a by omega) (show (0 : ℤ) < b + a by omega)]
    have hn3 : i ≠ 3 := by
      intro h
      subst i
      exact no_three a b ha' hs
    have hm : i % 4 ≠ 0 := by
      intro h
      have hi' : i = 4 * (i / 4) := by omega
      have hz : (i : ℤ) = 4 * ((i / 4 : ℕ) : ℤ) := by exact_mod_cast hi'
      rw [hz] at hs
      exact no_multiple_of_four a b (by omega) (i / 4) hs
    exact h₁ a b i ha hab (by omega) hm heq
  · exact h₂ a b i j ha hab hi (by omega) heq

end OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1
