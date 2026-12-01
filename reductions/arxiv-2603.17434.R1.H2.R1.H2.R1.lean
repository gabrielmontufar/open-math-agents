import OMAReductions.R_arxiv_2603_17434_R1_H2_R1
import Mathlib

/-! Remove the indices three, five, six and positive multiples of four from the
quadratic collision case. For odd smaller bases transfer the classification
of square terms of two Lehmer sequences through coprime factorizations. -/

namespace OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1

open Polynomial.Chebyshev

private noncomputable def second (x i : ℤ) : ℤ := (S ℤ i).eval x

private noncomputable def first (x i : ℤ) : ℤ := (C ℤ i).eval x

private noncomputable def difference (x : ℤ) (m : ℕ) : ℤ :=
  second x m - second x ((m : ℤ) - 1)

def H1 : Prop :=
  (∀ x m : ℕ, 3 ≤ x → x % 2 = 1 → 3 ≤ m → ∀ z : ℤ, difference x m ≠ z ^ 2) ∧
  (∀ x m : ℕ, 3 ≤ x → x % 2 = 1 → 2 ≤ m → ∀ z : ℤ, first x (2 * (m : ℤ) + 1) ≠ x * z ^ 2)

def H2 : Prop := ∀ a b i : ℕ, 3 ≤ a → a < b → a % 2 = 0 → 6 < i → i % 4 ≠ 0 →
  (S ℤ (i : ℤ)).eval (a : ℤ) = (S ℤ 2).eval (b : ℤ) →
  ∃ p e : ℕ, p.Prime ∧ 2 < p ∧ (S ℤ (i : ℤ)).eval (a : ℤ) = (p : ℤ) ^ e

def H3 : Prop := ∀ a b i j : ℕ, 3 ≤ a → a < b → 2 ≤ i → 3 ≤ j →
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

private theorem second_coprime_consecutive (x i : ℤ) :
    IsCoprime (second x i) (second x (i - 1)) := by
  refine ⟨second x i, second x (i - 1) - x * second x i, ?_⟩
  linear_combination second_invariant x i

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
  have hconsecutive := second_coprime_consecutive x i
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

private theorem cancel_square_factor {x b value : ℤ} (hx : x ≠ 0)
    (h : b ^ 2 = x ^ 2 * value) : ∃ w : ℤ, value = w ^ 2 := by
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨value, h⟩
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero 2 hx) ?_⟩
  rw [← h, hw, mul_pow]

private theorem square_of_nonneg_coprime {u v b : ℤ} (hu : 0 ≤ u)
    (hc : IsCoprime u v) (h : u * v = b ^ 2) : ∃ w : ℤ, u = w ^ 2 := by
  obtain ⟨w, hw | hw⟩ := Int.sq_of_isCoprime hc h
  · exact ⟨w, hw⟩
  · exact ⟨0, by nlinarith [sq_nonneg w]⟩

private theorem no_six (x b : ℤ) (hx : 3 ≤ x) : second x 6 + 1 ≠ b ^ 2 := by
  intro hb
  have factor : second x 6 + 1 = x ^ 2 * ((x ^ 2 - 2) * (x ^ 2 - 3)) := by
    have atThree := second_next x 2
    have atFour := second_next x 3
    have atFive := second_next x 4
    have atSix := second_next x 5
    norm_num at atThree atFour atFive atSix
    rw [atSix, atFive, atFour, atThree]
    simp [second, S_two]
    ring
  obtain ⟨w, hw⟩ := cancel_square_factor (by omega : x ≠ 0) (hb.symm.trans factor)
  have hc : IsCoprime (x ^ 2 - 2) (x ^ 2 - 3) := ⟨1, -1, by ring⟩
  have positive : 0 ≤ x ^ 2 - 2 := by
    nlinarith [mul_nonneg (show 0 ≤ x - 3 by omega) (show 0 ≤ x + 3 by omega)]
  obtain ⟨z, hz⟩ := square_of_nonneg_coprime positive hc hw
  exact not_square_trace x z hz

private theorem difference_coprime (x : ℤ) (m : ℕ) : IsCoprime (difference x m) x := by
  have next (j : ℕ) : difference x (j + 2) = x * difference x (j + 1) - difference x j := by
    have h₀ := second_next x j
    have h₁ := second_next x ((j : ℤ) + 1)
    rw [show (j : ℤ) + 1 - 1 = j by ring] at h₁
    unfold difference
    push_cast
    rw [show (j : ℤ) + 2 = (j : ℤ) + 1 + 1 by ring,
      show (j : ℤ) + 1 + 1 - 1 = (j : ℤ) + 1 by ring,
      show (j : ℤ) + 1 - 1 = j by ring]
    linear_combination h₁ - h₀
  have pairs (j : ℕ) : IsCoprime (difference x j) x ∧ IsCoprime (difference x (j + 1)) x := by
    induction j with
    | zero =>
      refine ⟨?_, ⟨-1, 1, ?_⟩⟩ <;> simp [difference, second] <;> ring
    | succ j ih =>
      obtain ⟨u, v, huv⟩ := ih.1
      refine ⟨ih.2, ⟨-u, v + u * difference x (j + 1), ?_⟩⟩
      rw [show j.succ + 1 = j + 2 by omega, next]
      linear_combination huv
  exact (pairs m).1

private theorem odd_index_square_difference (x b : ℤ) (hx : 3 ≤ x) (m : ℕ) (hm : 1 ≤ m)
    (h : second x (2 * (m : ℤ) + 1) + 1 = b ^ 2) : ∃ z : ℤ, difference x m = z ^ 2 := by
  let tail := second x ((m : ℤ) + 1) + second x m
  have tailEq : tail = difference x m + x * second x m := by
    unfold tail difference
    rw [second_next x m]
    ring
  have split : second x (2 * (m : ℤ) + 1) =
      second x m * second x ((m : ℤ) + 1) - second x ((m : ℤ) - 1) * second x m := by
    simpa only [Nat.cast_succ, show (m : ℤ) + 1 - 1 = m by ring,
      show (m : ℤ) + ((m : ℤ) + 1) = 2 * (m : ℤ) + 1 by ring]
      using (second_add x m (m + 1)).1
  have cassini : second x m ^ 2 - second x ((m : ℤ) + 1) * second x ((m : ℤ) - 1) = 1 := by
    rw [second_next x m]
    linear_combination second_invariant x (m : ℤ)
  have product : difference x m * tail = b ^ 2 := by
    rw [← h, split]
    unfold difference tail
    linear_combination cassini
  have hc : IsCoprime (difference x m) (second x m) := by
    obtain ⟨u, v, huv⟩ := second_coprime_consecutive x m
    refine ⟨-v, u + v, ?_⟩
    unfold difference
    linear_combination huv
  have htail : IsCoprime (difference x m) tail := by
    obtain ⟨u, v, huv⟩ := (difference_coprime x m).mul_right hc
    refine ⟨u - v, v, ?_⟩
    rw [tailEq]
    linear_combination huv
  have prev : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have monotone := (second_positive x (by omega) (m - 1)).2
  rw [prev, show (m : ℤ) - 1 + 1 = m by ring] at monotone
  exact square_of_nonneg_coprime (sub_nonneg.mpr monotone) htail product

private theorem no_five (x b : ℤ) (hx : 3 ≤ x) : second x 5 + 1 ≠ b ^ 2 := by
  intro hb
  obtain ⟨z, hz⟩ := odd_index_square_difference x b hx 2 (by decide) (by simpa using hb)
  norm_num [difference, second, S_two] at hz
  rw [← sq_abs z] at hz
  have hn := abs_nonneg z
  by_cases above : x ≤ |z|
  · nlinarith [mul_nonneg (sub_nonneg.mpr above) (show 0 ≤ |z| + x by omega)]
  · have below : |z| ≤ x - 1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr below) (show 0 ≤ (x - 1) + |z| by omega)]

private theorem odd_second_dvd (x : ℤ) (m : ℕ) : x ∣ second x (2 * (m : ℤ) + 1) := by
  induction m with
  | zero => simp [second]
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨second x (2 * (m : ℤ) + 2) - u, ?_⟩
    simp only [Nat.cast_succ]
    rw [show 2 * ((m : ℤ) + 1) + 1 = (2 * (m : ℤ) + 2) + 1 by ring, second_next,
      show (2 * (m : ℤ) + 2) - 1 = 2 * (m : ℤ) + 1 by ring, hu]
    ring

private theorem doubled_odd_square_trace (x b : ℤ) (hx : 3 ≤ x) (m : ℕ)
    (h : second x (2 * (2 * (m : ℤ) + 1)) + 1 = b ^ 2) :
    ∃ z : ℤ, first x (2 * (m : ℤ) + 1) = x * z ^ 2 := by
  let i := 2 * (m : ℤ) + 1
  have castIndex : ((2 * m + 1 : ℕ) : ℤ) = i := by simp [i]
  obtain ⟨u, hu⟩ := odd_second_dvd x m
  change second x i = x * u at hu
  let v := 2 * u - second x (i - 1)
  have hv : first x i = x * v := by
    rw [first_eq, hu]
    unfold v
    ring
  have doubleEq : second x (2 * i) + 1 = second x i * first x i := by
    rw [show 2 * i = i + i by ring]
    simpa only [castIndex] using second_double x (2 * m + 1)
  have square : b ^ 2 = x ^ 2 * (v * u) := by
    change second x (2 * i) + 1 = b ^ 2 at h
    rw [← h, doubleEq, hu, hv]
    ring
  obtain ⟨w, hw⟩ := cancel_square_factor (by omega : x ≠ 0) square
  have hc : IsCoprime v u := by
    obtain ⟨a, c, hac⟩ := second_coprime_consecutive x i
    rw [hu] at hac
    refine ⟨-c, a * x + 2 * c, ?_⟩
    unfold v
    linear_combination hac
  have huPos : 0 < u := by
    have positive := (second_positive x (by omega) (2 * m + 1)).1
    rw [castIndex, hu] at positive
    by_contra! huNonpos
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ x) huNonpos)) positive
  have hvNonneg : 0 ≤ v := by
    by_contra! hvNeg
    linarith [mul_neg_of_neg_of_pos hvNeg huPos, sq_nonneg w]
  obtain ⟨z, hz⟩ := square_of_nonneg_coprime hvNonneg hc hw
  exact ⟨z, hv.trans (congrArg (fun y : ℤ => x * y) hz)⟩

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_17434_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ a b i j ha hab hi hj heq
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
    have hn5 : i ≠ 5 := by
      intro h
      subst i
      exact no_five a b ha' hs
    have hn6 : i ≠ 6 := by
      intro h
      subst i
      exact no_six a b ha' hs
    have hm : i % 4 ≠ 0 := by
      intro h
      have hi' : i = 4 * (i / 4) := by omega
      have hz : (i : ℤ) = 4 * ((i / 4 : ℕ) : ℤ) := by exact_mod_cast hi'
      rw [hz] at hs
      exact no_multiple_of_four a b (by omega) (i / 4) hs
    by_cases even : a % 2 = 0
    · exact h₂ a b i ha hab even (by omega) hm heq
    · have odd : a % 2 = 1 := by omega
      by_cases indexEven : i % 2 = 0
      · have index : i = 2 * (2 * (i / 4) + 1) := by omega
        have castIndex : (i : ℤ) = 2 * (2 * ((i / 4 : ℕ) : ℤ) + 1) := by exact_mod_cast index
        rw [castIndex] at hs
        obtain ⟨z, hz⟩ := doubled_odd_square_trace a b ha' (i / 4) hs
        exact (h₁.2 a (i / 4) ha odd (by omega) z hz).elim
      · have index : i = 2 * (i / 2) + 1 := by omega
        have castIndex : (i : ℤ) = 2 * ((i / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast index
        rw [castIndex] at hs
        obtain ⟨z, hz⟩ := odd_index_square_difference a b ha' (i / 2) (by omega) hs
        exact (h₁.1 a (i / 2) ha odd (by omega) z hz).elim
  · exact h₃ a b i j ha hab hi (by omega) heq

end OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1
