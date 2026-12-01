import OMAReductions.R_oeis_a096021_R1
import Mathlib

/-! The order class number and primitive counts give a finite bound in each residue.
The remaining computation only needs those bounded ranges. -/

namespace OMA.R_oeis_a096021_R1_H2_R1

open OMA.S_oeis_a096021

private def limitForResidue (m : ℕ) : ℕ :=
  match m % 8 with
  | 1 => 352753
  | 2 => 310018
  | 3 => 662803
  | 5 => 282613
  | 6 => 288502
  | _ => 0

/-- The class-number census bounds the search in each eligible residue. -/
def H1 : Prop := ∀ m : ℕ, ¬ 4 ∣ m → m % 8 ≠ 7 → 1 ≤ r m → r m ≤ 30 →
  m ≤ limitForResidue m

/-- The finite search supplies the extremal bound for each representation count. -/
def H2 : Prop := ∀ m : ℕ, m ≤ limitForResidue m → ¬ 4 ∣ m → 1 ≤ r m → r m ≤ 30 →
  m ≤ vals.getD (r m - 1) 0

section

private theorem square_residue (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [pow_two, Nat.mul_mod]
  have hx : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hx with h | h | h | h | h | h | h | h <;> norm_num [h]

private theorem no_seven {m : ℕ} (hpositive : 1 ≤ r m) : m % 8 ≠ 7 := by
  intro hseven
  unfold r at hpositive
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpositive
  obtain ⟨_, _, _, heq⟩ := Finset.mem_filter.mp ht
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  have h := congrArg (fun n : ℕ => n % 8) heq
  change (a ^ 2 + b ^ 2 + c ^ 2) % 8 = m % 8 at h
  rw [Nat.add_mod (a ^ 2 + b ^ 2) (c ^ 2) 8, Nat.add_mod (a ^ 2) (b ^ 2) 8, hseven] at h
  rcases square_residue a with ha | ha | ha <;> rcases square_residue b with hb | hb | hb <;>
    rcases square_residue c with hc | hc | hc <;> norm_num [ha, hb, hc] at h

end

theorem main : H1 → H2 → OMA.R_oeis_a096021_R1.H2 := by
  intro bound finite n hn hn30 m hm
  change ¬ 4 ∣ m ∧ r m = n at hm
  rcases hm with ⟨notFour, rfl⟩
  exact finite m (bound m notFour (no_seven hn) hn hn30) notFour hn hn30

end OMA.R_oeis_a096021_R1_H2_R1

namespace OMA.A096021Packed

open scoped BigOperators

private def moment (weight : ℕ → ℕ) (power n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (weight i) ^ power

private def pairs (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, weight j * moment weight 1 j

private def triples (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, weight k * pairs weight k

private theorem moment_succ (weight : ℕ → ℕ) (power n : ℕ) :
    moment weight power (n + 1) = moment weight power n + weight n ^ power := by
  simp only [moment, Finset.sum_range_succ]

private theorem pairs_succ (weight : ℕ → ℕ) (n : ℕ) :
    pairs weight (n + 1) = pairs weight n + weight n * moment weight 1 n := by
  simp only [pairs, Finset.sum_range_succ]

private theorem triples_succ (weight : ℕ → ℕ) (n : ℕ) :
    triples weight (n + 1) = triples weight n + weight n * pairs weight n := by
  simp only [triples, Finset.sum_range_succ]

private theorem square_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 2 = moment weight 2 n + 2 * pairs weight n := by
  induction n with
  | zero => simp [moment, pairs]
  | succ n ih =>
    rw [moment_succ weight 1, moment_succ weight 2, pairs_succ, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 2 =
          moment weight 1 n ^ 2 + 2 * (weight n * moment weight 1 n) +
            weight n ^ 2 := by ring
      _ = _ := by rw [ih]; ring

private theorem cube_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 3 + 2 * moment weight 3 n =
      3 * moment weight 1 n * moment weight 2 n + 6 * triples weight n := by
  induction n with
  | zero => simp [moment, triples]
  | succ n ih =>
    rw [moment_succ weight 1, moment_succ weight 2, moment_succ weight 3,
      triples_succ, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 3 + 2 * (moment weight 3 n + weight n ^ 3) =
          (moment weight 1 n ^ 3 + 2 * moment weight 3 n) +
            3 * weight n * moment weight 1 n ^ 2 +
            3 * weight n ^ 2 * moment weight 1 n + 3 * weight n ^ 3 := by ring
      _ = _ := by rw [ih, square_moment weight n]; ring

/-- Store a block of square monomials relative to its least exponent. -/
private def squareBlock (multiplier bound : ℕ) : ℕ → ℕ → ℕ
  | 0, first => if first < bound then 1 else 0
  | depth + 1, first =>
    let middle := first + 2 ^ depth
    let offset := 24 * multiplier * ((middle + 1) ^ 2 - (first + 1) ^ 2)
    squareBlock multiplier bound depth first +
      (squareBlock multiplier bound depth middle <<< offset)

private def squareSeries (multiplier : ℕ) : ℕ :=
  squareBlock multiplier 814 10 0 <<< (24 * multiplier)

private def consecutiveSlots (first step count : ℕ) : ℕ :=
  let stride := 24 * step
  ((((1 : ℕ) <<< (stride * count)) - 1) /
    (((1 : ℕ) <<< stride) - 1)) <<< (24 * first)

private def residueBounds : List (ℕ × ℕ) :=
  [(1, 352753), (2, 310018), (3, 662803), (5, 282613), (6, 288502)]

private def forbiddenSlots (maximum : ℕ) : ℕ :=
  residueBounds.foldl (fun mask (residue, limit) =>
    let lower := maximum + 1
    let first := lower + (residue + 8 - lower % 8) % 8
    if first ≤ limit then
      mask ||| (consecutiveSlots first 8 ((limit - first) / 8 + 1) <<< 23)
    else mask) 0

private def checkIndex (numerator repeated index : ℕ) : Bool :=
  let target := 6 * (index + 1)
  let guard := 2 ^ (23 : ℕ)
  let atLeast := numerator + (guard - target) * repeated
  let strictlyAbove := numerator + (guard - target - 1) * repeated
  ((atLeast ^^^ strictlyAbove) &&&
    forbiddenSlots (OMA.S_oeis_a096021.vals.getD index 0)) == 0

private def checkAll : Bool :=
  let s1 := squareSeries 1
  let s2 := squareSeries 2
  let s3 := squareSeries 3
  let numerator := s1 ^ 3 + 2 * s3 - 3 * s1 * s2
  let repeated := consecutiveSlots 0 1 662804
  (List.range 30).all (checkIndex numerator repeated)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked_masks : checkAll = true := by decide +kernel

end OMA.A096021Packed
