import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1
import Mathlib

-- Reduction of OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H1
-- Credit: @vantawhiteout
-- Splits the bound on n into the small range n <= 1000 and the remaining range.

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, n ≤ 1000 →
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, 1000 < n →
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

theorem main : H1 → H2 →
    OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1.H1 := by
  intro h1 h2 p hp hmod n
  by_cases h : n ≤ 1000
  · exact h1 p hp hmod n h
  · exact h2 p hp hmod n (by omega)

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1

namespace OMA.A105751LargeCounterexample

private def gaussianProduct : Nat → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let z := gaussianProduct n
    let t : ℤ := (n : ℤ) + 1
    (z.1 - t * z.2, z.2 + t * z.1)

private def toComplex (z : ℤ × ℤ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

private theorem gaussianProduct_eq (n : Nat) :
    (Finset.range (n + 1)).prod (fun k => 1 + (k : ℂ) * Complex.I) =
      toComplex (gaussianProduct n) := by
  induction n with
  | zero => norm_num [gaussianProduct, toComplex]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    apply Complex.ext <;>
      simp [gaussianProduct, toComplex, Complex.mul_re, Complex.mul_im] <;>
      push_cast <;> ring

private def gaussianResidues (modulus : ℤ) : Nat → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let z := gaussianResidues modulus n
    let t : ℤ := (n : ℤ) + 1
    ((z.1 - t * z.2) % modulus, (z.2 + t * z.1) % modulus)

private theorem gaussianCongruence (modulus : ℤ) (n : Nat) :
    ((gaussianProduct n).1 ≡ (gaussianResidues modulus n).1 [ZMOD modulus]) ∧
    ((gaussianProduct n).2 ≡ (gaussianResidues modulus n).2 [ZMOD modulus]) := by
  induction n with
  | zero => exact ⟨Int.ModEq.rfl, Int.ModEq.rfl⟩
  | succ n ih =>
    let z := gaussianResidues modulus n
    let t : ℤ := (n : ℤ) + 1
    have re := ih.1.sub (ih.2.mul_left t)
    have im := ih.2.add (ih.1.mul_left t)
    exact ⟨re.trans (Int.mod_modEq (z.1 - t * z.2) modulus).symm,
      im.trans (Int.mod_modEq (z.2 + t * z.1) modulus).symm⟩

private theorem gaussianImaginary (n : Nat) : OeisA105751.a n = (gaussianProduct n).2 := by
  unfold OeisA105751.a
  rw [gaussianProduct_eq]
  simp [toComplex, Complex.mul_im]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem residueAt7376 :
    (gaussianResidues ((97 : ℤ) ^ 80) 7376).2 = 28 * (97 : ℤ) ^ 79 := by
  decide +kernel

private theorem counterexampleAt7376 :
    ¬ ((97 - 1) * padicValInt 97 (OeisA105751.a 7376) ≤
      7376 + (97 - 1) * (Nat.log 97 (7376 + 1) + 1)) := by
  have residue : OeisA105751.a 7376 ≡ 28 * (97 : ℤ) ^ 79 [ZMOD (97 : ℤ) ^ 80] := by
    rw [gaussianImaginary, ← residueAt7376]
    exact (gaussianCongruence _ _).2
  have notZero : OeisA105751.a 7376 ≠ 0 := by
    intro eqZero
    rw [eqZero] at residue
    have residueNonzero : ¬ (0 ≡ 28 * (97 : ℤ) ^ 79 [ZMOD (97 : ℤ) ^ 80]) := by
      decide +kernel
    exact residueNonzero residue
  have modulusDvd : (97 : ℤ) ^ 79 ∣ (97 : ℤ) ^ 80 := by decide +kernel
  have small : OeisA105751.a 7376 ≡ 28 * (97 : ℤ) ^ 79 [ZMOD (97 : ℤ) ^ 79] :=
    Int.ModEq.of_dvd modulusDvd residue
  have rhs : 28 * (97 : ℤ) ^ 79 ≡ 0 [ZMOD (97 : ℤ) ^ 79] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact dvd_mul_left _ _
  have dvd : (97 : ℤ) ^ 79 ∣ OeisA105751.a 7376 := Int.modEq_zero_iff_dvd.mp (small.trans rhs)
  letI : Fact (Nat.Prime 97) := ⟨by decide⟩
  have valuation : 79 ≤ padicValInt 97 (OeisA105751.a 7376) :=
    ((padicValInt_dvd_iff (p := 97) 79 (OeisA105751.a 7376)).mp dvd).resolve_left notZero
  have logOne : Nat.log 97 7377 = 1 := by decide +kernel
  intro proposed
  norm_num [logOne] at proposed
  omega

private theorem refutesLargeRange :
    ¬ OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1.H2 := by
  intro proposed
  exact counterexampleAt7376 (proposed 97 (by decide) (by decide) 7376 (by decide))

end OMA.A105751LargeCounterexample
