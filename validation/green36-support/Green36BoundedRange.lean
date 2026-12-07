import Green36TensorRange
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace Green36MixedSupports

open scoped Classical Pointwise

private theorem real_bounds_of_power_bounds {k n m : ℕ} (hk : k ^ 5 ≤ n ^ 11)
    (hm : n ^ 9 ≤ m ^ 5) :
    (k : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) + 1 / 5) ∧
      (n : ℝ) ^ ((2 : ℝ) - 1 / 5) ≤ (m : ℝ) := by
  have hk' : (k : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (11 : ℕ) := by exact_mod_cast hk
  have hm' : (n : ℝ) ^ (9 : ℕ) ≤ (m : ℝ) ^ (5 : ℕ) := by exact_mod_cast hm
  have hfifth (x : ℕ) (p : ℕ) :
      ((x : ℝ) ^ p) ^ ((1 : ℝ) / 5) = (x : ℝ) ^ ((p : ℝ) * (1 / 5)) :=
    (Real.rpow_natCast_mul (Nat.cast_nonneg x) p ((1 : ℝ) / 5)).symm
  have ha : ∀ x : ℕ, ((x : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = (x : ℝ) := by
    intro x
    rw [hfifth, show (↑(5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one]
  have hb : ((n : ℝ) ^ (11 : ℕ)) ^ ((1 : ℝ) / 5) = (n : ℝ) ^ ((2 : ℝ) + 1 / 5) := by
    rw [hfifth]
    congr 1 <;> norm_num
  have hc : ((n : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 5) = (n : ℝ) ^ ((2 : ℝ) - 1 / 5) := by
    rw [hfifth]
    congr 1 <;> norm_num
  constructor
  · rw [← ha k, ← hb]
    exact Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k) _) hk' (by norm_num)
  · rw [← hc, ← ha m]
    exact Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) _) hm' (by norm_num)

/-- The Green 36 bounds for every integer precision parameter from one to five. -/
theorem bounded_range_witness (d N : ℕ) (hd : 1 ≤ d) (hd5 : d ≤ 5) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧
        (∀ i : Fin n,
          (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
        (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
        (∀ i j k, j ≠ k → Disjoint (A i + B i) (A j + B k)) := by
  obtain ⟨n, hN, hn, H, hGroup, hFintype, A, B, hsize, hproduct, hdiag, hoff⟩ :=
    unbounded_integer_power_witness N
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  have hd5' : (d : ℝ) ≤ 5 := by exact_mod_cast hd5
  have hdiv : (1 : ℝ) / 5 ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd' hd5'
  have hbound (i : Fin n) := real_bounds_of_power_bounds hsize (hproduct i)
  refine ⟨n, hN, hn, H, hGroup, inferInstance, A, B, ?_, ?_, hdiag, hoff⟩
  · rw [Nat.card_eq_fintype_card]
    let i : Fin n := ⟨0, hn⟩
    exact (hbound i).1.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))
  · intro i
    rw [← Nat.cast_mul]
    exact (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)).trans (hbound i).2

end Green36MixedSupports

#print axioms Green36MixedSupports.bounded_range_witness
