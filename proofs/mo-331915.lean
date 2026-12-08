import OMAStatements.S_mo_331915
import Mathlib
open intervalIntegral Finset Real Polynomial

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_331915.main := by
  intro n k _ _
  have hM (m : ℕ) : ∫ x in (0 : ℝ)..1, x ^ m * log x = -1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    let d : ℝ := ((m + 1 : ℕ) : ℝ)
    have hd : d ≠ 0 := by positivity
    rw [integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => x ^ (m + 1) * (log x / d - 1 / d ^ 2)) zero_le_one]
    · simp [d, neg_div]
    · have hEq : (fun x : ℝ => x ^ (m + 1) * (log x / d - 1 / d ^ 2)) =
          fun x => x ^ m * (x * log x) / d - x ^ (m + 1) / d ^ 2 := by
        ext x; rw [pow_succ]; ring
      rw [hEq]
      exact ((((continuous_pow m).mul continuous_mul_log).div_const d).sub
        ((continuous_pow (m + 1)).div_const _)).continuousOn
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      refine ((hasDerivAt_pow (m + 1) x).mul
        (((hasDerivAt_log hx0).div_const d).sub_const _)).congr_deriv ?_
      simp only [pow_succ, Nat.add_sub_cancel]; field_simp [hx0, hd]; dsimp [d]; ring
    · exact intervalIntegrable_log'.continuousOn_mul (continuous_pow m).continuousOn
  have hInt (m : ℕ) (c : ℝ) :
      IntervalIntegrable (fun x => c * (x ^ m * log x)) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_log'.continuousOn_mul (continuous_pow m).continuousOn).const_mul c
  have hE (x : ℝ) :
      aeval x (shiftedLegendre n) * x ^ n * (1 - x) ^ k * log x =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1),
          ((-1 : ℝ) ^ i * n.choose i * (n + i).choose n * ((-1 : ℝ) ^ j * k.choose j)) *
            (x ^ (n + i + j) * log x) := by
    rw [shiftedLegendre, ← neg_add_eq_sub, add_pow]
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      one_pow, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [neg_pow, pow_add, pow_add]; ring
  simp_rw [hE]
  rw [integral_finsetSum fun i _ => by
    rw [show (fun x => ∑ j ∈ range (k + 1),
        ((-1 : ℝ) ^ i * n.choose i * (n + i).choose n * ((-1 : ℝ) ^ j * k.choose j)) *
          (x ^ (n + i + j) * log x)) =
      ∑ j ∈ range (k + 1), fun x =>
        ((-1 : ℝ) ^ i * n.choose i * (n + i).choose n * ((-1 : ℝ) ^ j * k.choose j)) *
          (x ^ (n + i + j) * log x) by funext x; simp]
    exact IntervalIntegrable.sum _ fun j _ => hInt _ _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum fun j _ => hInt _ _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hM]
