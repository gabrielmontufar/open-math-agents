import OMAStatements.S_mo_498613
import Mathlib
open Real

open OMA.S_mo_498613

private lemma root_add {K : Type*} [RCLike K] (a b : K) :
    √ ‖a + b‖ ≤ √ ‖a‖ + √ ‖b‖ := by
  apply sqrt_le_iff.mpr
  constructor
  · positivity
  · have h := norm_add_le a b
    nlinarith [sq_sqrt (norm_nonneg a), sq_sqrt (norm_nonneg b),
      mul_nonneg (sqrt_nonneg ‖a‖) (sqrt_nonneg ‖b‖)]

private lemma root_sum {K ι : Type*} [RCLike K] (s : Finset ι) (f : ι → K) :
    √ ‖∑ k ∈ s, f k‖ ≤ ∑ k ∈ s, √ ‖f k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (root_add _ _).trans (add_le_add le_rfl ih)

private lemma prod_bound {K : Type*} [RCLike K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : Z (A * B) ≤ Z A * Z B := by
  unfold Z
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j, ∑ k, √ ‖A i k‖ * √ ‖B k j‖ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, norm_mul, sqrt_mul (norm_nonneg _)] using
        (root_sum Finset.univ (fun k => A i k * B k j))
    _ = ∑ k, √ ‖A i k‖ * (∑ j, √ ‖B k j‖) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      exact Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun j _ => sqrt_nonneg ‖B l j‖)) (Finset.mem_univ k)

theorem OMA.solution : type_of% @OMA.S_mo_498613.main := by
  intro K _ n _ A B c
  refine ⟨?_, ?_, ?_, prod_bound A B, ?_⟩
  · unfold entryLp Z
    norm_num only [one_div_div, div_one, rpow_two]
    simp only [sqrt_eq_rpow] at *
    rw [← sqrt_eq_rpow, sqrt_sq]
    positivity
  · unfold Z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => root_add (A i j) (B i j))
  · simp only [Z, Matrix.smul_apply, smul_eq_mul, norm_mul, sqrt_mul (norm_nonneg _), Finset.mul_sum]
  · intro h
    have hb := prod_bound A A⁻¹
    rw [Matrix.mul_nonsing_inv A h] at hb
    simpa [Z, Matrix.one_apply, apply_ite] using hb
