import OMAStatements.S_mo_514052
import Mathlib

open Matrix OMA.S_mo_514052

namespace OMA.P_mo_514052

noncomputable def Q : Mat := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1/2; 0, 0, -1/2, 0]
noncomputable def e : Fin 4 → ℝ := ![0, 0, 0, -2]

private theorem part1 (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) (hW : (weight x y r).det ≠ 0) :
    dotProduct (curvature r) ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
  set V : Mat := Matrix.of fun i => ![x i / r i, y i / r i, 1 / r i, (x i ^ 2 + y i ^ 2 - r i ^ 2) / r i]
  have hWV : weight x y r = V * Q * Vᵀ := by
    ext i j
    have := (hr i).ne'; have := (hr j).ne'
    simp [V, Q, weight, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    field_simp; ring
  have hk : curvature r = V *ᵥ (Q *ᵥ e) := by
    ext i
    simp [V, Q, e, curvature, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hQ : Q.det ≠ 0 := by simp [Q, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hV : V.det ≠ 0 := by
    intro h; apply hW; rw [hWV, det_mul, det_mul, h]; simp
  set z := (weight x y r)⁻¹ *ᵥ curvature r
  have hz : weight x y r *ᵥ z = curvature r := by
    simp only [z, mulVec_mulVec]
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW), one_mulVec]
  rw [hWV, hk, ← mulVec_mulVec, ← mulVec_mulVec] at hz
  have h1 := mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det V).2 (isUnit_iff_ne_zero.2 hV)) hz
  have h2 := mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det Q).2 (isUnit_iff_ne_zero.2 hQ)) h1
  rw [hk, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h2]
  simp [Q, e, dotProduct, mulVec, Fin.sum_univ_four]
end OMA.P_mo_514052

open OMA.P_mo_514052 in
theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  dsimp only
  have hDL : ∀ W : Mat, degree W - laplacian W = W := fun W => by simp [laplacian]
  refine ⟨fun h => by rw [hDL]; exact part1 x y r hr h, fun ht => ?_⟩
  have hC : weight x y r = completeLaplacian - (2:ℝ) • (1:Mat) := by
    ext i j
    by_cases hij : i = j
    · subst hij; have := (hr i).ne'; simp [weight, completeLaplacian]; field_simp; ring
    · have := (hr i).ne'; have := (hr j).ne'
      simp [weight, completeLaplacian, hij, ht i j hij]; field_simp; ring
  have hsq : (completeLaplacian - (2:ℝ) • (1:Mat)) * (completeLaplacian - (2:ℝ) • (1:Mat)) =
      (4:ℝ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
  have hdet : (weight x y r).det ≠ 0 := by
    intro h0; have := congrArg Matrix.det hsq; rw [det_mul, ← hC, h0] at this; norm_num at this
  have hinv : (weight x y r)⁻¹ = (1/4:ℝ) • weight x y r := by
    rw [hC]; apply Matrix.inv_eq_right_inv; rw [Matrix.mul_smul, hsq, smul_smul]; norm_num
  have := part1 x y r hr hdet
  have h4 : ((1/4:ℝ) • weight x y r) *ᵥ curvature r = (1/4:ℝ) • (weight x y r *ᵥ curvature r) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hinv, h4, dotProduct_smul, smul_eq_mul] at this
  rw [← hC]; linarith
