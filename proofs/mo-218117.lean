import OMAStatements.S_mo_218117
import Mathlib
open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_218117.main := by
  intro K _ g _ _ n a ha _
  classical
  have hd : (vandermonde a).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr ha
  refine ⟨hd, ?_⟩
  intro y
  let B := (vandermonde a)⁻¹
  have hB : vandermonde a * B = 1 :=
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  refine ⟨fun k => ∑ j : Fin n, B k j • y j, ?_⟩
  funext i
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  have hentry (j : Fin n) :
      (∑ k : Fin n, a i ^ (k : ℕ) * B k j) = if i = j then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hB
    simpa only [mul_apply, vandermonde_apply, one_apply] using h
  simp_rw [← sum_smul, hentry]
  simp
