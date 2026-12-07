import OMAStatements.S_mo_154721
import Mathlib
open Finset ZMod

theorem OMA.solution : type_of% @OMA.S_mo_154721.main := by
  intro p hp r hr f hdeg hf
  by_contra hne
  have hlt : f.natDegree < p - 1 := by omega
  have hcard : Fintype.card (ZMod p) = p := card p
  have h0 : ∑ x : ZMod p, f.eval x = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← mul_sum]
    have hi' : i < Fintype.card (ZMod p) - 1 := by
      rw [hcard]; simp at hi; omega
    rw [FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) i hi', mul_zero]
  simp_rw [hf] at h0
  have himg : univ.image (fun x : ZMod p => x.val) = range p := by
    ext i
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact val_lt x
    · intro hi
      exact ⟨(i : ZMod p), val_cast_of_lt hi⟩
  have hs : ∑ x : ZMod p, r ^ x.val = ∑ i ∈ range p, r ^ i := by
    rw [← himg, sum_image]
    intro a _ b _ hab
    exact val_injective p hab
  rw [hs] at h0
  have hg := geom_sum_mul r p
  rw [h0, zero_mul, pow_card] at hg
  exact hr (sub_eq_zero.mp hg.symm)
