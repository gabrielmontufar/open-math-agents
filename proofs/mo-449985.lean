import OMAStatements.S_mo_449985
import Mathlib
open Real

open OMA.S_mo_449985

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  have hp (x : ℝ) : 0 < 1 + exp (-x) := by
    positivity
  have he (x : ℝ) :
      HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x := by
    convert (hasDerivAt_id x).neg.exp using 1 <;> simp
  have hd (x : ℝ) :
      HasDerivAt f (exp (-x) / (1 + exp (-x)) ^ 2) x := by
    have hg := (hasDerivAt_const x (1 : ℝ)).add (he x)
    change HasDerivAt (fun y : ℝ => 1 / (1 + exp (-y))) _ x
    convert (hasDerivAt_const x (1 : ℝ)).div hg (ne_of_gt (hp x)) using 1 <;>
      first | rfl | simp
  have hs : ContDiff ℝ ⊤ (fun x : ℝ => exp (-x)) := by
    fun_prop
  have ht : ContDiff ℝ ⊤ (fun x : ℝ => 1 + exp (-x)) :=
    contDiff_const.add hs
  refine ⟨?_, ?_, ?_, ?_, hd, ?_⟩
  · intro x
    exact div_pos (exp_pos _) (pow_pos (hp x) _)
  · exact hs.div (ht.pow 4) (fun x => pow_ne_zero 4 (ne_of_gt (hp x)))
  · exact contDiff_const.div ht (fun x => ne_of_gt (hp x))
  · refine ⟨0, 1, ne_of_lt ?_⟩
    unfold f
    apply (div_lt_div_iff₀ (hp 0) (hp 1)).2
    have hlt : exp (-(1 : ℝ)) < exp (-(0 : ℝ)) :=
      exp_lt_exp.mpr (by norm_num)
    linarith
  · intro x
    rw [(hd x).deriv]
    unfold f h
    field_simp [ne_of_gt (hp x), ne_of_gt (exp_pos (-x))] <;> ring
