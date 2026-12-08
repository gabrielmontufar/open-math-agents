import OMAStatements.S_mo_122587
import Mathlib
open Finset Real Nat
open OMA.S_mo_122587

theorem OMA.solution : type_of% @OMA.S_mo_122587.main := by
 constructor
 · intro f inv hom L hs
   induction hs with
   | nil => intro _ X hX hn; simp [mixed, profile, hom _ X hX, hn]
   | cons H hs ih =>
     intro hall X hX hn
     have hH := hall H (by simp)
     have hh : ∀ K ∈ hs, K.IsSymm := fun K hK => hall K (by simp [hK])
     let a := L X
     have ha : a ≠ 0 := hn
     let k : ℤ := 1-hs.length
     let q := fun t : ℝ => (1+t*L H)^k * profile L f hs ((1+t*L H)⁻¹ • (a⁻¹ • X + t • H))
     have eq : (fun t : ℝ => mixed f hs (X+t • H)) =ᶠ[nhds 0] (fun t => a^k * q (a⁻¹*t)) := by
       have hc : ContinuousAt (fun t : ℝ => a+t*L H) 0 := by fun_prop
       filter_upwards [hc.eventually_ne (by simpa using ha : (fun t : ℝ => a+t*L H) 0 ≠ 0)] with t ht
       have e : L (X+t • H) = a+t*L H := by simp [a]
       rw [ih hh _ (hX.add (hH.smul _)) (e ▸ ht), e]
       have fac : a+t*L H = a*(1+a⁻¹*t*L H) := by field_simp <;> ring
       have vec : (a+t*L H)⁻¹ • (X+t • H) = (1+a⁻¹*t*L H)⁻¹ • (a⁻¹ • X + (a⁻¹*t) • H) := by
         rw [fac, mul_inv_rev, ← smul_smul, smul_add, smul_smul]
       dsimp only [q]; rw [vec, fac, mul_zpow, mul_assoc]
     have ed := eq.deriv_eq
     change deriv _ 0 = _
     rw [ed, deriv_const_mul_field, deriv_comp_mul_left]
     simp only [profile, List.length_cons, cast_add, cast_one, mul_zero]
     change a^k * (a⁻¹ * deriv q 0) = a^((1:ℤ)-(hs.length+1))*deriv q 0
     have exp : (1:ℤ)-(hs.length+1) = k + (-1) := by dsimp [k] <;> ring
     rw [exp, zpow_add₀ ha] <;> simp [mul_assoc]
 · intro X hX
   let x := hX.isHermitian.eigenvalues
   have hx : ∀ i, 0 < x i := hX.eigenvalues_pos
   let s := ∑ i, √ (x i)
   have hs : 0 < s := sum_pos (fun i _ => sqrt_pos.2 (hx i)) univ_nonempty
   constructor
   · refine ⟨fun i => √ (x i) / s, fun i => div_pos (sqrt_pos.2 (hx i)) hs, ?_, ?_⟩
     · rw [← sum_div]; exact div_self hs.ne'
     · change s^2 = ∑ i, x i / (√ (x i) / s)
       have e (i) : x i / (√ (x i) / s) = √ (x i) * s := by
         field_simp [(sqrt_pos.2 (hx i)).ne', hs.ne'] <;> nlinarith [sq_sqrt (hx i).le]
       simp_rw [e]; rw [← sum_mul]; exact pow_two s
   · rintro v ⟨w,hw,hw1,rfl⟩
     have step (i) : 2*s*√ (x i) - s^2*w i ≤ x i / w i := by
       apply (le_div_iff₀ (hw i)).2
       nlinarith [sq_nonneg (√ (x i) - s*w i), sq_sqrt (hx i).le]
     have h := sum_le_sum (fun i (_ : i ∈ univ) => step i)
     rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hw1] at h
     change s^2 ≤ _
     change 2*s*s - s^2*1 ≤ _ at h
     linarith
