import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H2_R1
import Mathlib
open Finset

/-!
# Moving a constant out of an average

Step H1 of reduction R2.H1.R1.H2.R1.H1.R4.H1.R1.H2.R1 of Erdős 142 (reduction by @LordMike):
t ≤ 𝔼 (F - b) G if and only if t + b 𝔼 G ≤ 𝔼 F G. Linearity of the average.

Proof. 𝔼 (F - b) G = 𝔼 F G - b 𝔼 G.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H2_R1.H1 := by
  intro M F G b t
  have h : (univ.expect fun i : Fin M => (F i - b) * G i)
      = (univ.expect fun i : Fin M => F i * G i)
        - b * (univ.expect fun i : Fin M => G i) := by
    rw [mul_expect, ← expect_sub_distrib]
    refine expect_congr rfl (fun i _ => ?_)
    ring
  rw [h]
  constructor <;> intro h1 <;> linarith
