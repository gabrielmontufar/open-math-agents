import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2
open Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H3 := by
  intro k D M B T hD hB hM hT
  set K := k + 1 with hK
  have hx : B * (T / B) ≤ T := mul_div_le T B
  have hx2 : 8 * D * K * (T / B) ≤ T :=
    le_trans (mul_le_mul_right _ hB) hx
  have hs : sqrt (M * T) * sqrt (M * T) ≤ M * T := sqrt_le (M * T)
  have hs2 : (8 * D * K * sqrt (M * T)) * (8 * D * K * sqrt (M * T)) ≤ T * T := by
    calc (8 * D * K * sqrt (M * T)) * (8 * D * K * sqrt (M * T))
        = (64 * D ^ 2 * K ^ 2) * (sqrt (M * T) * sqrt (M * T)) := by ring
      _ ≤ (64 * D ^ 2 * K ^ 2) * (M * T) := mul_le_mul_left _ hs
      _ = (64 * D ^ 2 * K ^ 2 * M) * T := by ring
      _ ≤ T * T := mul_le_mul_right _ hM
  have hs3 : 8 * D * K * sqrt (M * T) ≤ T := mul_self_le_mul_self_iff.mp hs2
  have : 4 * (D * (2 * K * (T / B + sqrt (M * T) + 1))) < 4 * T := by
    have e : 4 * (D * (2 * K * (T / B + sqrt (M * T) + 1)))
        = 8 * D * K * (T / B) + 8 * D * K * sqrt (M * T) + 8 * D * K := by ring
    rw [e]
    omega
  omega
