import OMAStatements.S_mo_444674
open Complex Set

/-!
`A = [[0,1],[2,1]]` has eigenvectors `(1,2)` (eigenvalue `2`) and `(1,-1)` (eigenvalue `-1`).
Writing `z = a (1,2) + b (1,-1)`, the flow is `(a e^{2t}, b e^{-t})` and
`cubic z = (3b)² (3a) = 27 a b²` is invariant. Conversely, for a target with the same nonzero
value of `a b²`, take `t = -log (b'/b)`.
-/

namespace OMA.P444674

open OMA.S_mo_444674 Matrix

def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 2, -1]
noncomputable def Q : Matrix (Fin 2) (Fin 2) ℂ := !![1/3, 1/3; 2/3, -1/3]

theorem PQ : P * Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem Q_eq : P⁻¹ = Q := Matrix.inv_eq_right_inv PQ

theorem P_unit : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [P, Matrix.det_fin_two]; norm_num

theorem decomp (t : ℂ) : t • systemMatrix = P * diagonal ![2 * t, -t] * P⁻¹ := by
  rw [Q_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [systemMatrix, P, Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> ring

theorem flow (t : ℂ) (z : Fin 2 → ℂ) :
    NormedSpace.exp (t • systemMatrix) *ᵥ z =
      ![(z 0 + z 1) / 3 * exp (2 * t) + (2 * z 0 - z 1) / 3 * exp (-t),
        2 * ((z 0 + z 1) / 3) * exp (2 * t) - (2 * z 0 - z 1) / 3 * exp (-t)] := by
  rw [decomp, Matrix.exp_conj _ _ P_unit, Matrix.exp_diagonal, Q_eq, Pi.exp_def]
  simp only [← exp_eq_exp_ℂ]
  funext i
  fin_cases i <;>
    simp [P, Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct] <;> ring

theorem cubic_eq (z : Fin 2 → ℂ) :
    cubic z = 27 * ((z 0 + z 1) / 3) * ((2 * z 0 - z 1) / 3) ^ 2 := by
  simp only [cubic]; ring

end OMA.P444674

open OMA.S_mo_444674 OMA.P444674 in
theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hz
  ext z
  simp only [mem_range, mem_setOf_eq]
  set a := (z₀ 0 + z₀ 1) / 3
  set b := (2 * z₀ 0 - z₀ 1) / 3
  have hc0 : cubic z₀ = 27 * a * b ^ 2 := cubic_eq z₀
  constructor
  · rintro ⟨t, rfl⟩
    rw [cubic_eq, cubic_eq, flow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e : exp (2 * t) * exp (-t) ^ 2 = 1 := by
      rw [← exp_nat_mul, ← exp_add]; ring_nf; simp
    linear_combination (27 * a * b ^ 2) * e
  · intro hzz
    set a' := (z 0 + z 1) / 3
    set b' := (2 * z 0 - z 1) / 3
    have hcz : cubic z = 27 * a' * b' ^ 2 := cubic_eq z
    have h1 : 27 * a' * b' ^ 2 = 27 * a * b ^ 2 := hcz.symm.trans (hzz.trans hc0)
    have hb : b ≠ 0 := by intro h; apply hz; rw [hc0, h]; ring
    have hb' : b' ≠ 0 := by intro h; apply hz; rw [hc0, ← h1, h]; ring
    refine ⟨-log (b' / b), ?_⟩
    have hexp1 : exp (-(-log (b' / b))) = b' / b := by
      rw [neg_neg, exp_log (div_ne_zero hb' hb)]
    have hexp2 : exp (2 * -log (b' / b)) = (b / b') ^ 2 := by
      rw [show 2 * -log (b' / b) = -(2 * log (b' / b)) by ring,
        exp_neg, show 2 * log (b' / b) = (2 : ℕ) * log (b' / b) by
          norm_num, exp_nat_mul, exp_log (div_ne_zero hb' hb)]
      field_simp
    rw [flow, hexp1, hexp2]
    have ha' : a' = a * b ^ 2 / b' ^ 2 := by
      field_simp; linear_combination h1 / 27
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have : z 0 = a' + b' := by simp only [a', b']; ring
      rw [this, ha']; field_simp; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have : z 1 = 2 * a' - b' := by simp only [a', b']; ring
      rw [this, ha']; field_simp; ring
