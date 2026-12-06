import OMAStatements.S_mo_15671
open Finset
open Matrix OMA.S_mo_15671
open scoped Kronecker

private theorem kpow {R ι κ : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : Matrix ι ι R) (b : Matrix κ κ R) (n : ℕ) :
    (a ⊗ₖ b)^n = (a^n) ⊗ₖ (b^n) := by
  induction n with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, mul_kronecker_mul]

theorem OMA.solution : type_of% @OMA.S_mo_15671.main := by
  intro R ι κ _ _ _ _ _ u v s t a b n
  unfold coeff
  rw [kpow]
  simp only [Fintype.sum_prod_type, kronecker_apply, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring
