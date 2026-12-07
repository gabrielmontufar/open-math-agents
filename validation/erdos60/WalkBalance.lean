import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Erdos60WalkBalance

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def compose (A B : V → V → ℤ) (x z : V) : ℤ := ∑ y, A x y * B y z

def degree (A : V → V → ℤ) (x : V) : ℤ := ∑ y, A x y

def diagonal (f : V → ℤ) (x y : V) : ℤ := if x = y then f x else 0

omit [DecidableEq V] in
private theorem compose_assoc (A B C : V → V → ℤ) (x z : V) :
    compose (compose A B) C x z = compose A (compose B C) x z := by
  simp only [compose, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem compose_diagonal_right (A : V → V → ℤ) (f : V → ℤ) (x z : V) :
    compose A (diagonal f) x z = A x z * f z := by
  simp [compose, diagonal, mul_ite]

private theorem compose_diagonal_left (A : V → V → ℤ) (f : V → ℤ) (x z : V) :
    compose (diagonal f) A x z = f x * A x z := by
  simp [compose, diagonal, ite_mul]

theorem balance (A Z S : V → V → ℤ) (hsymm : ∀ x y, A x y = A y x)
    (hcommon : ∀ x y, compose A A x y =
      diagonal (degree A) x y + 1 - diagonal (fun _ => 1) x y - Z x y + S x y)
    (x z : V) :
    compose A Z x z - compose Z A x z =
      compose A S x z - compose S A x z + (degree A x - degree A z) * (1 - A x z) := by
  have hc : compose A A = fun x y =>
      diagonal (degree A) x y + 1 - diagonal (fun _ => 1) x y - Z x y + S x y := by
    funext x y
    exact hcommon x y
  have column : (∑ y, A y z) = degree A z := by
    unfold degree
    apply Finset.sum_congr rfl
    intro y _
    exact hsymm y z
  have right : compose A (compose A A) x z =
      A x z * degree A z + degree A x - A x z - compose A Z x z + compose A S x z := by
    rw [hc]
    simp only [compose, mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    change compose A (diagonal (degree A)) x z + degree A x -
      compose A (diagonal (fun _ => 1)) x z - compose A Z x z + compose A S x z = _
    simp only [compose_diagonal_right, mul_one] <;> rfl
  have left : compose (compose A A) A x z =
      degree A x * A x z + degree A z - A x z - compose Z A x z + compose S A x z := by
    rw [hc]
    simp only [compose, add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    change compose (diagonal (degree A)) A x z + (∑ y, A y z) -
      compose (diagonal (fun _ => 1)) A x z - compose Z A x z + compose S A x z = _
    simp only [compose_diagonal_left, one_mul, column] <;> rfl
  have h := right.symm.trans ((compose_assoc A A A x z).symm.trans left)
  linear_combination -h

/-- The capacity bound applies to neighbors outside the unique square. -/
theorem weighted_bound (A Z S : V → V → ℤ) (P : Finset V) (i : V)
    (hA : ∀ x y, 0 ≤ A x y) (hZ : ∀ x y, 0 ≤ Z x y)
    (hsymm : ∀ x y, A x y = A y x)
    (hcommon : ∀ x y, compose A A x y =
      diagonal (degree A) x y + 1 - diagonal (fun _ => 1) x y - Z x y + S x y)
    (hcorner : ∀ x ∈ P, A x i = 0 ∧ compose A S x i = 1 ∧ compose S A x i = 0)
    (hcap : ∀ z, 0 < Z z i → (∑ x ∈ P, A x z) ≤ 1) :
    (∑ x ∈ P, max 0 (1 + degree A x - degree A i)) ≤ ∑ z, Z z i := by
  have hb (x : V) (hx : x ∈ P) : max 0 (1 + degree A x - degree A i) ≤ compose A Z x i := by
    obtain ⟨hxi, has, hsa⟩ := hcorner x hx
    have h := balance A Z S hsymm hcommon x i
    simp only [hxi, has, hsa, sub_zero, mul_one] at h
    have hp : 0 ≤ compose A Z x i := Finset.sum_nonneg fun j _ => mul_nonneg (hA x j) (hZ j i)
    have hq : 0 ≤ compose Z A x i := Finset.sum_nonneg fun j _ => mul_nonneg (hZ x j) (hA j i)
    exact max_le hp (by linarith only [h, hq])
  calc
    (∑ x ∈ P, max 0 (1 + degree A x - degree A i)) ≤ ∑ x ∈ P, compose A Z x i :=
      Finset.sum_le_sum hb
    _ = ∑ z, (∑ x ∈ P, A x z) * Z z i := by
      simp only [compose, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ z, Z z i := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : 0 < Z z i
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcap z hz) (hZ z i)
      · have q : Z z i = 0 := le_antisymm (le_of_not_gt hz) (hZ z i)
        simp [q]

/-- The numerical step from the row count and the weighted bound. -/
theorem minimum_degree_bound (n δ d z : ℤ) (hδ : 1 ≤ δ) (hd : δ ≤ d) (hz : 0 ≤ z)
    (hcount : d * (δ - 1) + z ≤ n) (hcorner : d = δ → δ - 2 ≤ z) : δ^2 ≤ n + 2 := by
  by_cases heq : d = δ
  · have h := hcorner heq
    subst d
    nlinarith only [hcount, h]
  · have h : δ + 1 ≤ d := by omega
    have hp := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hδ)
    nlinarith only [hp, hcount, hz]

end Erdos60WalkBalance

#print axioms Erdos60WalkBalance.balance
#print axioms Erdos60WalkBalance.weighted_bound
#print axioms Erdos60WalkBalance.minimum_degree_bound
