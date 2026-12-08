import Lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Erdos137PellFamily

def trace {R : Type} [Ring R] (a : R) : Nat → R
  | 0 => 1
  | 1 => a
  | n + 2 => 2 * a * trace a (n + 1) - trace a n

theorem map_trace {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a : R) :
    (n : Nat) → f (trace a n) = trace (f a) n
  | 0 => by simp [trace]
  | 1 => rfl
  | n + 2 => by
    change f (2 * a * trace a (n + 1) - trace a n) =
      2 * f a * trace (f a) (n + 1) - trace (f a) n
    have htwo : f (2 : R) = (2 : S) := by
      calc
        f (2 : R) = f (1 + 1 : R) := congrArg f (one_add_one_eq_two.symm)
        _ = f 1 + f 1 := map_add f 1 1
        _ = 2 := by rw [map_one, one_add_one_eq_two]
    simp [htwo, map_trace f a (n + 1), map_trace f a n]

theorem shift_period {R : Type} [Ring R] (a : R) (p : Nat)
    (h0 : trace a p = 1) (h1 : trace a (p + 1) = a) :
    (n : Nat) → trace a (n + p) = trace a n
  | 0 => by simpa [trace] using h0
  | 1 => by simpa only [Nat.add_comm 1 p, trace] using h1
  | n + 2 => by
    rw [show n + 2 + p = (n + p) + 2 by omega]
    change 2 * a * trace a (n + p + 1) - trace a (n + p) =
      2 * a * trace a (n + 1) - trace a n
    rw [show n + p + 1 = n + 1 + p by omega,
      shift_period a p h0 h1 (n + 1), shift_period a p h0 h1 n]

theorem reduce_index {R : Type} [Ring R] (a : R) (p : Nat)
    (h : ∀ n, trace a (n + p) = trace a n) (n : Nat) :
    trace a n = trace a (n % p) := by
  have repeatShift (q : Nat) : trace a (n % p + p * q) = trace a (n % p) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]
  calc
    trace a n = trace a (n % p + p * (n / p)) :=
      congrArg (trace a) (Nat.mod_add_div n p).symm
    _ = trace a (n % p) := repeatShift (n / p)

theorem zero_at_odd_index (n : Nat) (odd : n % 2 = 1) :
    trace (0 : ZMod 3) n = 0 := by
  rw [reduce_index (0 : ZMod 3) 4 (shift_period (0 : ZMod 3) 4 (by decide) (by decide)) n]
  have h : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h with h | h <;> rw [h] <;> decide

theorem zero_at_twice_odd_index (n : Nat) (twiceOdd : n % 4 = 2) :
    trace (2 : ZMod 7) n = 0 := by
  rw [reduce_index (2 : ZMod 7) 8 (shift_period (2 : ZMod 7) 8 (by decide) (by decide)) n]
  have h : n % 8 = 2 ∨ n % 8 = 6 := by omega
  rcases h with h | h <;> rw [h] <;> decide

theorem nonsquare_of_projection {R : Type} [Ring R] (f : ℤ →+* R)
    (noFive : ∀ x : R, x ^ 2 ≠ 5) (c y : ℤ) (vanishes : f c = 0) :
    4 * c + 5 ≠ y ^ 2 := by
  intro eq
  have projected : f 4 * f c + f 5 = f y ^ 2 := by
    simpa only [map_add, map_mul, map_pow] using congrArg f eq
  rw [vanishes, mul_zero, zero_add] at projected
  exact noFive (f y) (by simpa using projected.symm)

theorem exclude_index_residues (a y : ℤ) (n : Nat)
    (h3 : (a : ZMod 3) = 0) (h7 : (a : ZMod 7) = 2) (h4 : n % 4 ≠ 0) :
    4 * trace a n + 5 ≠ y ^ 2 := by
  by_cases odd : n % 2 = 1
  · let f : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
    apply nonsquare_of_projection f (by decide)
    rw [map_trace]
    change trace (a : ZMod 3) n = 0
    rw [h3]
    exact zero_at_odd_index n odd
  · have twiceOdd : n % 4 = 2 := by omega
    let f : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
    apply nonsquare_of_projection f (by decide)
    rw [map_trace]
    change trace (a : ZMod 7) n = 0
    rw [h7]
    exact zero_at_twice_odd_index n twiceOdd

theorem family_residues (t : Nat) :
    (3411 + 4200 * t) % 3 = 0 ∧ (3411 + 4200 * t) % 7 = 2 ∧
      (3411 + 4200 * t) % 5 = 1 := by
  omega

theorem transfer_quartic (s y : ℤ) (hy : y ^ 2 = 32 * s ^ 4 - 32 * s ^ 2 + 9) :
    (4 * s * y) ^ 2 =
      (8 * s ^ 2 - 3) ^ 3 + (8 * s ^ 2 - 3) ^ 2 - 3 * (8 * s ^ 2 - 3) + 9 := by
  calc
    (4 * s * y) ^ 2 = 16 * s ^ 2 * y ^ 2 := by ring
    _ = _ := by rw [hy]; ring

theorem avoid_integral_abscissae (s : ℤ) (hs : 2 ≤ s) :
    let x := 8 * s ^ 2 - 3
    x ≠ -3 ∧ x ≠ 0 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 72 := by
  have h4 : 4 ≤ s ^ 2 := by
    calc
      4 = (2 : ℤ) * 2 := by decide
      _ ≤ 2 * s := mul_le_mul_of_nonneg_left hs (by decide)
      _ ≤ s * s := mul_le_mul_of_nonneg_right hs (by omega)
      _ = s ^ 2 := (pow_two s).symm
  dsimp only
  omega

end Erdos137PellFamily

#print axioms Erdos137PellFamily.exclude_index_residues
#print axioms Erdos137PellFamily.family_residues
#print axioms Erdos137PellFamily.transfer_quartic
#print axioms Erdos137PellFamily.avoid_integral_abscissae
