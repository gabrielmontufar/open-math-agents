import Mathlib

/-!
# Testing equivariance on finitely many matrices

The action on each representation is a matrix of multivariate polynomials.
Polynomial identities on one-parameter families let us test a whole elementary
subgroup at one suitable point. Rectangular matrices represent the candidate
linear maps between the two representations.
-/

noncomputable section

namespace MO232380

open Matrix

variable {K I V W : Type*} [Field K] [Fintype I] [DecidableEq I]
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The set of input matrices for which a fixed rectangular matrix intertwines the actions. -/
def intertwiningMonoid
    (ρV : Matrix I I K →* Matrix V V K)
    (ρW : Matrix I I K →* Matrix W W K)
    (T : Matrix W V K) : Submonoid (Matrix I I K) where
  carrier := {A | ρW A * T = T * ρV A}
  one_mem' := by
    change ρW 1 * T = T * ρV 1
    simp
  mul_mem' {A B} hA hB := by
    change ρW A * T = T * ρV A at hA
    change ρW B * T = T * ρV B at hB
    change ρW (A * B) * T = T * ρV (A * B)
    rw [map_mul, map_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

/-- A submonoid is closed along polynomial curves if infinitely many
parameters in it suffice to imply membership at every parameter. -/
def ClosedAlongCurves (H : Submonoid (Matrix I I K)) : Prop :=
  ∀ (curve : Matrix I I (Polynomial K)) (S : Set K), S.Infinite →
    (∀ x ∈ S, curve.map (Polynomial.eval x) ∈ H) →
    ∀ x, curve.map (Polynomial.eval x) ∈ H

def evaluatePolynomialMatrix {J : Type*}
    (p : Matrix J J (MvPolynomial (I × I) K)) (A : Matrix I I K) : Matrix J J K :=
  p.map (MvPolynomial.eval (fun ij => A ij.1 ij.2))

private def substituteCurve {J : Type*}
    (p : Matrix J J (MvPolynomial (I × I) K))
    (curve : Matrix I I (Polynomial K)) : Matrix J J (Polynomial K) :=
  p.map (MvPolynomial.eval₂ Polynomial.C (fun ij => curve ij.1 ij.2))

omit [Fintype I] [DecidableEq I] in
private theorem evaluate_substituteCurve {J : Type*}
    (p : Matrix J J (MvPolynomial (I × I) K))
    (curve : Matrix I I (Polynomial K)) (x : K) :
    (substituteCurve p curve).map (Polynomial.eval x) =
      evaluatePolynomialMatrix p (curve.map (Polynomial.eval x)) := by
  have hconst : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K := by
    ext a
    exact Polynomial.eval_C
  ext i j
  change (Polynomial.evalRingHom x)
      (MvPolynomial.eval₂ Polynomial.C (fun ij => curve ij.1 ij.2) (p i j)) = _
  rw [MvPolynomial.eval₂_comp_left, hconst]
  rfl

theorem intertwining_closed_along_curves
    (ρV : Matrix I I K →* Matrix V V K)
    (ρW : Matrix I I K →* Matrix W W K)
    (pV : Matrix V V (MvPolynomial (I × I) K))
    (pW : Matrix W W (MvPolynomial (I × I) K))
    (hV : ∀ A, ρV A = evaluatePolynomialMatrix pV A)
    (hW : ∀ A, ρW A = evaluatePolynomialMatrix pW A)
    (T : Matrix W V K) :
    ClosedAlongCurves (intertwiningMonoid ρV ρW T) := by
  intro curve S hS hmem
  let lhs := substituteCurve pW curve * T.map Polynomial.C
  let rhs := T.map Polynomial.C * substituteCurve pV curve
  have hT (x : K) : (T.map Polynomial.C).map (Polynomial.eval x) = T := by
    ext i j
    exact Polynomial.eval_C
  have hleft (x : K) : lhs.map (Polynomial.eval x) =
      ρW (curve.map (Polynomial.eval x)) * T := by
    change (substituteCurve pW curve * T.map Polynomial.C).map
      (Polynomial.evalRingHom x) = _
    rw [Matrix.map_mul]
    exact congrArg₂ (· * ·) ((evaluate_substituteCurve pW curve x).trans (hW _).symm)
      (hT x)
  have hright (x : K) : rhs.map (Polynomial.eval x) =
      T * ρV (curve.map (Polynomial.eval x)) := by
    change (T.map Polynomial.C * substituteCurve pV curve).map
      (Polynomial.evalRingHom x) = _
    rw [Matrix.map_mul]
    exact congrArg₂ (· * ·) (hT x)
      ((evaluate_substituteCurve pV curve x).trans (hV _).symm)
  have heq : lhs = rhs := by
    apply Matrix.ext
    intro i j
    apply Polynomial.eq_of_infinite_eval_eq
    apply hS.mono
    intro x hx
    have hg := hmem x hx
    change ρW (curve.map (Polynomial.eval x)) * T =
      T * ρV (curve.map (Polynomial.eval x)) at hg
    exact congrArg (fun A : Matrix W V K => A i j)
      ((hleft x).trans (hg.trans (hright x).symm))
  intro x
  change ρW (curve.map (Polynomial.eval x)) * T =
    T * ρV (curve.map (Polynomial.eval x))
  rw [← hleft, ← hright, heq]

theorem transvection_mem_of_one [CharZero K] (H : Submonoid (Matrix I I K))
    (hcurve : ClosedAlongCurves H) {i j : I} (hij : i ≠ j)
    (hone : transvection i j (1 : K) ∈ H) (a : K) : transvection i j a ∈ H := by
  have hnat (n : ℕ) : transvection i j (n : K) ∈ H := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← transvection_mul_transvection_same i j hij]
      exact H.mul_mem ih hone
  let curve : Matrix I I (Polynomial K) := transvection i j Polynomial.X
  have heval (x : K) : curve.map (Polynomial.eval x) = transvection i j x := by
    ext u v
    by_cases huv : u = v <;> by_cases hui : u = i <;> by_cases hvj : v = j <;>
      simp [curve, transvection, Matrix.one_apply, Matrix.single, huv, hui, hvj, eq_comm]
  rw [← heval]
  apply hcurve curve (Set.range fun n : ℕ => (n : K))
  · exact Set.infinite_range_of_injective Nat.cast_injective
  · rintro x ⟨n, rfl⟩
    rw [heval]
    exact hnat n

/-- Scale coordinate `i` by `a` and act as the identity on all others. -/
def coordinateDiagonal (i : I) (a : K) : Matrix I I K :=
  diagonal (fun j => if j = i then a else 1)

theorem diagonal_mem_of_coordinate (H : Submonoid (Matrix I I K))
    (hcoordinate : ∀ i a, coordinateDiagonal i a ∈ H) (d : I → K) :
    diagonal d ∈ H := by
  have hpartial (s : Finset I) : diagonal (fun i => if i ∈ s then d i else 1) ∈ H := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hp := H.mul_mem (hcoordinate i (d i)) ih
      unfold coordinateDiagonal at hp
      rw [diagonal_mul_diagonal] at hp
      convert hp using 2
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
  simpa using hpartial Finset.univ

theorem all_matrices_mem_of_elementary (H : Submonoid (Matrix I I K))
    (htrans : ∀ ⦃i j : I⦄, i ≠ j → ∀ a, transvection i j a ∈ H)
    (hdiag : ∀ d, diagonal d ∈ H) (A : Matrix I I K) : A ∈ H := by
  refine Matrix.diagonal_transvection_induction (· ∈ H) A (fun d _ => hdiag d) ?_ ?_
  · intro t
    exact htrans t.hij t.c
  · intro _ _ ha hb
    exact H.mul_mem ha hb

private theorem infinite_two_powers [CharZero K] (m : ℕ) (hm : 0 < m) :
    (Set.range (fun n : ℕ => (2 : K) ^ (m * n))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have hcast : (2 : ℕ) ^ (m * a) = (2 : ℕ) ^ (m * b) := by
    exact_mod_cast hab
  exact mul_left_cancel₀ (Nat.ne_of_gt hm) ((Nat.pow_right_inj (by decide)).mp hcast)

theorem coordinate_diagonal_mem_of_two [CharZero K] (H : Submonoid (Matrix I I K))
    (hcurve : ClosedAlongCurves H) (i : I)
    (htwo : coordinateDiagonal i (2 : K) ∈ H) (a : K) :
    coordinateDiagonal i a ∈ H := by
  have hn (n : ℕ) : coordinateDiagonal i ((2 : K) ^ n) ∈ H := by
    have heq : coordinateDiagonal i ((2 : K) ^ n) = coordinateDiagonal i (2 : K) ^ n := by
      induction n with
      | zero => simp [coordinateDiagonal]
      | succ n ih =>
        rw [pow_succ (coordinateDiagonal i (2 : K)), ← ih]
        simp only [coordinateDiagonal, diagonal_mul_diagonal]
        congr 1
        funext j
        by_cases hj : j = i <;> simp [hj, pow_succ]
    rw [heq]
    exact pow_mem htwo n
  let curve : Matrix I I (Polynomial K) := coordinateDiagonal i Polynomial.X
  have heval (x : K) : curve.map (Polynomial.eval x) = coordinateDiagonal i x := by
    ext u v
    by_cases huv : u = v <;> by_cases hui : u = i <;>
      simp [curve, coordinateDiagonal, diagonal_apply, huv, hui]
  rw [← heval]
  apply hcurve curve (Set.range (fun n : ℕ => (2 : K) ^ (1 * n))) (infinite_two_powers 1 (by decide))
  rintro x ⟨n, rfl⟩
  rw [heval, one_mul]
  exact hn n

/-- Testing the displayed elementary matrices suffices for any two polynomial
matrix actions. The off-diagonal evaluations all use parameter one, and the
coordinate scalings all use parameter two. -/
theorem equivariant_iff_elementary_tests [CharZero K]
    (ρV : Matrix I I K →* Matrix V V K)
    (ρW : Matrix I I K →* Matrix W W K)
    (pV : Matrix V V (MvPolynomial (I × I) K))
    (pW : Matrix W W (MvPolynomial (I × I) K))
    (hV : ∀ A, ρV A = evaluatePolynomialMatrix pV A)
    (hW : ∀ A, ρW A = evaluatePolynomialMatrix pW A)
    (T : Matrix W V K) :
    (∀ A, ρW A * T = T * ρV A) ↔
      (∀ ⦃i j : I⦄, i ≠ j →
        ρW (transvection i j (1 : K)) * T = T * ρV (transvection i j 1)) ∧
      (∀ i : I, ρW (coordinateDiagonal i (2 : K)) * T = T * ρV (coordinateDiagonal i 2)) := by
  constructor
  · exact fun h => ⟨fun _ => h _, fun _ => h _⟩
  · rintro ⟨htrans, hdiag⟩ A
    let H := intertwiningMonoid ρV ρW T
    have hcurve := intertwining_closed_along_curves ρV ρW pV pW hV hW T
    exact all_matrices_mem_of_elementary H
      (fun {_ _} hij a => transvection_mem_of_one H hcurve hij (htrans hij) a)
      (diagonal_mem_of_coordinate H
        (fun i a => coordinate_diagonal_mem_of_two H hcurve i (hdiag i) a)) A

#print axioms intertwining_closed_along_curves
#print axioms transvection_mem_of_one
#print axioms diagonal_mem_of_coordinate
#print axioms all_matrices_mem_of_elementary
#print axioms coordinate_diagonal_mem_of_two
#print axioms equivariant_iff_elementary_tests

end MO232380
