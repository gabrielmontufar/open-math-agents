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
    apply Matrix.ext
    intro u v
    change Polynomial.eval x ((transvection i j Polynomial.X) u v) = _
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      Polynomial.eval_add]
    split_ifs <;> simp
  rw [← heval]
  apply hcurve curve (Set.range fun n : ℕ => (n : K))
  · exact Set.infinite_range_of_injective Nat.cast_injective
  · rintro x ⟨n, rfl⟩
    rw [heval]
    exact hnat n

/-- Scale coordinate `i` by `a` and act as the identity on all others. -/
def coordinateDiagonal {R : Type*} [Zero R] [One R] (i : I) (a : R) : Matrix I I R :=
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
  change (2 : K) ^ (m * a) = (2 : K) ^ (m * b) at hab
  have hcast : (2 : ℕ) ^ (m * a) = (2 : ℕ) ^ (m * b) := by
    exact_mod_cast hab
  exact mul_left_cancel₀ (Nat.ne_of_gt hm) ((Nat.pow_right_inj (by decide)).mp hcast)

private theorem coordinate_diagonal_mem_of_powers [CharZero K] (H : Submonoid (Matrix I I K))
    (hcurve : ClosedAlongCurves H) (i : I) (m : ℕ) (hm : 0 < m)
    (hn : ∀ n : ℕ, coordinateDiagonal i ((2 : K) ^ (m * n)) ∈ H) (a : K) :
    coordinateDiagonal i a ∈ H := by
  let curve : Matrix I I (Polynomial K) := coordinateDiagonal i Polynomial.X
  have heval (x : K) : curve.map (Polynomial.eval x) = coordinateDiagonal i x := by
    apply Matrix.ext
    intro u v
    change Polynomial.eval x ((coordinateDiagonal i Polynomial.X) u v) = _
    simp only [coordinateDiagonal, diagonal_apply]
    split_ifs <;> simp
  rw [← heval]
  apply hcurve curve (Set.range (fun n : ℕ => (2 : K) ^ (m * n))) (infinite_two_powers m hm)
  rintro x ⟨n, rfl⟩
  rw [heval]
  exact hn n

theorem coordinate_diagonal_mem_of_two [CharZero K] (H : Submonoid (Matrix I I K))
    (hcurve : ClosedAlongCurves H) (i : I)
    (htwo : coordinateDiagonal i (2 : K) ∈ H) (a : K) :
    coordinateDiagonal i a ∈ H := by
  refine coordinate_diagonal_mem_of_powers H hcurve i 1 (by decide) ?_ a
  intro n
  have heq : coordinateDiagonal i ((2 : K) ^ n) = coordinateDiagonal i (2 : K) ^ n := by
    induction n with
    | zero => simp [coordinateDiagonal]
    | succ n ih =>
      rw [pow_succ (coordinateDiagonal i (2 : K)), ← ih]
      simp only [coordinateDiagonal, diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj, pow_succ]
  rw [one_mul, heq]
  exact pow_mem htwo n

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
  · intro h
    refine ⟨?_, fun _ => h _⟩
    intro i j _
    exact h _
  · rintro ⟨htrans, hdiag⟩ A
    let H := intertwiningMonoid ρV ρW T
    have hcurve := intertwining_closed_along_curves ρV ρW pV pW hV hW T
    exact all_matrices_mem_of_elementary H
      (fun {_ _} hij a => transvection_mem_of_one H hcurve hij (htrans hij) a)
      (diagonal_mem_of_coordinate H
        (fun i a => coordinate_diagonal_mem_of_two H hcurve i (hdiag i) a)) A

/-- A cycle moving every basis vector to the next, with a uniform factor of two. -/
def scaledPermutation (p : Equiv.Perm I) : Matrix I I K :=
  Matrix.scalar I (2 : K) * Matrix.permMatrixHom p

private theorem scaledPermutation_pow (p : Equiv.Perm I) (k : ℕ) :
    (scaledPermutation p : Matrix I I K) ^ k =
      Matrix.scalar I ((2 : K) ^ k) * Matrix.permMatrixHom (p ^ k) := by
  unfold scaledPermutation
  rw [(Matrix.scalar_commute (2 : K) (fun a => mul_comm 2 a) _).mul_pow,
    map_pow, map_pow]

theorem scalar_mem_of_scaledPermutation [CharZero K] (H : Submonoid (Matrix I I K))
    (hcurve : ClosedAlongCurves H) (p : Equiv.Perm I)
    (hscaled : scaledPermutation p ∈ H) (a : K) : Matrix.scalar I a ∈ H := by
  have hbase : Matrix.scalar I ((2 : K) ^ orderOf p) ∈ H := by
    have hp := pow_mem hscaled (orderOf p)
    simpa only [scaledPermutation_pow, pow_orderOf_eq_one, map_one, Matrix.mul_one] using hp
  let curve : Matrix I I (Polynomial K) := Matrix.scalar I Polynomial.X
  have heval (x : K) : curve.map (Polynomial.eval x) = Matrix.scalar I x := by
    apply Matrix.ext
    intro u v
    by_cases huv : u = v <;> simp [curve, Matrix.scalar_apply, Matrix.diagonal_apply, huv]
  rw [← heval]
  apply hcurve curve (Set.range fun k : ℕ => (2 : K) ^ (orderOf p * k))
    (infinite_two_powers (orderOf p) (orderOf_pos p))
  rintro x ⟨k, rfl⟩
  rw [heval]
  change Matrix.scalar I ((2 : K) ^ (orderOf p * k)) ∈ H
  rw [pow_mul, map_pow]
  exact pow_mem hbase k

private theorem conjugate_transvection (p : Equiv.Perm I) (i j : I) (a : K) :
    (Matrix.permMatrixHom (R := K) p * transvection i j a) * Matrix.permMatrixHom p⁻¹ =
      transvection (p i) (p j) a := by
  change ((p⁻¹).toPEquiv.toMatrix * transvection i j a) * ((p⁻¹)⁻¹).toPEquiv.toMatrix = _
  rw [inv_inv, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext u v
  change (transvection i j a) (p⁻¹ u) (p⁻¹ v) = (transvection (p i) (p j) a) u v
  change (transvection i j a) (p.symm u) (p.symm v) = _
  simp [transvection, Matrix.one_apply, Matrix.single_apply, Equiv.eq_symm_apply]

private theorem transvection_step {i j k : I} (hjk : j ≠ k)
    (hik : i ≠ k) (s t : K) :
    transvection i j s * transvection j k t =
      (transvection i k (s * t) * transvection j k t) * transvection i j s := by
  have hki := Ne.symm hik
  have hkj := Ne.symm hjk
  simp (disch := assumption) only [transvection, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, add_zero, zero_add]
  abel

private theorem transvection_mem_of_path_step (H : Submonoid (Matrix I I K))
    {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s : K)
    (h₁ : ∀ a, transvection i j a ∈ H) (h₂ : ∀ a, transvection j k a ∈ H) :
    transvection i k s ∈ H := by
  have h := H.mul_mem (H.mul_mem (H.mul_mem (h₁ s) (h₂ 1)) (h₁ (-s))) (h₂ (-1))
  rw [transvection_step hjk hik, mul_one] at h
  rw [mul_assoc (transvection i k s * transvection j k 1),
    transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero, mul_one,
    mul_assoc, transvection_mul_transvection_same j k hjk, add_neg_cancel, transvection_zero,
    mul_one] at h
  exact h

theorem transvections_mem_of_cyclic_pair [CharZero K] (H : Submonoid (Matrix I I K))
    (hcurve : ClosedAlongCurves H) (p : Equiv.Perm I) (start : I)
    (hfixed : ∀ i, i ≠ p i) (hcycle : ∀ i j, ∃ k : ℕ, (p ^ k) i = j)
    (hscaled : scaledPermutation p ∈ H)
    (htrans : transvection start (p start) (1 : K) ∈ H) :
    ∀ ⦃i j : I⦄, i ≠ j → ∀ a, transvection i j a ∈ H := by
  have hscalar := scalar_mem_of_scaledPermutation H hcurve p hscaled
  have hP : Matrix.permMatrixHom (R := K) p ∈ H := by
    have hm := H.mul_mem (hscalar (2 : K)⁻¹) hscaled
    rwa [scaledPermutation, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0),
      map_one, one_mul] at hm
  have hQ : Matrix.permMatrixHom (R := K) p⁻¹ ∈ H := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (orderOf_pos p))
    have hpow : p ^ k * p = 1 := (pow_succ p k).symm.trans
      ((congrArg (fun m : ℕ => p ^ m) hk.symm).trans (pow_orderOf_eq_one p))
    have hp : p ^ k = p⁻¹ := by
      calc
        p ^ k = (p ^ k * p) * p⁻¹ := by simp [mul_assoc]
        _ = p⁻¹ := by simp [hpow]
    rw [← hp, map_pow]
    exact pow_mem hP k
  have hshift (i j : I) (a : K) (hi : transvection i j a ∈ H) :
      transvection (p i) (p j) a ∈ H := by
    rw [← conjugate_transvection]
    exact H.mul_mem (H.mul_mem hP hi) hQ
  have hstep (k : ℕ) (i : I) : (p ^ (k + 1)) i = p ((p ^ k) i) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have heach (k : ℕ) (a : K) :
      transvection ((p ^ k) start) (p ((p ^ k) start)) a ∈ H := by
    induction k with
    | zero => simpa using transvection_mem_of_one H hcurve (hfixed start) htrans a
    | succ k ih => rw [hstep]; exact hshift _ _ a ih
  have hedge (i : I) (a : K) : transvection i (p i) a ∈ H := by
    obtain ⟨k, hk⟩ := hcycle start i
    simpa only [hk] using heach k a
  have hpath (i : I) (k : ℕ) : i ≠ (p ^ k) i → ∀ a, transvection i ((p ^ k) i) a ∈ H := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep]
      intro hnext a
      by_cases hmid : i = (p ^ k) i
      · simpa only [← hmid] using hedge i a
      · exact transvection_mem_of_path_step H hmid (hfixed _) hnext a (ih hmid) (hedge _)
  intro i j hij a
  obtain ⟨k, hk⟩ := hcycle i j
  subst j
  exact hpath i k hij a

private theorem two_coordinate_diagonal_factor {i j : I} (hij : i ≠ j)
    (a : K) (ha : a ≠ 0) :
    diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
      transvection i j a * (transvection j i (-a⁻¹) * (transvection i j a *
        (transvection i j (-1) * (transvection j i 1 * transvection i j (-1))))) := by
  have hji := Ne.symm hij
  ext u v
  by_cases hui : u = i
  · subst u
    simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne i j j v hji,
      transvection_mul_apply_of_ne j i i v hij]
    by_cases hvi : i = v <;> by_cases hvj : j = v <;>
      simp_all [Matrix.diagonal_apply, transvection, Matrix.one_apply, Matrix.single_apply] <;>
        field_simp <;> ring
  · by_cases huj : u = j
    · subst u
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne i j j v hji,
        transvection_mul_apply_of_ne j i i v hij]
      by_cases hvi : i = v <;> by_cases hvj : j = v <;>
        simp_all [Matrix.diagonal_apply, transvection, Matrix.one_apply, Matrix.single_apply] <;>
          field_simp <;> ring
    · simp only [transvection_mul_apply_of_ne i j u v hui,
        transvection_mul_apply_of_ne j i u v huj]
      by_cases huv : u = v
      · subst v
        simp [Matrix.diagonal_apply, transvection, Matrix.one_apply, Matrix.single_apply,
          hui, huj, Ne.symm hui, Ne.symm huj]
      · simp [Matrix.diagonal_apply, transvection, Matrix.one_apply, Matrix.single_apply,
          huv, hui, huj, Ne.symm hui, Ne.symm huj]

private theorem determinant_one_mem [Nontrivial I] (H : Submonoid (Matrix I I K))
    (htrans : ∀ ⦃i j : I⦄, i ≠ j → ∀ a, transvection i j a ∈ H)
    (A : Matrix I I K) (hdet : det A = 1) : A ∈ H := by
  let M : Matrix.SpecialLinearGroup I K := ⟨A, hdet⟩
  change (M : Matrix I I K) ∈ H
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
    (fun B => (B : Matrix I I K) ∈ H) M ?_ ?_ ?_
  · intro i j hij a ha
    change diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) ∈ H
    rw [two_coordinate_diagonal_factor hij a ha]
    have hji := Ne.symm hij
    exact H.mul_mem (htrans hij a) (H.mul_mem (htrans hji (-a⁻¹)) (H.mul_mem (htrans hij a)
      (H.mul_mem (htrans hij (-1)) (H.mul_mem (htrans hji 1) (htrans hij (-1))))))
  · intro i j hij a
    exact htrans hij a
  · intro A B hA hB
    exact H.mul_mem hA hB

private theorem det_coordinateDiagonal (i : I) (a : K) : det (coordinateDiagonal i a) = a := by
  rw [coordinateDiagonal, det_diagonal]
  calc
    (∏ j : I, if j = i then a else 1) = (if i = i then a else 1) := by
      apply Finset.prod_eq_single i
      · intro j _ hj
        simp [hj]
      · simp
    _ = a := if_pos rfl

theorem all_matrices_mem_of_cyclic_pair [CharZero K] [Nontrivial I]
    (H : Submonoid (Matrix I I K)) (hcurve : ClosedAlongCurves H)
    (p : Equiv.Perm I) (start : I)
    (hfixed : ∀ i, i ≠ p i) (hcycle : ∀ i j, ∃ k : ℕ, (p ^ k) i = j)
    (hscaled : scaledPermutation p ∈ H)
    (htrans : transvection start (p start) (1 : K) ∈ H)
    (A : Matrix I I K) : A ∈ H := by
  have helem := transvections_mem_of_cyclic_pair H hcurve p start hfixed hcycle hscaled htrans
  have hscalar := scalar_mem_of_scaledPermutation H hcurve p hscaled
  apply all_matrices_mem_of_elementary H helem
  apply diagonal_mem_of_coordinate H
  intro i a
  refine coordinate_diagonal_mem_of_powers H hcurve i (Fintype.card I)
    (Fintype.card_pos_iff.mpr ⟨i⟩) ?_ a
  intro k
  let t : K := 2 ^ k
  have ht : t ≠ 0 := pow_ne_zero _ (by norm_num)
  let B := Matrix.scalar I t⁻¹ * coordinateDiagonal i (t ^ Fintype.card I)
  have hdet : det B = 1 := by
    dsimp only [B]
    rw [Matrix.det_mul, det_coordinateDiagonal, Matrix.scalar_apply, Matrix.det_diagonal]
    rw [Finset.prod_const, Finset.card_univ, ← mul_pow, inv_mul_cancel₀ ht, one_pow]
  have hb := H.mul_mem (hscalar t) (determinant_one_mem H helem B hdet)
  change Matrix.scalar I t * (Matrix.scalar I t⁻¹ *
    coordinateDiagonal i (t ^ Fintype.card I)) ∈ H at hb
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul] at hb
  simpa only [t, ← pow_mul, Nat.mul_comm k (Fintype.card I)] using hb

/-- Two matrices suffice for any polynomial actions in characteristic zero
when the permutation moves through every coordinate in a single cycle. -/
theorem equivariant_iff_cyclic_tests [CharZero K] [Nontrivial I]
    (ρV : Matrix I I K →* Matrix V V K)
    (ρW : Matrix I I K →* Matrix W W K)
    (pV : Matrix V V (MvPolynomial (I × I) K))
    (pW : Matrix W W (MvPolynomial (I × I) K))
    (hV : ∀ A, ρV A = evaluatePolynomialMatrix pV A)
    (hW : ∀ A, ρW A = evaluatePolynomialMatrix pW A)
    (p : Equiv.Perm I) (start : I)
    (hfixed : ∀ i, i ≠ p i) (hcycle : ∀ i j, ∃ k : ℕ, (p ^ k) i = j)
    (T : Matrix W V K) :
    (∀ A, ρW A * T = T * ρV A) ↔
      (ρW (scaledPermutation p) * T = T * ρV (scaledPermutation p)) ∧
      (ρW (transvection start (p start) (1 : K)) * T =
        T * ρV (transvection start (p start) 1)) := by
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨hscale, htrans⟩ A
    exact all_matrices_mem_of_cyclic_pair (intertwiningMonoid ρV ρW T)
      (intertwining_closed_along_curves ρV ρW pV pW hV hW T)
      p start hfixed hcycle hscale htrans A

/-- The cyclic shift on the `n + 2` coordinate labels. -/
def cyclicShift (n : ℕ) : Equiv.Perm (ZMod (n + 2)) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by simp
  right_inv x := by simp

private theorem cyclicShift_pow (n k : ℕ) (x : ZMod (n + 2)) :
    ((cyclicShift n) ^ k) x = x + (k : ZMod (n + 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change x + (k : ZMod (n + 2)) + 1 = x + ((k + 1 : ℕ) : ZMod (n + 2))
    rw [Nat.cast_succ, add_assoc]

/-- A criterion on explicit test matrices, for every input degree and every
pair of finite-dimensional polynomial representations of the matrix monoid. -/
theorem equivariant_iff_two_tests [CharZero K] (n : ℕ)
    (ρV : Matrix (ZMod (n + 2)) (ZMod (n + 2)) K →* Matrix V V K)
    (ρW : Matrix (ZMod (n + 2)) (ZMod (n + 2)) K →* Matrix W W K)
    (pV : Matrix V V (MvPolynomial (ZMod (n + 2) × ZMod (n + 2)) K))
    (pW : Matrix W W (MvPolynomial (ZMod (n + 2) × ZMod (n + 2)) K))
    (hV : ∀ A, ρV A = evaluatePolynomialMatrix pV A)
    (hW : ∀ A, ρW A = evaluatePolynomialMatrix pW A)
    (T : Matrix W V K) :
    (∀ A, ρW A * T = T * ρV A) ↔
      (ρW (scaledPermutation (cyclicShift n)) * T = T * ρV (scaledPermutation (cyclicShift n))) ∧
      (ρW (transvection 0 1 (1 : K)) * T = T * ρV (transvection 0 1 1)) := by
  letI : Fact (1 < n + 2) := ⟨by omega⟩
  have hfixed (x : ZMod (n + 2)) : x ≠ cyclicShift n x := by
    change x ≠ x + 1
    intro hx
    have h : x + 1 = x + 0 := by simpa using hx.symm
    exact one_ne_zero (add_left_cancel h)
  have hcycle (x y : ZMod (n + 2)) : ∃ k : ℕ, (cyclicShift n ^ k) x = y := by
    refine ⟨(y - x).val, ?_⟩
    rw [cyclicShift_pow, ZMod.natCast_zmod_val]
    abel
  exact equivariant_iff_cyclic_tests ρV ρW pV pW hV hW (cyclicShift n) 0 hfixed hcycle T

private theorem eval_matrix_constants {J L : Type*} (D : Matrix J L K) (x : K) :
    (D.map Polynomial.C).map (Polynomial.eval x) = D := by
  apply Matrix.ext
  intro i j
  exact Polynomial.eval_C

private theorem eval_matrix_product {J L N : Type*} [Fintype L]
    (P : Matrix J L (Polynomial K)) (Q : Matrix L N (Polynomial K)) (x : K) :
    (P * Q).map (Polynomial.eval x) = P.map (Polynomial.eval x) * Q.map (Polynomial.eval x) :=
  Matrix.map_mul (f := Polynomial.evalRingHom x)

private theorem eval_charmatrix (A : Matrix I I K) (x : K) :
    A.charmatrix.map (Polynomial.eval x) = Matrix.scalar I x - A := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Polynomial.eval_sub, Polynomial.eval_C]
  by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

/-- Along a scalar shift, a matrix is invertible except at finitely many parameters.
This extends polynomial identities on the invertible matrices to all matrices. -/
private theorem identity_of_eq_on_invertibles [CharZero K] {J L : Type*}
    (f g : Matrix I I K → Matrix J L K)
    (F G : Matrix I I (Polynomial K) → Matrix J L (Polynomial K))
    (hf : ∀ C x, (F C).map (Polynomial.eval x) = f (C.map (Polynomial.eval x)))
    (hg : ∀ C x, (G C).map (Polynomial.eval x) = g (C.map (Polynomial.eval x)))
    (heq : ∀ A, det A ≠ 0 → f A = g A) (A : Matrix I I K) :
    f A = g A := by
  let C := (-A).charmatrix
  have hconst : C.map (Polynomial.eval (0 : K)) = A := by
    simp [C, eval_charmatrix]
  have hdet (x : K) : det (C.map (Polynomial.eval x)) = (-A).charpoly.eval x := by
    change det ((-A).charmatrix.map (Polynomial.eval x)) = _
    rw [eval_charmatrix, Matrix.eval_charpoly]
  have hinf : {x : K | det (C.map (Polynomial.eval x)) ≠ 0}.Infinite := by
    apply (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero).infinite_compl.mono
    intro x hx h
    have hroot : x ∈ {y : K | Polynomial.IsRoot (-A).charpoly y} := by
      change (-A).charpoly.eval x = 0
      exact (hdet x).symm.trans h
    exact hx hroot
  have hpol : F C = G C := by
    apply Matrix.ext
    intro i j
    apply Polynomial.eq_of_infinite_eval_eq
    apply hinf.mono
    intro x hx
    have hval : (F C).map (Polynomial.eval x) = (G C).map (Polynomial.eval x) := by
      rw [hf, hg, heq _ hx]
    exact congrArg (fun M : Matrix J L K => M i j) hval
  simpa only [hf, hg, hconst] using congrArg (fun M : Matrix J L (Polynomial K) =>
    M.map (Polynomial.eval 0)) hpol

/-- Polynomial entries of a group action on the nonsingular matrices extend
the same action multiplicatively to the full matrix monoid. -/
def extendPolynomialAction [CharZero K]
    (p : Matrix V V (MvPolynomial (I × I) K))
    (hone : evaluatePolynomialMatrix p 1 = 1)
    (hmul : ∀ A B, det A ≠ 0 → det B ≠ 0 →
      evaluatePolynomialMatrix p (A * B) =
        evaluatePolynomialMatrix p A * evaluatePolynomialMatrix p B) :
    Matrix I I K →* Matrix V V K where
  toFun := evaluatePolynomialMatrix p
  map_one' := hone
  map_mul' A B := by
    have hright (B : Matrix I I K) (hB : det B ≠ 0) (A : Matrix I I K) :
        evaluatePolynomialMatrix p (A * B) =
          evaluatePolynomialMatrix p A * evaluatePolynomialMatrix p B := by
      exact identity_of_eq_on_invertibles
        (fun C => evaluatePolynomialMatrix p (C * B))
        (fun C => evaluatePolynomialMatrix p C * evaluatePolynomialMatrix p B)
        (fun C => substituteCurve p (C * B.map Polynomial.C))
        (fun C => substituteCurve p C * (evaluatePolynomialMatrix p B).map Polynomial.C)
        (by intros; simp only [evaluate_substituteCurve, eval_matrix_product, eval_matrix_constants])
        (by intros; simp only [evaluate_substituteCurve, eval_matrix_product, eval_matrix_constants])
        (fun C hC => hmul C B hC hB) A
    exact identity_of_eq_on_invertibles
      (fun C => evaluatePolynomialMatrix p (A * C))
      (fun C => evaluatePolynomialMatrix p A * evaluatePolynomialMatrix p C)
      (fun C => substituteCurve p (A.map Polynomial.C * C))
      (fun C => (evaluatePolynomialMatrix p A).map Polynomial.C * substituteCurve p C)
      (by intros; simp only [evaluate_substituteCurve, eval_matrix_product, eval_matrix_constants])
      (by intros; simp only [evaluate_substituteCurve, eval_matrix_product, eval_matrix_constants])
      (fun C hC => hright C hC A) B

private theorem det_scaledPermutation_ne_zero [CharZero K] (p : Equiv.Perm I) :
    det (scaledPermutation p : Matrix I I K) ≠ 0 := by
  let P : Units (Matrix I I K) :=
    ⟨Matrix.permMatrixHom p, Matrix.permMatrixHom p⁻¹, by rw [← map_mul]; simp,
      by rw [← map_mul]; simp⟩
  have hP : IsUnit (Matrix.permMatrixHom (R := K) p) := ⟨P, rfl⟩
  have ht : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hA : IsUnit (scaledPermutation p : Matrix I I K) := (ht.map (Matrix.scalar I)).mul hP
  exact ((Matrix.isUnit_iff_isUnit_det (scaledPermutation p : Matrix I I K)).mp hA).ne_zero

/-- The two tests for actions initially given only on the general linear group. -/
theorem equivariant_iff_two_GL_tests [CharZero K] (n : ℕ)
    (pV : Matrix V V (MvPolynomial (ZMod (n + 2) × ZMod (n + 2)) K))
    (pW : Matrix W W (MvPolynomial (ZMod (n + 2) × ZMod (n + 2)) K))
    (hV₁ : evaluatePolynomialMatrix pV 1 = 1) (hW₁ : evaluatePolynomialMatrix pW 1 = 1)
    (hV : ∀ A B, det A ≠ 0 → det B ≠ 0 →
      evaluatePolynomialMatrix pV (A * B) =
        evaluatePolynomialMatrix pV A * evaluatePolynomialMatrix pV B)
    (hW : ∀ A B, det A ≠ 0 → det B ≠ 0 →
      evaluatePolynomialMatrix pW (A * B) =
        evaluatePolynomialMatrix pW A * evaluatePolynomialMatrix pW B)
    (T : Matrix W V K) :
    (∀ A, det A ≠ 0 → evaluatePolynomialMatrix pW A * T = T * evaluatePolynomialMatrix pV A) ↔
      (evaluatePolynomialMatrix pW (scaledPermutation (cyclicShift n)) * T =
        T * evaluatePolynomialMatrix pV (scaledPermutation (cyclicShift n))) ∧
      (evaluatePolynomialMatrix pW (transvection 0 1 (1 : K)) * T =
        T * evaluatePolynomialMatrix pV (transvection 0 1 1)) := by
  letI : Fact (1 < n + 2) := ⟨by omega⟩
  constructor
  · intro h
    refine ⟨h _ (det_scaledPermutation_ne_zero (cyclicShift n)), h _ ?_⟩
    rw [Matrix.det_transvection_of_ne 0 1 (Ne.symm one_ne_zero)]
    exact one_ne_zero
  · intro h A _
    exact (equivariant_iff_two_tests n
      (extendPolynomialAction pV hV₁ hV) (extendPolynomialAction pW hW₁ hW)
      pV pW (fun _ => rfl) (fun _ => rfl) T).mpr h A

#print axioms intertwining_closed_along_curves
#print axioms transvection_mem_of_one
#print axioms diagonal_mem_of_coordinate
#print axioms all_matrices_mem_of_elementary
#print axioms coordinate_diagonal_mem_of_two
#print axioms equivariant_iff_elementary_tests
#print axioms scalar_mem_of_scaledPermutation
#print axioms transvections_mem_of_cyclic_pair
#print axioms all_matrices_mem_of_cyclic_pair
#print axioms equivariant_iff_cyclic_tests
#print axioms equivariant_iff_two_tests
#print axioms extendPolynomialAction
#print axioms equivariant_iff_two_GL_tests

end MO232380
