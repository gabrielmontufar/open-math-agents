import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1
import Mathlib

/-! Lift E255 across a congruence on a finite E677 magma when the classes
have at most three elements. Left translations restrict to equivalences,
and the remaining three-point permutation identity is checked by the kernel. -/

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1

/-- The term inverse to a left translation preserves every congruence. -/
lemma cancel_left_related {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (y : G) {x z : G} (hxz : r.r (y ◇ x) (y ◇ z)) : r.r x z := by
  have hinverse := hc _ _ _ _ hxz
    (hc _ _ _ _ (hc _ _ _ _ (r.refl y) hxz) (r.refl y))
  simpa only [inverse_left h y x, inverse_left h y z] using hinverse

/-- A two-cycle of squaring in a quotient satisfying E255 is trivial. -/
lemma square_two_cycle_in_quotient {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    {x y : G} (hq : r.r x (((x ◇ x) ◇ x) ◇ x))
    (hxy : r.r (x ◇ x) y) (hyx : r.r (y ◇ y) x) : r.r x y := by
  have hfix : r.r x ((y ◇ x) ◇ x) :=
    r.trans hq (hc _ _ _ _ (hc _ _ _ _ hxy (r.refl x)) (r.refl x))
  have houter : r.r (y ◇ y) (y ◇ (x ◇ ((y ◇ x) ◇ y))) := by
    rw [← h x y]
    exact hyx
  have hinner : r.r y (x ◇ ((y ◇ x) ◇ y)) := cancel_left_related h r hc y houter
  have hswap : r.r x ((y ◇ x) ◇ y) := cancel_left_related h r hc x (r.trans hxy hinner)
  exact cancel_left_related h r hc (y ◇ x) (r.trans (r.symm hfix) hswap)

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

namespace OMA.E677SmallFibres

private def permValue (code : Fin 6) (x : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![1, 2, 0], ![2, 0, 1]] :
    Fin 6 → Fin 3 → Fin 3) code x

private def inverseCode (code : Fin 6) : Fin 6 :=
  ![0, 1, 2, 3, 5, 4] code

private theorem permLeftInverse :
    ∀ c : Fin 6, ∀ x : Fin 3, permValue (inverseCode c) (permValue c x) = x := by
  decide +kernel

private theorem permRightInverse :
    ∀ c : Fin 6, ∀ x : Fin 3, permValue c (permValue (inverseCode c) x) = x := by
  decide +kernel

private def decodePerm (c : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := permValue c
  invFun := permValue (inverseCode c)
  left_inv := permLeftInverse c
  right_inv := permRightInverse c

private theorem permValuesInjective :
    ∀ i j : Fin 6, (permValue i 0, permValue i 1) = (permValue j 0, permValue j 1) →
      i = j := by
  decide +kernel

private theorem decodePermInjective : Function.Injective decodePerm := by
  intro i j h
  exact permValuesInjective i j
    (congrArg (fun f : Equiv.Perm (Fin 3) => (f 0, f 1)) h)

private theorem decodePermSurjective : Function.Surjective decodePerm := by
  refine ((Fintype.bijective_iff_injective_and_card decodePerm).mpr
    ⟨decodePermInjective, ?_⟩).2
  simp [Fintype.card_perm] <;> decide

private def forcedValue (p inverse : Fin 3 → Fin 6) (z u : Fin 3) : Fin 3 :=
  let v := inverseCode (p u)
  let t := permValue v z
  permValue (inverse t) (permValue v t)

/- There are six permutations on three labels. With the inverse row at zero
normalized to the identity, only two inverse rows need to be enumerated. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checkedThree :
    ∀ a b c : Fin 6,
      (permValue a 0 ≠ 0 ∧ permValue b 0 ≠ 0 ∧ permValue c 0 ≠ 0) →
      (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ∀ i j : Fin 6,
        let p : Fin 3 → Fin 6 := ![a, b, c]
        let inverse : Fin 3 → Fin 6 := ![0, i, j]
        (∀ z : Fin 3,
          forcedValue p inverse z 0 ≠ forcedValue p inverse z 1 ∧
          forcedValue p inverse z 0 ≠ forcedValue p inverse z 2 ∧
          forcedValue p inverse z 1 ≠ forcedValue p inverse z 2) →
        (∀ s z : Fin 3, permValue (inverse s) z = z) ∧
          (∃ u : Fin 3, ∀ z : Fin 3, forcedValue p inverse z u = z) := by
  decide +kernel

end OMA.E677SmallFibres

namespace OMA.E677SmallFibres

private theorem decode_zero : decodePerm 0 = Equiv.refl (Fin 3) := by
  ext x
  fin_cases x <;> rfl

private theorem normalizedThree (P I : Fin 3 → Equiv.Perm (Fin 3))
    (iZero : I 0 = Equiv.refl (Fin 3))
    (missing : ∀ u, P u 0 ≠ 0)
    (rows : ∀ z, Function.Injective (fun u => I ((P u).symm z) ((P u).symm ((P u).symm z)))) :
    (∀ s z, I s z = z) ∧
      (∃ u, ∀ z, I ((P u).symm z) ((P u).symm ((P u).symm z)) = z) := by
  obtain ⟨p0, hp0⟩ := decodePermSurjective (P 0)
  obtain ⟨p1, hp1⟩ := decodePermSurjective (P 1)
  obtain ⟨p2, hp2⟩ := decodePermSurjective (P 2)
  obtain ⟨i1, hi1⟩ := decodePermSurjective (I 1)
  obtain ⟨i2, hi2⟩ := decodePermSurjective (I 2)
  let p : Fin 3 → Fin 6 := ![p0, p1, p2]
  let i : Fin 3 → Fin 6 := ![0, i1, i2]
  have hp (u : Fin 3) : decodePerm (p u) = P u := by
    fin_cases u
    · exact hp0
    · exact hp1
    · exact hp2
  have hi (s : Fin 3) : decodePerm (i s) = I s := by
    fin_cases s
    · exact decode_zero.trans iZero.symm
    · exact hi1
    · exact hi2
  have q (z u : Fin 3) :
      forcedValue p i z u = I ((P u).symm z) ((P u).symm ((P u).symm z)) := by
    change decodePerm (i ((decodePerm (p u)).symm z))
      ((decodePerm (p u)).symm ((decodePerm (p u)).symm z)) = _
    rw [hp u, hi]
  have nofix (u : Fin 3) : permValue (p u) 0 ≠ 0 := by
    change decodePerm (p u) 0 ≠ 0
    rw [hp u]
    exact missing u
  have injectiveRows (z u v : Fin 3) (h : forcedValue p i z u = forcedValue p i z v) : u = v := by
    rw [q z u, q z v] at h
    exact rows z h
  have pInjective : Function.Injective p := by
    intro u v eq
    apply injectiveRows 0 u v
    simp [forcedValue, eq]
  have different : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 :=
    ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (pInjective (show p 0 = p 1 from h)),
     fun h => (by decide : (0 : Fin 3) ≠ 2) (pInjective (show p 0 = p 2 from h)),
     fun h => (by decide : (1 : Fin 3) ≠ 2) (pInjective (show p 1 = p 2 from h))⟩
  have differentRows (z : Fin 3) :
      forcedValue p i z 0 ≠ forcedValue p i z 1 ∧
      forcedValue p i z 0 ≠ forcedValue p i z 2 ∧
      forcedValue p i z 1 ≠ forcedValue p i z 2 :=
    ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (injectiveRows z 0 1 h),
     fun h => (by decide : (0 : Fin 3) ≠ 2) (injectiveRows z 0 2 h),
     fun h => (by decide : (1 : Fin 3) ≠ 2) (injectiveRows z 1 2 h)⟩
  obtain ⟨identity, u, column⟩ := checkedThree p0 p1 p2
    ⟨nofix 0, nofix 1, nofix 2⟩ different i1 i2 differentRows
  constructor
  · intro s z
    have h : decodePerm (i s) z = z := identity s z
    rwa [hi s] at h
  · refine ⟨u, fun z => ?_⟩
    have h : forcedValue p i z u = z := column z
    rwa [q z u] at h

/-- Cancel the two left translations in the first local identity. -/
private theorem forcedByFirst {A B F : Type} (P : A → Equiv.Perm B)
    (Q : B → A ≃ F) (R : B → F ≃ B)
    (law : ∀ u t, t = P u (R t (Q (P u t) u))) (z : B) (u : A) :
    Q z u = (R ((P u).symm z)).symm ((P u).symm ((P u).symm z)) := by
  let s := (P u).symm z
  have ps : P u s = z := (P u).apply_symm_apply z
  have step := law u s
  rw [ps] at step
  apply (R s).injective
  change R s (Q z u) = R s ((R s).symm ((P u).symm s))
  rw [Equiv.apply_symm_apply]
  have key := congrArg (P u).symm step
  simpa only [Equiv.symm_apply_apply] using key.symm

private theorem foundFixerThree {A B C F : Type} (P : A → Equiv.Perm B)
    (Q : B → A ≃ F) (R : B → F ≃ B) (D : B → B ≃ C) (E : C → B ≃ A)
    (law : ∀ u t, t = P u (R t (Q (P u t) u)))
    (lawTwo : ∀ s t, t = R s (Q t (E (D s t) s)))
    (labelA : A ≃ Fin 3) (labelB : B ≃ Fin 3) (t0 : B) (zero : labelB t0 = 0) :
    ∃ u, P u t0 = t0 := by
  classical
  by_contra absent
  let labelF := (R t0).trans labelB
  let p (z : Fin 3) : Equiv.Perm (Fin 3) :=
    (labelB.symm.trans (P (labelA.symm z))).trans labelB
  let i (z : Fin 3) : Equiv.Perm (Fin 3) :=
    (labelB.symm.trans (R (labelB.symm z)).symm).trans labelF
  let q (z : Fin 3) : Equiv.Perm (Fin 3) :=
    (labelA.symm.trans (Q (labelB.symm z))).trans labelF
  have unlabelZero : labelB.symm 0 = t0 := by
    rw [← zero, Equiv.symm_apply_apply]
  have iZero : i 0 = Equiv.refl (Fin 3) := by
    ext z
    simp [i, labelF, unlabelZero]
  have missing (u : Fin 3) : p u 0 ≠ 0 := by
    intro eq
    apply absent
    refine ⟨labelA.symm u, labelB.injective ?_⟩
    simpa [p, unlabelZero, zero] using eq
  have qFormula (z u : Fin 3) :
      q z u = i ((p u).symm z) ((p u).symm ((p u).symm z)) := by
    simpa [q, i, p] using
      congrArg labelF (forcedByFirst P Q R law (labelB.symm z) (labelA.symm u))
  have rows (z : Fin 3) :
      Function.Injective (fun u => i ((p u).symm z) ((p u).symm ((p u).symm z))) := by
    intro u v eq
    apply (q z).injective
    rwa [qFormula z u, qFormula z v]
  obtain ⟨identity, u, column⟩ := normalizedThree p i iZero missing rows
  have normalized (z : Fin 3) : q z u = z := (qFormula z u).trans (column z)
  have fixedColumn (s t : B) : R s (Q t (labelA.symm u)) = t := by
    have eqQ : labelF (Q t (labelA.symm u)) = labelB t := by
      simpa [q] using normalized (labelB t)
    have eqI : labelF ((R s).symm t) = labelB t := by
      simpa [i] using identity (labelB s) (labelB t)
    have eq := labelF.injective (eqQ.trans eqI.symm)
    simpa only [Equiv.apply_symm_apply] using congrArg (R s) eq
  have constant (c : C) (s : B) : E c s = labelA.symm u := by
    let t := (D s).symm c
    have eq := lawTwo s t
    have dt : D s t = c := (D s).apply_symm_apply c
    rw [dt] at eq
    exact (Q t).injective ((R s).injective (eq.symm.trans (fixedColumn s t).symm))
  let c := D t0 t0
  have eq := (E c).injective
    ((constant c (labelB.symm 0)).trans (constant c (labelB.symm 1)).symm)
  exact (by decide : (0 : Fin 3) ≠ 1) (labelB.symm.injective eq)

private theorem foundFixerSmall {A B C F : Type} [Finite A] [Finite B]
    (P : A → Equiv.Perm B) (Q : B → A ≃ F) (R : B → F ≃ B)
    (D : B → B ≃ C) (E : C → B ≃ A)
    (law : ∀ u t, t = P u (R t (Q (P u t) u)))
    (lawTwo : ∀ s t, t = R s (Q t (E (D s t) s)))
    (equal : Nat.card A = Nat.card B) (small : Nat.card B ≤ 3) (t0 : B) :
    ∃ u, P u t0 = t0 := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  have same : Fintype.card A = Fintype.card B := by
    simpa only [Nat.card_eq_fintype_card] using equal
  have cardSmall : Fintype.card B ≤ 3 := by
    simpa only [Nat.card_eq_fintype_card] using small
  have nonzero : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨t0⟩
  by_cases three : Fintype.card B = 3
  · let labelA : A ≃ Fin 3 := (Fintype.equivFin A).trans (finCongr (same.trans three))
    let firstLabel : B ≃ Fin 3 := (Fintype.equivFin B).trans (finCongr three)
    let labelB : B ≃ Fin 3 := firstLabel.trans (Equiv.swap (firstLabel t0) 0)
    have zero : labelB t0 = 0 := by simp [labelB]
    exact foundFixerThree P Q R D E law lawTwo labelA labelB t0 zero
  · have injective : Function.Injective P := by
      intro u v eq
      apply (Q t0).injective
      rw [forcedByFirst P Q R law t0 u, forcedByFirst P Q R law t0 v, eq]
    have permCard : Fintype.card A = Fintype.card (Equiv.Perm B) := by
      have cases : Fintype.card B = 1 ∨ Fintype.card B = 2 := by omega
      rcases cases with one | two
      · simp [Fintype.card_perm, same, one, Nat.factorial]
      · simp [Fintype.card_perm, same, two, Nat.factorial]
    obtain ⟨u, eq⟩ := ((Fintype.bijective_iff_injective_and_card P).mpr
      ⟨injective, permCard⟩).2 (Equiv.refl B)
    exact ⟨u, by simp [eq]⟩

end OMA.E677SmallFibres

namespace OMA.E677SmallFibres

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

private abbrev Fibre {G : Type} (r : Setoid G) (x : G) := {y : G // r.r y x}

private def relatedFibres {G : Type} (r : Setoid G) {x y : G} (hr : r.r x y) :
    Fibre r x ≃ Fibre r y where
  toFun z := ⟨z.val, r.trans z.property hr⟩
  invFun z := ⟨z.val, r.trans z.property (r.symm hr)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def transport {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (y a b : G) (hy : r.r (y ◇ a) b) : Fibre r a ≃ Fibre r b :=
  (Equiv.ofBijective _ (fibre_transport h r hc y a)).trans (relatedFibres r hy)

theorem liftAtSmallClass {G : Type} [Magma G] [Finite G] (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    (x : G) (small : Nat.card (Fibre r x) ≤ 3) :
    x = ((x ◇ x) ◇ x) ◇ x := by
  let cRef := x ◇ x
  let aRef := cRef ◇ x
  let fRef := x ◇ aRef
  let B := Fibre r x
  let A := Fibre r aRef
  let C := Fibre r cRef
  let F := Fibre r fRef
  have ab : r.r (aRef ◇ x) x := r.symm (hq x)
  have bf : r.r (x ◇ fRef) x := by
    have pair : r.r ((aRef ◇ x) ◇ aRef) fRef :=
      hc _ _ _ _ ab (r.refl aRef)
    have equation : r.r
        (aRef ◇ (x ◇ ((aRef ◇ x) ◇ aRef))) (aRef ◇ (x ◇ fRef)) :=
      hc _ _ _ _ (r.refl aRef) (hc _ _ _ _ (r.refl x) pair)
    rw [← h x aRef] at equation
    exact cancel_left_related h r hc aRef (r.trans (r.symm equation) (r.symm ab))
  let P (u : A) : Equiv.Perm B :=
    transport h r hc u.val x x (r.trans (hc _ _ _ _ u.property (r.refl x)) ab)
  let Q (t : B) : A ≃ F :=
    transport h r hc t.val aRef fRef (hc _ _ _ _ t.property (r.refl aRef))
  let R (s : B) : F ≃ B :=
    transport h r hc s.val fRef x (r.trans (hc _ _ _ _ s.property (r.refl fRef)) bf)
  let D (s : B) : B ≃ C :=
    transport h r hc s.val x cRef (hc _ _ _ _ s.property (r.refl x))
  let E (v : C) : B ≃ A :=
    transport h r hc v.val x aRef (hc _ _ _ _ v.property (r.refl x))
  have law (u : A) (t : B) : t = P u (R t (Q (P u t) u)) := by
    apply Subtype.ext
    exact h t.val u.val
  have lawTwo (s t : B) : t = R s (Q t (E (D s t) s)) := by
    apply Subtype.ext
    exact h t.val s.val
  let c0 : C := ⟨cRef, r.refl cRef⟩
  let t0 : B := ⟨x, r.refl x⟩
  have equal : Nat.card A = Nat.card B := (Nat.card_congr (E c0)).symm
  obtain ⟨u, fixes⟩ := foundFixerSmall P Q R D E law lawTwo equal small t0
  have fixed : u.val ◇ x = x := congrArg Subtype.val fixes
  have formula := diagonal_preimage h fixed
  rw [formula] at fixed
  exact fixed.symm

theorem fibreCardEqual {G : Type} [Magma G] [Finite G] (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) (x y : G) :
    Nat.card (Fibre r x) = Nat.card (Fibre r y) := by
  let e₁ := transport h r hc (y ◇ x) y ((y ◇ x) ◇ y) (r.refl _)
  let e₂ := transport h r hc x ((y ◇ x) ◇ y) (x ◇ ((y ◇ x) ◇ y)) (r.refl _)
  have hx : r.r (y ◇ (x ◇ ((y ◇ x) ◇ y))) x := by rw [← h x y]
  let e₃ := transport h r hc y (x ◇ ((y ◇ x) ◇ y)) x hx
  exact (Nat.card_congr (e₁.trans (e₂.trans e₃))).symm

end OMA.E677SmallFibres

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

open EquationalTheories_677_255
open OMA.E677SmallFibres

/-- Lift E255 from a proper quotient whose fibres all have size four. -/
def H1 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ x : G, Nat.card {y : G // r.r y x} = 4) →
      (∀ x y : G, r.r (x ◇ x) y → r.r (y ◇ y) x → r.r x y) →
      Equation255 G

/-- Lift E255 from a proper quotient whose fibres have size at least five. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ x : G, 5 ≤ Nat.card {y : G // r.r y x}) → Equation255 G

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1.H2 := by
  intro four large G _ _ h r hc hbot htop hq x
  by_cases small : Nat.card {y : G // r.r y x} ≤ 3
  · exact liftAtSmallClass h r hc hq x small
  · by_cases equalFour : Nat.card {y : G // r.r y x} = 4
    · have sizes (z : G) : Nat.card {y : G // r.r y z} = 4 :=
        (fibreCardEqual h r hc z x).trans equalFour
      have squares (u v : G) (hu : r.r (u ◇ u) v) (hv : r.r (v ◇ v) u) : r.r u v :=
        square_two_cycle_in_quotient h r hc (hq u) hu hv
      exact four G h r hc hbot htop hq sizes squares x
    · have sizes (z : G) : 5 ≤ Nat.card {y : G // r.r y z} := by
        have equal : Nat.card {y : G // r.r y z} = Nat.card {y : G // r.r y x} :=
          fibreCardEqual h r hc z x
        omega
      exact large G h r hc hbot htop hq sizes x

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

namespace OMA.E677AdjacentFibres

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1

private theorem quotientProducts {Q : Type} [Magma Q] [Finite Q]
    (h : Equation677 Q) (hq : Equation255 Q) (b : Q) :
    let c := b ◇ b
    let a := c ◇ b
    let f := b ◇ a
    let j := c ◇ a
    let k := j ◇ b
    let l := j ◇ k
    a ◇ b = b ∧ b ◇ f = b ∧ f ◇ c = a ∧ j ◇ c = b ∧ k ◇ j = b ∧ l ◇ j = j := by
  let c := b ◇ b
  let a := c ◇ b
  let f := b ◇ a
  let j := c ◇ a
  let k := j ◇ b
  let l := j ◇ k
  have ab : a ◇ b = b := (hq b).symm
  have bf : b ◇ f = b := by
    apply left_injective h a
    calc
      a ◇ (b ◇ f) = a ◇ (b ◇ ((a ◇ b) ◇ a)) := by rw [ab]
      _ = b := (h b a).symm
      _ = a ◇ b := ab.symm
  have fc : f ◇ c = a := by
    apply left_injective h b
    calc
      b ◇ (f ◇ c) = b ◇ (f ◇ ((b ◇ f) ◇ b)) := by rw [bf]
      _ = f := (h f b).symm
      _ = b ◇ a := rfl
  have jc : j ◇ c = b := by
    apply left_injective h a
    apply left_injective h c
    calc
      c ◇ (a ◇ (j ◇ c)) = a := (h a c).symm
      _ = c ◇ b := rfl
      _ = c ◇ (a ◇ b) := by rw [ab]
  have kj : k ◇ j = b := by
    apply left_injective h b
    apply left_injective h j
    calc
      j ◇ (b ◇ (k ◇ j)) = b := (h b j).symm
      _ = j ◇ (b ◇ b) := jc.symm
  have lj : l ◇ j = j := by
    apply left_injective h k
    apply left_injective h j
    calc
      j ◇ (k ◇ (l ◇ j)) = k := (h k j).symm
      _ = j ◇ b := rfl
      _ = j ◇ (k ◇ j) := by rw [kj]
  exact ⟨ab, bf, fc, jc, kj, lj⟩

private theorem relatedProducts {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b)) (b : G) :
    let c := b ◇ b
    let a := c ◇ b
    let f := b ◇ a
    let j := c ◇ a
    let k := j ◇ b
    let l := j ◇ k
    r.r (a ◇ b) b ∧ r.r (b ◇ f) b ∧ r.r (f ◇ c) a ∧ r.r (j ◇ c) b ∧
      r.r (k ◇ j) b ∧ r.r (l ◇ j) j := by
  let : Magma (Quotient r) := ⟨fun x y =>
    Quotient.liftOn₂ x y (fun a b => Quotient.mk r (a ◇ b))
      (fun a b c d hac hbd => Quotient.sound (hc a b c d hac hbd))⟩
  have h677 : Equation677 (Quotient r) := by
    intro u v
    induction u using Quotient.inductionOn with
    | h u =>
      induction v using Quotient.inductionOn with
      | h v => exact congrArg (Quotient.mk r) (h u v)
  have h255 : Equation255 (Quotient r) := by
    intro u
    induction u using Quotient.inductionOn with
    | h u => exact Quotient.sound (hq u)
  obtain ⟨ab, bf, fc, jc, kj, lj⟩ := quotientProducts h677 h255 (Quotient.mk r b)
  exact ⟨Quotient.exact ab, Quotient.exact bf, Quotient.exact fc, Quotient.exact jc,
    Quotient.exact kj, Quotient.exact lj⟩

private abbrev Fibre {G : Type} (r : Setoid G) (a : G) := {x : G // r.r x a}

private noncomputable def transport {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    {source target : G} (y : G) (hy : r.r (y ◇ source) target) :
    Fibre r source ≃ Fibre r target :=
  (Equiv.ofBijective _ (fibre_transport h r hc y source)).trans
    { toFun := fun a => ⟨a.val, r.trans a.property hy⟩
      invFun := fun a => ⟨a.val, r.trans a.property (r.symm hy)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

private structure TranslationData (B C A F J K L : Type) where
  P : A → Equiv.Perm B
  Q : B → A ≃ F
  R : B → F ≃ B
  D : B → B ≃ C
  E : C → B ≃ A
  T : F → C ≃ A
  U : C → A ≃ J
  V : J → C ≃ B
  X : J → B ≃ K
  Y : K → J ≃ B
  nextU : J → K ≃ L
  nextP : L → Equiv.Perm J
  pqr (u : A) (t : B) : t = P u (R t (Q (P u t) u))
  derq (s t : B) : t = R s (Q t (E (D s t) s))
  rdtq (s : B) (f : F) : f = Q s (T f (D (R s f) s))
  uvpe (c : C) (a : A) : a = E c (P a (V (U c a) c))
  xydv (j : J) (s : B) : s = V j (D s (Y (X j s) j))
  nextUYX (j : J) (k : K) : k = X j (Y k (nextP (nextU j k) j))

private noncomputable def translations {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b)) (bRef : G) :
    let c := bRef ◇ bRef
    let a := c ◇ bRef
    let f := bRef ◇ a
    let j := c ◇ a
    let k := j ◇ bRef
    let l := j ◇ k
    TranslationData (Fibre r bRef) (Fibre r c) (Fibre r a) (Fibre r f)
      (Fibre r j) (Fibre r k) (Fibre r l) := by
  let cRef := bRef ◇ bRef
  let aRef := cRef ◇ bRef
  let fRef := bRef ◇ aRef
  let jRef := cRef ◇ aRef
  let kRef := jRef ◇ bRef
  let lRef := jRef ◇ kRef
  have related := relatedProducts h r hc hq bRef
  let row {u source target : G} (x : Fibre r u) (hu : r.r (u ◇ source) target) :=
    transport h r hc x.val (r.trans (hc _ _ _ _ x.property (r.refl source)) hu)
  change TranslationData (Fibre r bRef) (Fibre r cRef) (Fibre r aRef) (Fibre r fRef)
    (Fibre r jRef) (Fibre r kRef) (Fibre r lRef)
  exact
    { P := fun x => row x related.1
      Q := fun x => row x (r.refl fRef)
      R := fun x => row x related.2.1
      D := fun x => row x (r.refl cRef)
      E := fun x => row x (r.refl aRef)
      T := fun x => row x related.2.2.1
      U := fun x => row x (r.refl jRef)
      V := fun x => row x related.2.2.2.1
      X := fun x => row x (r.refl kRef)
      Y := fun x => row x related.2.2.2.2.1
      nextU := fun x => row x (r.refl lRef)
      nextP := fun x => row x related.2.2.2.2.2
      pqr := fun u t => Subtype.ext (h t.val u.val)
      derq := fun s t => Subtype.ext (h t.val s.val)
      rdtq := fun s f => Subtype.ext (h f.val s.val)
      uvpe := fun c a => Subtype.ext (h a.val c.val)
      xydv := fun j s => Subtype.ext (h s.val j.val)
      nextUYX := fun j k => Subtype.ext (h k.val j.val) }

private lemma nonfixingAt {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b)) (b : G)
    (bad : b ≠ ((b ◇ b) ◇ b) ◇ b) :
    ∀ u, (translations h r hc hq b).P u ⟨b, r.refl b⟩ ≠ ⟨b, r.refl b⟩ := by
  intro u hu
  have fixes := congrArg Subtype.val hu
  change u.val ◇ b = b at fixes
  rw [diagonal_preimage h fixes] at fixes
  exact bad fixes.symm

variable {B C A F J K L : Type} (rows : TranslationData B C A F J K L)

private lemma pInjective (t : B) : Function.Injective rows.P := by
  intro u v same
  apply (rows.Q (rows.P u t)).injective
  apply (rows.R t).injective
  apply (rows.P u).injective
  exact (rows.pqr u t).symm.trans (by simpa only [← same] using rows.pqr v t)

private lemma qFormula (u : A) (z : B) :
    let t := (rows.P u).symm z
    rows.Q z u = (rows.R t).symm ((rows.P u).symm t) := by
  let t := (rows.P u).symm z
  have eq := congrArg (fun x => (rows.R t).symm ((rows.P u).symm x)) (rows.pqr u t)
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, t] using eq.symm

private lemma eFormula (s : B) (c : C) :
    let t := (rows.D s).symm c
    rows.E c s = (rows.Q t).symm ((rows.R s).symm t) := by
  let t := (rows.D s).symm c
  have eq := congrArg (fun x => (rows.Q t).symm ((rows.R s).symm x)) (rows.derq s t)
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, t] using eq.symm

private lemma tFormula (s : B) (f : F) :
    rows.T f (rows.D (rows.R s f) s) = (rows.Q s).symm f := by
  have eq := congrArg (rows.Q s).symm (rows.rdtq s f)
  simpa only [Equiv.symm_apply_apply] using eq.symm

private lemma vFormula (c : C) (a : A) :
    rows.V (rows.U c a) c = (rows.P a).symm ((rows.E c).symm a) := by
  have eq := congrArg (fun x => (rows.P a).symm ((rows.E c).symm x)) (rows.uvpe c a)
  simpa only [Equiv.symm_apply_apply] using eq.symm

private lemma yFormula (j : J) (s : B) :
    rows.Y (rows.X j s) j = (rows.D s).symm ((rows.V j).symm s) := by
  have eq := congrArg (fun x => (rows.D s).symm ((rows.V j).symm x)) (rows.xydv j s)
  simpa only [Equiv.symm_apply_apply] using eq.symm

private lemma nextPFormula (j : J) (k : K) :
    rows.nextP (rows.nextU j k) j = (rows.Y k).symm ((rows.X j).symm k) := by
  have eq := congrArg (fun x => (rows.Y k).symm ((rows.X j).symm x)) (rows.nextUYX j k)
  simpa only [Equiv.symm_apply_apply] using eq.symm

private def forwardRows : Array Nat := #[
  228, 180, 216, 120, 156, 108, 225, 177,
  201, 57, 141, 45, 210, 114, 198, 54,
  78, 30, 147, 99, 135, 39, 75, 27]


private def inverseRows : Array Nat := #[
  228, 180, 216, 156, 120, 108, 225, 177,
  210, 147, 114, 99, 201, 141, 198, 135,
  78, 75, 57, 45, 54, 39, 30, 27]


private abbrev Point := Fin 4

private def readRow (table : Array Nat) (i : Fin 24) (x : Point) : Point :=
  ⟨(table[i.val]! >>> (2 * x.val)) % 4, Nat.mod_lt _ (by decide)⟩

private theorem rowInverses : ∀ (i : Fin 24) (x : Point),
    readRow inverseRows i (readRow forwardRows i x) = x ∧
      readRow forwardRows i (readRow inverseRows i x) = x := by
  decide +kernel

private def decodePerm (i : Fin 24) : Equiv.Perm Point where
  toFun := readRow forwardRows i
  invFun := readRow inverseRows i
  left_inv x := (rowInverses i x).1
  right_inv x := (rowInverses i x).2

private theorem rowValuesInjective : ∀ (i j : Fin 24),
    (readRow forwardRows i 0, readRow forwardRows i 1, readRow forwardRows i 2) =
      (readRow forwardRows j 0, readRow forwardRows j 1, readRow forwardRows j 2) → i = j := by
  decide +kernel

private theorem decodeInjective : Function.Injective decodePerm := by
  intro i j hij
  exact rowValuesInjective i j
    (congrArg (fun f : Equiv.Perm Point => (f 0, f 1, f 2)) hij)

private theorem decodeSurjective : Function.Surjective decodePerm := by
  refine ((Fintype.bijective_iff_injective_and_card decodePerm).mpr ⟨decodeInjective, ?_⟩).2
  simp [Fintype.card_perm] <;> decide

private noncomputable def codeOf : Equiv.Perm Point ≃ Fin 24 :=
  (Equiv.ofBijective decodePerm ⟨decodeInjective, decodeSurjective⟩).symm

private theorem decodeCodeOf (f : Equiv.Perm Point) : decodePerm (codeOf f) = f :=
  codeOf.symm_apply_apply f

private theorem decodeZero : decodePerm 0 = Equiv.refl Point := by
  apply Equiv.ext
  intro x
  fin_cases x <;> decide +kernel

private theorem codeOfRefl : codeOf (Equiv.refl Point) = 0 := by
  apply decodeInjective
  rw [decodeCodeOf, decodeZero]

private noncomputable def fourLabels {X : Type} [Finite X] (card : Nat.card X = 4) :
    X ≃ Point :=
  letI : Fintype X := Fintype.ofFinite X
  Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)

private def putFirst {X : Type} (label : X ≃ Point) (marked : X) : X ≃ Point :=
  label.trans (Equiv.swap (label marked) 0)

private theorem putFirst_zero {X : Type} (label : X ≃ Point) (marked : X) :
    putFirst label marked marked = 0 := by
  simp [putFirst]

private def mapRow {X Y : Type} (lx : X ≃ Point) (ly : Y ≃ Point) (f : X ≃ Y) :
    Equiv.Perm Point := (lx.symm.trans f).trans ly

private theorem mapRowInjective {X Y : Type} (lx : X ≃ Point) (ly : Y ≃ Point) :
    Function.Injective (mapRow lx ly) := by
  intro f g h
  apply Equiv.ext
  intro x
  apply ly.injective
  simpa only [mapRow, Equiv.trans_apply, Equiv.symm_apply_apply] using
    congrArg (fun p : Equiv.Perm Point => p (lx x)) h

private structure Labelling (B C A F J K L : Type) where
  b : B ≃ Point
  c : C ≃ Point
  a : A ≃ Point
  f : F ≃ Point
  j : J ≃ Point
  k : K ≃ Point
  l : L ≃ Point

private def labelRows {B C A F J K L : Type}
    (data : TranslationData B C A F J K L) (lab : Labelling B C A F J K L) :
    TranslationData Point Point Point Point Point Point Point where
  P u := mapRow lab.b lab.b (data.P (lab.a.symm u))
  Q t := mapRow lab.a lab.f (data.Q (lab.b.symm t))
  R t := mapRow lab.f lab.b (data.R (lab.b.symm t))
  D s := mapRow lab.b lab.c (data.D (lab.b.symm s))
  E c := mapRow lab.b lab.a (data.E (lab.c.symm c))
  T f := mapRow lab.c lab.a (data.T (lab.f.symm f))
  U c := mapRow lab.a lab.j (data.U (lab.c.symm c))
  V j := mapRow lab.c lab.b (data.V (lab.j.symm j))
  X j := mapRow lab.b lab.k (data.X (lab.j.symm j))
  Y k := mapRow lab.j lab.b (data.Y (lab.k.symm k))
  nextU j := mapRow lab.k lab.l (data.nextU (lab.j.symm j))
  nextP l := mapRow lab.j lab.j (data.nextP (lab.l.symm l))
  pqr u t := by
    simpa only [mapRow, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg lab.b (data.pqr (lab.a.symm u) (lab.b.symm t))
  derq s t := by
    simpa only [mapRow, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg lab.b (data.derq (lab.b.symm s) (lab.b.symm t))
  rdtq s f := by
    simpa only [mapRow, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg lab.f (data.rdtq (lab.b.symm s) (lab.f.symm f))
  uvpe c a := by
    simpa only [mapRow, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg lab.a (data.uvpe (lab.c.symm c) (lab.a.symm a))
  xydv j s := by
    simpa only [mapRow, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg lab.b (data.xydv (lab.j.symm j) (lab.b.symm s))
  nextUYX j k := by
    simpa only [mapRow, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg lab.k (data.nextUYX (lab.j.symm j) (lab.k.symm k))

private def IsNormalized {B C A F J K L : Type}
    (data : TranslationData B C A F J K L) (marked : B) (lab : Labelling B C A F J K L) : Prop :=
  let labelled := labelRows data lab
  lab.b marked = 0 ∧ StrictMono (fun u => codeOf (labelled.P u)) ∧
    (∀ u, labelled.P u 0 ≠ 0) ∧
    codeOf (labelled.R 0).symm = 0 ∧ codeOf (labelled.D 0) = 0

private theorem labelsByIncreasingCode {B C A F J K L : Type}
    (data : TranslationData B C A F J K L) (marked : B)
    (moves : ∀ u, data.P u marked ≠ marked)
    (baseB : B ≃ Point) (baseA : A ≃ Point) (labelJ : J ≃ Point)
    (labelK : K ≃ Point) (labelL : L ≃ Point) :
    ∃ lab : Labelling B C A F J K L, IsNormalized data marked lab := by
  let labelB := putFirst baseB marked
  let codes := fun u : Point => codeOf (mapRow labelB labelB (data.P (baseA.symm u)))
  let reorder := Tuple.sort codes
  let labelA := baseA.trans reorder.symm
  let labelF := (data.R marked).trans labelB
  let labelC := (data.D marked).symm.trans labelB
  let lab : Labelling B C A F J K L := ⟨labelB, labelC, labelA, labelF, labelJ, labelK, labelL⟩
  have hzero : labelB marked = 0 := putFirst_zero baseB marked
  have hmarked : labelB.symm 0 = marked := by
    apply labelB.injective
    simp [hzero]
  have injectiveCodes : Function.Injective codes := by
    intro x y h
    apply baseA.symm.injective
    apply pInjective data marked
    apply mapRowInjective labelB labelB
    exact codeOf.injective h
  have ordered : StrictMono (fun u => codes (reorder u)) := by
    intro x y hxy
    apply lt_of_le_of_ne (Tuple.monotone_sort codes hxy.le)
    intro heq
    exact hxy.ne (reorder.injective (injectiveCodes heq))
  have rZero : (labelRows data lab).R 0 = Equiv.refl Point := by
    apply Equiv.ext
    intro x
    simp [labelRows, lab, mapRow, labelF, hmarked]
  have dZero : (labelRows data lab).D 0 = Equiv.refl Point := by
    apply Equiv.ext
    intro x
    simp [labelRows, lab, mapRow, labelC, hmarked]
  refine ⟨lab, hzero, ordered, ?_, ?_, ?_⟩
  · intro u hu
    apply moves (labelA.symm u)
    apply labelB.injective
    simpa only [labelRows, lab, mapRow, Equiv.trans_apply, hmarked, hzero] using hu
  · rw [rZero, Equiv.refl_symm, codeOfRefl]
  · rw [dZero, codeOfRefl]

private theorem labelsAtFailure {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b))
    (four : ∀ b : G, Nat.card (Fibre r b) = 4) (b : G)
    (bad : b ≠ ((b ◇ b) ◇ b) ◇ b) :
    let c := b ◇ b
    let a := c ◇ b
    let f := b ◇ a
    let j := c ◇ a
    let k := j ◇ b
    let l := j ◇ k
    ∃ lab : Labelling (Fibre r b) (Fibre r c) (Fibre r a) (Fibre r f)
        (Fibre r j) (Fibre r k) (Fibre r l),
      IsNormalized (translations h r hc hq b) ⟨b, r.refl b⟩ lab := by
  exact labelsByIncreasingCode (translations h r hc hq b) ⟨b, r.refl b⟩
    (nonfixingAt h r hc hq b bad) (fourLabels (four _)) (fourLabels (four _))
    (fourLabels (four _)) (fourLabels (four _)) (fourLabels (four _))

private abbrev Four := Fin 4
private abbrev FourTranslations := TranslationData Four Four Four Four Four Four Four

-- The observed number of pairs (s,t) in the histogram column for a
-- is four. The bijection sends (s,t) to c = D_s(t).
private abbrev BalancedPairs (data : FourTranslations) (a : Four) :=
  {st : Four × Four // (data.R st.1).symm st.2 = data.Q st.2 a}

private theorem eAtDiagonal (data : FourTranslations) (s t : Four) :
    data.E (data.D s t) s = (data.Q t).symm ((data.R s).symm t) := by
  simpa only [Equiv.symm_apply_apply] using eFormula data s (data.D s t)

private def balanceEquiv (data : FourTranslations) (a : Four) : BalancedPairs data a ≃ Four where
  toFun st := data.D st.val.1 st.val.2
  invFun c :=
    let s := (data.E c).symm a
    let t := (data.D s).symm c
    ⟨(s, t), by
      have e := eAtDiagonal data s t
      rw [show data.D s t = c from (data.D s).apply_symm_apply c] at e
      rw [show data.E c s = a from (data.E c).apply_symm_apply a] at e
      exact ((data.Q t).apply_symm_apply _).symm.trans (congrArg (data.Q t) e).symm⟩
  left_inv st := by
    rcases st with ⟨⟨s, t⟩, hs⟩
    change (data.R s).symm t = data.Q t a at hs
    have he : data.E (data.D s t) s = a := by
      rw [eAtDiagonal, hs, Equiv.symm_apply_apply]
    have s_eq : (data.E (data.D s t)).symm a = s := by
      apply (data.E (data.D s t)).injective
      simp only [Equiv.apply_symm_apply, he]
    apply Subtype.ext
    change ((data.E (data.D s t)).symm a,
      (data.D ((data.E (data.D s t)).symm a)).symm (data.D s t)) = (s, t)
    simp only [s_eq, Equiv.symm_apply_apply]
  right_inv c := by exact (data.D ((data.E c).symm a)).apply_symm_apply c

private theorem balancedPairsCard (data : FourTranslations) (a : Four) :
    Fintype.card (BalancedPairs data a) = 4 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (balanceEquiv data a)

private def wValue (data : FourTranslations) (c a : Four) : Four :=
  (data.P a).symm ((data.E c).symm a)

private abbrev TracePairs (data : FourTranslations) :=
  {sa : Four × Four // wValue data (data.D sa.1 sa.1) sa.2 = sa.1}

private def traceNeighbor (data : FourTranslations) (sa : TracePairs data) : Four :=
  data.U (data.D sa.val.1 sa.val.1) sa.val.2

private theorem traceGivesFixer (data : FourTranslations) (sa : TracePairs data) :
    let s := sa.val.1
    let j := traceNeighbor data sa
    data.nextP (data.nextU j (data.X j s)) j = j := by
  let s := sa.val.1
  let j := traceNeighbor data sa
  let k := data.X j s
  have hv : data.V j (data.D s s) = s := by
    exact (vFormula data (data.D s s) sa.val.2).trans sa.property
  have hy : data.Y k j = s := by
    apply (data.D s).injective
    apply (data.V j).injective
    exact (data.xydv j s).symm.trans hv.symm
  change data.nextP (data.nextU j k) j = j
  apply (data.Y k).injective
  rw [nextPFormula, Equiv.apply_symm_apply, hy]
  exact (data.X j).symm_apply_apply s

private def UniqueFixer {B C A F J K L : Type} (data : TranslationData B C A F J K L) : Prop :=
  ∀ j l l', data.nextP l j = j → data.nextP l' j = j → l = l'

private theorem traceNeighborInjective (data : FourTranslations) (unique : UniqueFixer data) :
    Function.Injective (traceNeighbor data) := by
  intro u v same
  let j := traceNeighbor data u
  have hu : data.nextP (data.nextU j (data.X j u.val.1)) j = j := traceGivesFixer data u
  have hv : data.nextP (data.nextU j (data.X j v.val.1)) j = j := by
    simpa only [j, same] using traceGivesFixer data v
  have hs : u.val.1 = v.val.1 := (data.X j).injective
    ((data.nextU j).injective (unique j _ _ hu hv))
  apply Subtype.ext
  refine Prod.ext hs ?_
  apply (data.U (data.D u.val.1 u.val.1)).injective
  simpa only [traceNeighbor, ← hs] using same

private theorem tracePairsCard (data : FourTranslations) (unique : UniqueFixer data) :
    Fintype.card (TracePairs data) ≤ 4 := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (traceNeighborInjective data unique)

-- Each point with a fixer lies in the image of the same map.
private theorem fixerGivesTrace (data : FourTranslations) (j l : Four)
    (fixes : data.nextP l j = j) : ∃ sa : TracePairs data, traceNeighbor data sa = j := by
  let k := (data.nextU j).symm l
  let s := (data.X j).symm k
  let c := data.D s s
  let a := (data.U c).symm j
  have h_next : data.nextP (data.nextU j k) j = j := by
    simpa only [k, Equiv.apply_symm_apply] using fixes
  have h_x : data.X j s = k := (data.X j).apply_symm_apply k
  have h_y : data.Y k j = s := by
    apply (data.X j).injective
    rw [h_x]
    simpa only [h_next] using (data.nextUYX j k).symm
  have h_v : data.V j c = s := by
    simpa only [h_x, h_y, c] using (data.xydv j s).symm
  have h_u : data.U c a = j := (data.U c).apply_symm_apply j
  refine ⟨⟨(s, a), ?_⟩, h_u⟩
  change wValue data c a = s
  calc
    wValue data c a = data.V (data.U c a) c := (vFormula data c a).symm
    _ = s := by simpa only [h_u] using h_v

private theorem traceSmallGivesUnfixed (data : FourTranslations)
    (small : Fintype.card (TracePairs data) < 4) : ∃ j : Four, ∀ l, data.nextP l j ≠ j := by
  classical
  have not_surj : ¬Function.Surjective (traceNeighbor data) := by
    intro hs
    have bound := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_fin] at bound
    omega
  simp only [Function.Surjective, not_forall, not_exists] at not_surj
  obtain ⟨j, hj⟩ := not_surj
  refine ⟨j, fun l hl => ?_⟩
  obtain ⟨sa, hsa⟩ := fixerGivesTrace data j l hl
  exact hj sa hsa

private theorem uniqueMagmaFixer {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b)) (b : G) :
    UniqueFixer (translations h r hc hq b) := by
  intro j l l' hfix hfix'
  have h₁ := congrArg Subtype.val hfix
  have h₂ := congrArg Subtype.val hfix'
  change l.val ◇ j.val = j.val at h₁
  change l'.val ◇ j.val = j.val at h₂
  exact Subtype.ext ((diagonal_preimage h h₁).trans (diagonal_preimage h h₂).symm)

open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2
  (cancel_left_related)

private theorem relatedFixer {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    {x y : G} (fixes : r.r (y ◇ x) x) : r.r y ((x ◇ x) ◇ x) := by
  have related : r.r (y ◇ (x ◇ ((y ◇ x) ◇ y))) (y ◇ (x ◇ (x ◇ y))) :=
    hc _ _ _ _ (r.refl y) (hc _ _ _ _ (r.refl x) (hc _ _ _ _ fixes (r.refl y)))
  rw [← h x y] at related
  have hx : r.r (x ◇ (x ◇ y)) x :=
    cancel_left_related h r hc y (r.trans (r.symm related) (r.symm fixes))
  apply cancel_left_related h r hc x
  apply cancel_left_related h r hc x
  exact r.trans hx (by rw [← h x x])

-- If the diagonal equation held at this point, its canonical fixer would
-- be in the class used to define nextP.
private theorem noFixerMeansNeighborFailure {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b)) (b : G)
    (j : Fibre r ((b ◇ b) ◇ ((b ◇ b) ◇ b)))
    (unfixed : ∀ l, (translations h r hc hq b).nextP l j ≠ j) :
    j.val ≠ ((j.val ◇ j.val) ◇ j.val) ◇ j.val := by
  intro good
  let jRef := (b ◇ b) ◇ ((b ◇ b) ◇ b)
  let lRef := jRef ◇ (jRef ◇ b)
  let u := (j.val ◇ j.val) ◇ j.val
  have fixed : u ◇ j.val = j.val := good.symm
  have h_u : r.r (u ◇ jRef) jRef := by
    have rel : r.r (u ◇ jRef) (u ◇ j.val) := hc _ _ _ _ (r.refl u) (r.symm j.property)
    rw [fixed] at rel
    exact r.trans rel j.property
  have h_l : r.r (lRef ◇ jRef) jRef := (relatedProducts h r hc hq b).2.2.2.2.2
  have related : r.r u lRef :=
    r.trans (relatedFixer h r hc h_u) (r.symm (relatedFixer h r hc h_l))
  exact unfixed ⟨u, related⟩ (Subtype.ext fixed)

private theorem labelledUnique {B C A F J K L : Type}
    (data : TranslationData B C A F J K L) (lab : Labelling B C A F J K L)
    (unique : UniqueFixer data) : UniqueFixer (labelRows data lab) := by
  intro j l l' hl hl'
  apply lab.l.symm.injective
  apply unique (lab.j.symm j)
  · apply lab.j.injective
    simpa only [labelRows, mapRow, Equiv.trans_apply, Equiv.apply_symm_apply] using hl
  · apply lab.j.injective
    simpa only [labelRows, mapRow, Equiv.trans_apply, Equiv.apply_symm_apply] using hl'

private theorem traceForcesNeighborFailure {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b)) (b : G) :
    let c := b ◇ b
    let a := c ◇ b
    let f := b ◇ a
    let j := c ◇ a
    let k := j ◇ b
    let l := j ◇ k
    ∀ lab : Labelling (Fibre r b) (Fibre r c) (Fibre r a) (Fibre r f)
        (Fibre r j) (Fibre r k) (Fibre r l),
      Fintype.card (TracePairs (labelRows (translations h r hc hq b) lab)) < 4 →
      ∃ y : Fibre r j, y.val ≠ ((y.val ◇ y.val) ◇ y.val) ◇ y.val := by
  dsimp only
  intro lab small
  obtain ⟨n, hn⟩ := traceSmallGivesUnfixed (labelRows (translations h r hc hq b) lab) small
  let y := lab.j.symm n
  refine ⟨y, noFixerMeansNeighborFailure h r hc hq b y ?_⟩
  intro l hl
  apply hn (lab.l l)
  simpa only [labelRows, mapRow, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, y]
    using congrArg lab.j hl

private theorem vColumnCounts (data : FourTranslations) (c b : Point) :
    Nat.card {j : Point // data.V j c = b} = Nat.card {a : Point // wValue data c a = b} := by
  symm
  refine Nat.card_congr ((data.U c).subtypeEquiv ?_)
  intro a
  simp only [wValue, vFormula data c a]

private theorem matchProfile (data : FourTranslations) (j l : Point) :
    Nat.card {k : Point // data.Y k l = (data.X j).symm k} =
      Nat.card {u : Point // data.nextP u j = l} := by
  refine Nat.card_congr ((data.nextU j).subtypeEquiv ?_)
  intro k
  rw [nextPFormula]
  constructor
  · intro hy
    apply (data.Y k).injective
    exact ((data.Y k).apply_symm_apply _).trans hy.symm
  · intro hy
    rw [← hy, Equiv.apply_symm_apply]

private def sameFibreLabels {G : Type} (r : Setoid G) {a b : G} (h : r.r a b) :
    Fibre r a ≃ Fibre r b where
  toFun x := ⟨x.val, r.trans x.property h⟩
  invFun x := ⟨x.val, r.trans x.property (r.symm h)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

-- The family nextP from a point b is the same family of left translations
-- as P for the neighbor j, after changing representatives of the fibres.
private theorem neighborRows {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b)) (b : G) :
    let jRef := (b ◇ b) ◇ ((b ◇ b) ◇ b)
    let lRef := jRef ◇ (jRef ◇ b)
    ∀ j : Fibre r jRef,
      ∃ (ej : Fibre r jRef ≃ Fibre r j.val)
        (el : Fibre r lRef ≃ Fibre r ((j.val ◇ j.val) ◇ j.val)),
        ∀ y u, ej ((translations h r hc hq b).nextP u y) =
          (translations h r hc hq j.val).P (el u) (ej y) := by
  dsimp only
  intro j
  let jRef := (b ◇ b) ◇ ((b ◇ b) ◇ b)
  let lRef := jRef ◇ (jRef ◇ b)
  have j_equiv : r.r jRef j.val := r.symm j.property
  have h_l : r.r (lRef ◇ jRef) jRef := (relatedProducts h r hc hq b).2.2.2.2.2
  have sigma_equiv : r.r ((jRef ◇ jRef) ◇ jRef) ((j.val ◇ j.val) ◇ j.val) :=
    hc _ _ _ _ (hc _ _ _ _ j_equiv j_equiv) j_equiv
  let ej := sameFibreLabels r j_equiv
  let el := sameFibreLabels r (r.trans (relatedFixer h r hc h_l) sigma_equiv)
  exact ⟨ej, el, fun _ _ => Subtype.ext rfl⟩

private noncomputable def hitCount {U T : Type} (p : U → Equiv.Perm T) (x y : T) : Nat :=
  Nat.card {u : U // p u x = y}

private theorem hitsPreserved {U T U' T' : Type}
    (p : U → Equiv.Perm T) (p' : U' → Equiv.Perm T') (eu : U ≃ U') (et : T ≃ T')
    (commutes : ∀ x u, et (p u x) = p' (eu u) (et x)) (x y : T) :
    hitCount p x y = hitCount p' (et x) (et y) := by
  refine Nat.card_congr (eu.subtypeEquiv ?_)
  intro u
  rw [← commutes]
  exact ⟨congrArg et, fun h => et.injective h⟩

private def SingletonProfile {U T : Type} (p : U → Equiv.Perm T) : Prop :=
  (∀ x : T, 2 ≤ Nat.card {y : T // hitCount p x y = 1}) ∧
    Nat.card {xy : T × T // hitCount p xy.1 xy.2 = 1} = 10

private theorem singletonProfilePreserved {U T U' T' : Type}
    (p : U → Equiv.Perm T) (p' : U' → Equiv.Perm T') (eu : U ≃ U') (et : T ≃ T')
    (commutes : ∀ x u, et (p u x) = p' (eu u) (et x)) :
    SingletonProfile p ↔ SingletonProfile p' := by
  have hit := hitsPreserved p p' eu et commutes
  have perRow (x : T) :
      Nat.card {y : T // hitCount p x y = 1} = Nat.card {y : T' // hitCount p' (et x) y = 1} :=
    Nat.card_congr (et.subtypeEquiv (fun y => by rw [hit x y]))
  have total : Nat.card {xy : T × T // hitCount p xy.1 xy.2 = 1} =
      Nat.card {xy : T' × T' // hitCount p' xy.1 xy.2 = 1} :=
    Nat.card_congr ((et.prodCongr et).subtypeEquiv (fun xy => by
      change hitCount p xy.1 xy.2 = 1 ↔ hitCount p' (et xy.1) (et xy.2) = 1
      rw [hit xy.1 xy.2]))
  constructor
  · rintro ⟨rows, allRows⟩
    refine ⟨?_, total.symm.trans allRows⟩
    intro x'
    obtain ⟨x, rfl⟩ := et.surjective x'
    rw [← perRow]
    exact rows x
  · rintro ⟨rows, allRows⟩
    refine ⟨?_, total.trans allRows⟩
    intro x
    rw [perRow]
    exact rows (et x)

end OMA.E677AdjacentFibres
