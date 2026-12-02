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

private def digit (word point : Nat) : Nat := (word >>> (2 * point)) &&& 3

private def laneCount : Nat := 24 ^ 3
private def parameter (n row : Nat) : Nat :=
  if row == 0 then 0 else (n / 24 ^ (3 - row)) % 24

private def addresses (position p : Nat) : Nat :=
  let row := digit inverseRows[p]! position
  4 * row + digit inverseRows[p]! row

private abbrev PointTranslations := TranslationData Point Point Point Point Point Point Point

private theorem digitRead (table : Array Nat) (i : Fin 24) (x : Point) :
    digit table[i.val]! x.val = (readRow table i x).val :=
  Nat.and_two_pow_sub_one_eq_mod _ 2

private theorem forwardDigit (f : Equiv.Perm Point) (x : Point) :
    digit forwardRows[(codeOf f).val]! x.val = (f x).val := by
  calc
    _ = (decodePerm (codeOf f) x).val := digitRead forwardRows _ _
    _ = _ := by rw [decodeCodeOf]

private theorem inverseDigit (f : Equiv.Perm Point) (x : Point) :
    digit inverseRows[(codeOf f).val]! x.val = (f.symm x).val := by
  calc
    _ = ((decodePerm (codeOf f)).symm x).val := digitRead inverseRows _ _
    _ = _ := by rw [decodeCodeOf]

private def encodeInverses (rows : Point → Fin 24) : Nat :=
  576 * (rows 1).val + 24 * (rows 2).val + (rows 3).val

private theorem inversesInRange (rows : Point → Fin 24) :
    encodeInverses rows < laneCount := by
  have h₁ := (rows 1).isLt
  have h₂ := (rows 2).isLt
  have h₃ := (rows 3).isLt
  norm_num [encodeInverses, laneCount]
  omega

private theorem inverseParameter (rows : Point → Fin 24) (first : rows 0 = 0) (x : Point) :
    parameter (encodeInverses rows) x.val = (rows x).val := by
  have h₁ := (rows 1).isLt
  have h₂ := (rows 2).isLt
  have h₃ := (rows 3).isLt
  fin_cases x
  · change parameter (encodeInverses rows) 0 = (rows 0).val
    simp [parameter, first]
  · change parameter (encodeInverses rows) 1 = (rows 1).val
    norm_num [parameter, encodeInverses] at * <;> omega
  · change parameter (encodeInverses rows) 2 = (rows 2).val
    norm_num [parameter, encodeInverses] at * <;> omega
  · change parameter (encodeInverses rows) 3 = (rows 3).val
    norm_num [parameter, encodeInverses] at * <;> omega

private theorem addressByCode (f : Equiv.Perm Point) (z : Point) :
    addresses z.val (codeOf f).val = 4 * (f.symm z).val + (f.symm (f.symm z)).val := by
  simp only [addresses, inverseDigit]

private theorem firstLawByDigits (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (u z : Point) :
    let i := encodeInverses (fun t => codeOf (rows.R t).symm)
    let address := addresses z.val (codeOf (rows.P u)).val
    digit forwardRows[parameter i (address / 4)]! (address % 4) = (rows.Q z u).val := by
  let codes := fun t => codeOf (rows.R t).symm
  let i := encodeInverses codes
  let t := (rows.P u).symm z
  let x := (rows.P u).symm t
  have x_lt := x.isLt
  change digit forwardRows[parameter i (addresses z.val (codeOf (rows.P u)).val / 4)]!
    (addresses z.val (codeOf (rows.P u)).val % 4) = (rows.Q z u).val
  rw [addressByCode]
  change digit forwardRows[parameter i ((4 * t.val + x.val) / 4)]!
    ((4 * t.val + x.val) % 4) = (rows.Q z u).val
  have ht : (4 * t.val + x.val) / 4 = t.val := by omega
  have hx : (4 * t.val + x.val) % 4 = x.val := by omega
  rw [ht, hx, inverseParameter codes first t]
  change digit forwardRows[(codeOf (rows.R t).symm).val]! x.val = (rows.Q z u).val
  rw [forwardDigit]
  exact congrArg (fun y : Point => y.val) (qFormula rows u z).symm

private theorem distinctNumericQ (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (u v z : Point) (hne : u ≠ v) :
    let i := encodeInverses (fun t => codeOf (rows.R t).symm)
    let address k := addresses z.val (codeOf (rows.P k)).val
    digit forwardRows[parameter i (address u / 4)]! (address u % 4) ≠
      digit forwardRows[parameter i (address v / 4)]! (address v % 4) := by
  dsimp only
  rw [firstLawByDigits rows first u z, firstLawByDigits rows first v z]
  exact fun same => hne ((rows.Q z).injective (Fin.ext same))

private theorem movedZeroByCode (f : Equiv.Perm Point) (moves : f 0 ≠ 0) :
    digit forwardRows[(codeOf f).val]! 0 ≠ 0 := by
  change digit forwardRows[(codeOf f).val]! (0 : Point).val ≠ 0
  rw [forwardDigit]
  exact fun same => moves (Fin.ext same)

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

private def expectedInverseChoices : List Nat := [
  6633014790, 10250601990, 10829415942, 13723485702, 14302299654, 5906356742, 9864731142, 10467662342,
  13482318342, 14085249542, 4823989511, 9864723719, 5906350343, 13482311943, 14085243143, 14229946631,
  4824122631, 9864727815, 4824217895, 5906348327, 11115673895, 14085241127, 14229944615, 4679352615,
  6471368999, 11308450087, 4824221991, 5906352423, 6633015591, 8441809191, 9864726823, 9909815591,
  10126870823, 10250602791, 10467658023, 11115677991, 13482314023, 14085245223, 4823987527, 5906117959,
  6632781127, 8441574727, 10250368327, 10829182279, 11115443527, 13723252039, 14085010759, 14157362503,
  14229714247, 14302065991, 4679513415, 5560317255, 8152397127, 4824154439, 6632948039, 8441741639,
  9909748039, 10250535239, 14302064999, 4824186215, 14302200167, 6633013607, 9909813607, 10250600807,
  10829414759, 4824224103, 4824186247, 6633013639, 10126868871, 10250600839, 13723484551, 4824224135,
  10467590567, 14085177767, 14157529511, 14229881255, 14302232999, 9864726983, 9909815751, 10126870983,
  10250602951, 13723486663, 4824089063, 10467656167, 11115676135, 14085243367, 14229946855, 5767906823,
  5858084359, 6002787847, 5906353671, 10467659271, 14085246471, 14157598215, 8441811463, 9909817863,
  10250605063, 13723488775, 4824124967, 6134946343, 6391847463, 6536550951, 9864721768, 14302134632,
  13190568, 9136850344, 10247292328, 9864729000, 14302301704, 9122121, 2698719561, 14071574857,
  446248265, 577320265, 277464393, 1871299913, 9772320073, 14302167433, 1321878953, 2005550505,
  9060369833, 2766916105, 6391843337, 12416961033, 14302203401, 6292195881, 8179632681, 9864723850,
  9864727946, 2259403178, 5858116010, 9330999722, 5445993898, 10891249066, 3002812906, 3501935082,
  12080335338, 9864724875, 478890411, 12109695403, 13984549291, 14302134763, 9864729100, 14302301711,
  9864731184, 9909819952, 10126875184, 10250607152, 10467662384, 10829421104, 13482318384, 13723490864,
  14085249584, 14157601328, 14229953072, 14302304816]


private def points : List Nat := [0, 1, 2, 3]
private def codes : List Nat := List.range 24

private def lowBits (count : Nat) : Nat := (1 <<< count) - 1
private def allLanes : Nat := lowBits laneCount

private def valueMask (address value : Nat) : Nat :=
  let row := address / 4
  let point := address % 4
  if row == 0 then
    if point == value then allLanes else 0
  else
    let width := 24 ^ (3 - row)
    let block := codes.foldl (fun mask p =>
      if digit forwardRows[p]! point == value then mask ||| (lowBits width <<< (width * p))
      else mask) 0
    block * (allLanes / lowBits (24 * width))

private def inequalityMasks : Array Nat :=
  let values := (List.range 64).toArray.map (fun k => valueMask (k / 4) (k % 4))
  (List.range 256).toArray.map (fun k =>
    let i := k / 16
    let j := k % 16
    if i / 4 == j / 4 then
      if i == j then 0 else allLanes
    else
      let collisions := points.foldl (fun mask v =>
        mask ||| (values[4 * i + v]! &&& values[4 * j + v]!)) 0
      allLanes ^^^ collisions)

private def pairMasks : Array Nat :=
  let inequality := inequalityMasks
  (List.range (24 * 24)).toArray.map (fun ij =>
    points.foldl (fun mask z =>
      let i := addresses z (ij / 24)
      let j := addresses z (ij % 24)
      mask &&& inequality[16 * i + j]!) allLanes)

-- Each recursive call only explores a half containing at least one set bit.
private def setLanes (depth mask first : Nat) : List Nat :=
  if mask == 0 then [] else
  match depth with
  | 0 => [first]
  | depth + 1 =>
    let half := 1 <<< depth
    setLanes depth (mask &&& lowBits half) first ++
      setLanes depth (mask >>> half) (first + half)

private def packedInverseRows (i : Nat) : Nat :=
  forwardRows[0]! ||| (forwardRows[parameter i 1]! <<< 8) |||
    (forwardRows[parameter i 2]! <<< 16) ||| (forwardRows[parameter i 3]! <<< 24)

private def columnCounts (rows t : Nat) : Nat :=
  -- Four additions, each into a three-bit slot for one label of F.
  (1 <<< (3 * digit rows t)) + (1 <<< (3 * digit rows (4 + t))) +
    (1 <<< (3 * digit rows (8 + t))) + (1 <<< (3 * digit rows (12 + t)))

private def balancedDirect (paths : Array Nat) (a b c d i : Nat) : Bool :=
  let rows := packedInverseRows i
  let h0 := columnCounts rows 0
  let h1 := columnCounts rows 1
  let h2 := columnCounts rows 2
  let h3 := columnCounts rows 3
  let correct := fun p =>
    let addresses := paths[p]!
    let lookup := fun t counts =>
      let address := (addresses >>> (4 * t)) &&& 15
      (counts >>> (3 * digit rows address)) &&& 7
    lookup 0 h0 + lookup 1 h1 + lookup 2 h2 + lookup 3 h3 == 4
  correct a && correct b && correct c && correct d

private def normalizedInverseChoices : List Nat :=
  let pairs := pairMasks
  let pathWords := codes.toArray.map (fun p => points.foldl (fun word z =>
    word ||| (addresses z p <<< (4 * z))) 0)
  let compatible := fun p q => pairs[24 * p + q]!
  let moving := codes.filter (fun p => digit forwardRows[p]! 0 != 0)
  let later := fun p : Nat => moving.filter (fun q => p < q)
  moving.flatMap (fun a => (later a).flatMap (fun b =>
    let ab := compatible a b
    if ab == 0 then [] else
    (later b).flatMap (fun c =>
      let abc := ab &&& compatible a c &&& compatible b c
      if abc == 0 then [] else
      (later c).flatMap (fun d =>
        let lanes := abc &&& compatible a d &&& compatible b d &&& compatible c d
        let packed := a + 32 * b + 1024 * c + 32768 * d
        (setLanes 14 lanes 0).filterMap (fun i =>
          if balancedDirect pathWords a b c d i then some (packed + 1048576 * i) else none)))))

private theorem lowBitsBit (width i : Nat) :
    (lowBits width).testBit i = decide (i < width) := by
  simpa only [lowBits, Nat.shiftLeft_eq, Nat.one_mul] using Nat.testBit_two_pow_sub_one width i

private theorem bitOfUnion (indices : List Nat) (mask : Nat → Nat) (base i : Nat) :
    (indices.foldl (fun bits j => bits ||| mask j) base).testBit i =
      (base.testBit i || indices.any (fun j => (mask j).testBit i)) := by
  induction indices generalizing base with
  | nil => simp
  | cons j rest ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

private theorem bitInWindow {width : Nat} (pos : 0 < width) (slot i : Nat) :
    ((lowBits width) <<< (width * slot)).testBit i = decide (i / width = slot) := by
  rw [Nat.testBit_shiftLeft, lowBitsBit]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [Nat.div_eq_iff pos, Nat.mul_comm slot width]
  omega

private def windowsMask (width count : Nat) (includeSlot : Nat → Bool) : Nat :=
  (List.range count).foldl (fun bits slot =>
    bits ||| (if includeSlot slot then lowBits width <<< (width * slot) else 0)) 0

private theorem bitOfWindows {width : Nat} (pos : 0 < width) (count i : Nat)
    (includeSlot : Nat → Bool) :
    (windowsMask width count includeSlot).testBit i =
      (decide (i / width < count) && includeSlot (i / width)) := by
  have bit (j : Nat) :
      (if includeSlot j then lowBits width <<< (width * j) else 0).testBit i =
        (includeSlot j && decide (i / width = j)) := by
    cases h : includeSlot j <;> simp [h, bitInWindow pos]
  rw [windowsMask, bitOfUnion]
  simp only [Nat.zero_testBit, Bool.false_or, bit]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hflag, heq⟩
    rw [heq]
    exact ⟨hj, hflag⟩
  · rintro ⟨hi, hflag⟩
    exact ⟨i / width, hi, hflag, rfl⟩

private def repeatedMask (width count tile : Nat) : Nat :=
  (List.range count).foldl (fun bits j => bits ||| (tile <<< (width * j))) 0

private theorem bitOfRepeated {width count i : Nat} (tile : Nat)
    (pos : 0 < width) (outside : ∀ j, width ≤ j → tile.testBit j = false)
    (within : i < width * count) :
    (repeatedMask width count tile).testBit i = tile.testBit (i % width) := by
  rw [repeatedMask, bitOfUnion]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq]
  have rem : i - width * (i / width) = i % width := by
    have h := Nat.mod_add_div i width
    omega
  constructor
  · rintro ⟨j, hj, offset, found⟩
    have innerLt : i - width * j < width := by
      by_contra! tooLarge
      rw [outside _ tooLarge] at found
      contradiction
    have bj : i / width = j := by
      apply (Nat.div_eq_iff pos).mpr
      rw [Nat.mul_comm j width]
      exact ⟨offset, by omega⟩
    rwa [← bj, rem] at found
  · intro found
    have j_lt : i / width < count := (Nat.div_lt_iff_lt_mul pos).mpr
      (by simpa only [Nat.mul_comm] using within)
    have offset : width * (i / width) ≤ i := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self i width
    exact ⟨i / width, j_lt, offset, by simpa only [rem] using found⟩

private def maskByWindows (address value : Nat) : Nat :=
  let row := address / 4
  if row = 0 then valueMask address value else
    let width := 24 ^ (3 - row)
    let tile := windowsMask width 24 (fun p => digit forwardRows[p]! (address % 4) == value)
    repeatedMask (24 * width) (24 ^ (row - 1)) tile

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem maskByWindowsEq : ∀ (a : Fin 16) (v : Fin 4),
    valueMask a.val v.val = maskByWindows a.val v.val := by
  decide +kernel

private theorem windowWidths : ∀ r : Fin 4, r.val ≠ 0 →
    24 * 24 ^ (3 - r.val) * 24 ^ (r.val - 1) = laneCount := by
  decide +kernel

private theorem windowDivision (r : Fin 4) (i : Nat) :
    let width := 24 ^ (3 - r.val)
    (i % (24 * width)) / width = (i / width) % 24 := by
  fin_cases r <;> norm_num <;> omega

private theorem identityDigit : ∀ p : Fin 4, digit forwardRows[0]! p.val = p.val := by
  decide +kernel

private theorem bitOfValueMask (a : Fin 16) (v : Fin 4) {i : Nat} (within : i < laneCount) :
    (valueMask a.val v.val).testBit i =
      (digit forwardRows[parameter i (a.val / 4)]! (a.val % 4) == v.val) := by
  by_cases hzero : a.val / 4 = 0
  · have hDigit := identityDigit ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩
    change digit forwardRows[0]! (a.val % 4) = a.val % 4 at hDigit
    by_cases heq : a.val % 4 = v.val
    · simp [valueMask, parameter, hzero, heq, allLanes, lowBitsBit, within, identityDigit v]
    · simp [valueMask, parameter, hzero, hDigit, heq, allLanes, lowBitsBit, within]
  · have arange := a.isLt
    let row : Fin 4 := ⟨a.val / 4, by omega⟩
    let width := 24 ^ (3 - row.val)
    let keep := fun (p : Nat) => digit forwardRows[p]! (a.val % 4) == v.val
    let tile := windowsMask width 24 keep
    have widthPos : 0 < width := by dsimp [width]; positivity
    have nrange : i < 24 * width * 24 ^ (row.val - 1) := by
      rw [show 24 * width * 24 ^ (row.val - 1) = laneCount from windowWidths row hzero]
      exact within
    have high : ∀ j, 24 * width ≤ j → tile.testBit j = false := by
      intro j hj
      have no : ¬j / width < 24 := fun h =>
        (Nat.not_lt_of_ge hj) ((Nat.div_lt_iff_lt_mul widthPos).mp h)
      simp [tile, bitOfWindows widthPos, no]
    have mid : 0 < 24 * width := Nat.mul_pos (by decide) widthPos
    rw [maskByWindowsEq a v, maskByWindows, if_neg hzero]
    change (repeatedMask (24 * width) (24 ^ (row.val - 1)) tile).testBit i = _
    rw [bitOfRepeated tile mid high nrange]
    simp only [tile, bitOfWindows widthPos, show (i % (24 * width)) / width =
      (i / width) % 24 from windowDivision row i, Nat.mod_lt _ (by decide : 0 < 24),
      decide_true, Bool.true_and]
    simp [keep, width, row, parameter, hzero]

-- A set bit inside the stated width is visited by the recursive search.
private theorem memSetLanes {depth mask first index : Nat}
    (within : index < 2 ^ depth) (selected : mask.testBit index = true) :
    first + index ∈ setLanes depth mask first := by
  induction depth generalizing mask first index with
  | zero =>
    have hi : index = 0 := by simpa using within
    subst index
    have nonzero : mask ≠ 0 := by
      intro hz
      simp [hz] at selected
    simp [setLanes, nonzero]
  | succ depth ih =>
    have nonzero : mask ≠ 0 := by
      intro hz
      simp [hz] at selected
    have width : (1 : Nat) <<< depth = 2 ^ depth := by simp [Nat.shiftLeft_eq]
    simp only [setLanes, beq_iff_eq, if_neg nonzero, width, List.mem_append]
    by_cases lower : index < 2 ^ depth
    · apply Or.inl (ih lower ?_)
      simp [lowBits, Nat.shiftLeft_eq, lower, selected]
    · have upper : index - 2 ^ depth < 2 ^ depth := by
        rw [pow_succ] at within
        omega
      have addIndex : 2 ^ depth + (index - 2 ^ depth) = index := by omega
      have bitHigh : (mask >>> (2 ^ depth)).testBit (index - 2 ^ depth) = true := by
        simpa only [Nat.testBit_shiftRight, addIndex] using selected
      have visited := ih (first := first + 2 ^ depth) upper bitHigh
      exact Or.inr (by simpa only [Nat.add_assoc, addIndex] using visited)

private theorem mappedRangeAt (f : Nat → Nat) {n k : Nat} (h : k < n) :
    ((List.range n).toArray.map f)[k]! = f k := by
  have valid : k < ((List.range n).toArray.map f).size := by simpa using h
  rw [getElem!_pos _ _ valid]
  simp

private theorem digitLt (word p : Nat) : digit word p < 4 := by
  unfold digit
  rw [show (word >>> (2 * p)) &&& 3 = (word >>> (2 * p)) % 4 from
    Nat.and_two_pow_sub_one_eq_mod _ 2]
  exact Nat.mod_lt _ (by decide)

private theorem parameterLt (i r : Nat) : parameter i r < 24 := by
  unfold parameter
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

private def addressImage (i a : Nat) : Nat :=
  digit forwardRows[parameter i (a / 4)]! (a % 4)

private theorem computedDigitInjective : ∀ (p : Fin 24) (x y : Fin 4),
    digit forwardRows[p.val]! x.val = digit forwardRows[p.val]! y.val → x = y := by
  decide +kernel

private theorem addressImageInjectiveOnRow (i : Nat) (a b : Fin 16)
    (sameRow : a.val / 4 = b.val / 4) : addressImage i a.val = addressImage i b.val → a = b := by
  intro sameImage
  let p : Fin 24 := ⟨parameter i (a.val / 4), parameterLt _ _⟩
  let x : Fin 4 := ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩
  let y : Fin 4 := ⟨b.val % 4, Nat.mod_lt _ (by decide)⟩
  have h : digit forwardRows[p.val]! x.val = digit forwardRows[p.val]! y.val := by
    simpa only [addressImage, ← sameRow, p, x, y] using sameImage
  have mods : a.val % 4 = b.val % 4 := congrArg Fin.val (computedDigitInjective p x y h)
  apply Fin.ext
  have ha := Nat.mod_add_div a.val 4
  have hb := Nat.mod_add_div b.val 4
  omega

private theorem valueLookup (i : Nat) (a : Fin 16) (v : Fin 4) (bound : i < laneCount) :
    (((List.range 64).toArray.map (fun k => valueMask (k / 4) (k % 4)))[4 * a.val + v.val]!).testBit i =
      (addressImage i a.val == v.val) := by
  have ha := a.isLt
  have hv := v.isLt
  have h : 4 * a.val + v.val < 64 := by omega
  rw [mappedRangeAt _ h]
  have quo : (4 * a.val + v.val) / 4 = a.val := by omega
  have rem : (4 * a.val + v.val) % 4 = v.val := by omega
  rw [quo, rem]
  exact bitOfValueMask a v bound

private theorem excludeCollision : ∀ u v : Fin 4,
    (true ^^ points.any (fun p => (u.val == p) && (v.val == p))) = (u.val != v.val) := by
  decide +kernel

private theorem inequalityMaskCorrect (a b : Fin 16) {i : Nat} (bound : i < laneCount) :
    (inequalityMasks[16 * a.val + b.val]!).testBit i = (addressImage i a.val != addressImage i b.val) := by
  have ha := a.isLt
  have hb := b.isLt
  have h : 16 * a.val + b.val < 256 := by omega
  rw [inequalityMasks, mappedRangeAt _ h]
  have first : (16 * a.val + b.val) / 16 = a.val := by omega
  have second : (16 * a.val + b.val) % 16 = b.val := by omega
  simp only [first, second, beq_iff_eq]
  by_cases sameRow : a.val / 4 = b.val / 4
  · by_cases sameAddr : a.val = b.val
    · simp [sameRow, sameAddr]
    · have diff : addressImage i a.val ≠ addressImage i b.val := fun he =>
        sameAddr (congrArg Fin.val (addressImageInjectiveOnRow i a b sameRow he))
      simp [sameRow, sameAddr, diff, allLanes, lowBitsBit, bound]
  · simp only [if_neg sameRow, Nat.testBit_xor, allLanes, lowBitsBit, bound, decide_true]
    rw [bitOfUnion]
    simp only [Nat.zero_testBit, Bool.false_or]
    let values := (List.range 64).toArray.map (fun k => valueMask (k / 4) (k % 4))
    have flags : (points.any fun p =>
        (values[4 * a.val + p]! &&& values[4 * b.val + p]!).testBit i) =
      (points.any fun p => (addressImage i a.val == p) && (addressImage i b.val == p)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      have each (v : Nat) (hv : v ∈ points) :
          (values[4 * a.val + v]! &&& values[4 * b.val + v]!).testBit i =
            ((addressImage i a.val == v) && (addressImage i b.val == v)) := by
        let p : Fin 4 := ⟨v, by simp [points] at hv; omega⟩
        rw [Nat.testBit_and, valueLookup i a p bound, valueLookup i b p bound]
      constructor
      · rintro ⟨v, hv, ht⟩
        exact ⟨v, hv, (each v hv).symm.trans ht⟩
      · rintro ⟨v, hv, ht⟩
        exact ⟨v, hv, (each v hv).trans ht⟩
    rw [flags]
    exact excludeCollision ⟨addressImage i a.val, digitLt _ _⟩ ⟨addressImage i b.val, digitLt _ _⟩

private theorem addressesLt (z p : Nat) : addresses z p < 16 := by
  have h₁ := digitLt inverseRows[p]! z
  have h₂ := digitLt inverseRows[p]! (digit inverseRows[p]! z)
  unfold addresses
  omega

private theorem bitOfIntersections (indices : List Nat) (mask : Nat → Nat) (base i : Nat)
    (baseSet : base.testBit i = true) (set : ∀ j ∈ indices, (mask j).testBit i = true) :
    (indices.foldl (fun bits j => bits &&& mask j) base).testBit i = true := by
  induction indices generalizing base with
  | nil => exact baseSet
  | cons j rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp only [Nat.testBit_and, baseSet, set j (by simp), Bool.true_and]
    · intro x hx
      exact set x (by simp [hx])

private theorem pairMaskAdmits (p q : Fin 24) {i : Nat} (bound : i < laneCount)
    (distinct : ∀ z ∈ points, addressImage i (addresses z p.val) ≠ addressImage i (addresses z q.val)) :
    (pairMasks[24 * p.val + q.val]!).testBit i = true := by
  have hp := p.isLt
  have hq := q.isLt
  have h : 24 * p.val + q.val < 24 * 24 := by omega
  rw [pairMasks, mappedRangeAt _ h]
  have first : (24 * p.val + q.val) / 24 = p.val := by omega
  have second : (24 * p.val + q.val) % 24 = q.val := by omega
  simp only [first, second]
  apply bitOfIntersections
  · simp [allLanes, lowBitsBit, bound]
  · intro z hz
    let a : Fin 16 := ⟨addresses z p.val, addressesLt _ _⟩
    let b : Fin 16 := ⟨addresses z q.val, addressesLt _ _⟩
    rw [inequalityMaskCorrect a b bound]
    exact bne_iff_ne.mpr (distinct z hz)

private theorem normalizedPairCaptured (a b c d : Fin 24) {i : Nat}
    (bound : i < laneCount) (ab : a < b) (bc : b < c) (cd : c < d)
    (moves : ∀ p ∈ [a, b, c, d], digit forwardRows[p.val]! 0 ≠ 0)
    (distinct : ∀ p ∈ [a, b, c, d], ∀ q ∈ [a, b, c, d], p ≠ q →
      ∀ z ∈ points, addressImage i (addresses z p.val) ≠ addressImage i (addresses z q.val))
    (balance : balancedDirect
      (codes.toArray.map (fun p => points.foldl (fun word z =>
        word ||| (addresses z p <<< (4 * z))) 0)) a.val b.val c.val d.val i = true) :
    a.val + 32 * b.val + 1024 * c.val + 32768 * d.val + 1048576 * i ∈ normalizedInverseChoices := by
  let moving := codes.filter (fun p => digit forwardRows[p]! 0 != 0)
  let compatible := fun p q : Fin 24 => pairMasks[24 * p.val + q.val]!
  have movingAt (p : Fin 24) (hp : p ∈ [a, b, c, d]) : p.val ∈ moving := by
    simp [moving, codes, p.isLt, moves p hp]
  have pairAt (p q : Fin 24) (hp : p ∈ [a, b, c, d]) (hq : q ∈ [a, b, c, d]) (hne : p ≠ q) :
      (compatible p q).testBit i = true :=
    pairMaskAdmits p q bound (distinct p hp q hq hne)
  have abSet := pairAt a b (by simp) (by simp) ab.ne
  have acSet := pairAt a c (by simp) (by simp) (lt_trans ab bc).ne
  have adSet := pairAt a d (by simp) (by simp) (lt_trans ab (lt_trans bc cd)).ne
  have bcSet := pairAt b c (by simp) (by simp) bc.ne
  have bdSet := pairAt b d (by simp) (by simp) (lt_trans bc cd).ne
  have cdSet := pairAt c d (by simp) (by simp) cd.ne
  let abc := compatible a b &&& compatible a c &&& compatible b c
  let all := abc &&& compatible a d &&& compatible b d &&& compatible c d
  have abcSet : abc.testBit i = true := by simp [abc, Nat.testBit_and, abSet, acSet, bcSet]
  have allSet : all.testBit i = true := by simp [all, Nat.testBit_and, abcSet, adSet, bdSet, cdSet]
  have abNZ : compatible a b ≠ 0 := by
    intro h
    simp [h] at abSet
  have abcNZ : abc ≠ 0 := by
    intro h
    simp [h] at abcSet
  have visited : i ∈ setLanes 14 all 0 := by
    have size : i < 2 ^ 14 := lt_of_lt_of_le bound (by decide)
    simpa only [Nat.zero_add] using memSetLanes size allSet
  have next (p q : Fin 24) (mem : q ∈ [a, b, c, d]) (order : p < q) :
      q.val ∈ moving.filter (fun t => p.val < t) := by
    exact List.mem_filter.mpr ⟨movingAt q mem, by simp [show p.val < q.val from order]⟩
  unfold normalizedInverseChoices
  refine List.mem_flatMap.mpr ⟨a.val, movingAt a (by simp), ?_⟩
  refine List.mem_flatMap.mpr ⟨b.val, next a b (by simp) ab, ?_⟩
  simp only [beq_iff_eq, if_neg abNZ]
  refine List.mem_flatMap.mpr ⟨c.val, next b c (by simp) bc, ?_⟩
  simp only [beq_iff_eq, if_neg abcNZ]
  refine List.mem_flatMap.mpr ⟨d.val, next c d (by simp) cd, ?_⟩
  refine List.mem_filterMap.mpr ⟨i, visited, ?_⟩
  simp [balance]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem checkedInverses : normalizedInverseChoices = expectedInverseChoices := by
  decide +kernel

open scoped BigOperators

private abbrev addressWords : Array Nat :=
  codes.toArray.map (fun p => points.foldl (fun word z =>
    word ||| (addresses z p <<< (4 * z))) 0)

private theorem addressWordCorrect : ∀ (p : Fin 24) (t : Point),
    (addressWords[p.val]! >>> (4 * t.val)) &&& 15 = addresses t.val p.val := by
  decide +kernel

private theorem byteBound : ∀ p : Fin 24, forwardRows[p.val]! < 2 ^ 8 := by
  decide +kernel

private theorem shiftedByteBit (x : Nat) (fits : x < 2 ^ 8) (s t : Point) (b : Nat)
    (within : b < 8) :
    (x <<< (8 * t.val)).testBit (8 * s.val + b) = if s = t then x.testBit b else false := by
  by_cases same : s = t
  · subst t
    have after : 8 * s.val ≤ 8 * s.val + b := by omega
    have offset : 8 * s.val + b - 8 * s.val = b := by omega
    simp [Nat.testBit_shiftLeft, after, offset]
  · rw [if_neg same, Nat.testBit_shiftLeft]
    rcases lt_or_gt_of_ne same with earlier | later
    · have order : s.val < t.val := earlier
      have before : ¬8 * t.val ≤ 8 * s.val + b := by omega
      simp [before]
    · have order : t.val < s.val := later
      have after : 8 * t.val ≤ 8 * s.val + b := by omega
      have far : 8 ≤ 8 * s.val + b - 8 * t.val := by omega
      simp only [after, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) far))

private def packFourBytes (row : Point → Nat) : Nat :=
  (row 0 <<< (8 * (0 : Point).val)) ||| (row 1 <<< (8 * (1 : Point).val)) |||
    (row 2 <<< (8 * (2 : Point).val)) ||| (row 3 <<< (8 * (3 : Point).val))

private theorem packFourBytesBit (row : Point → Nat) (fits : ∀ s, row s < 2 ^ 8)
    (s : Point) (b : Nat) (within : b < 8) :
    (packFourBytes row).testBit (8 * s.val + b) = (row s).testBit b := by
  simp only [packFourBytes, Nat.testBit_or]
  rw [shiftedByteBit _ (fits 0) s 0 b within, shiftedByteBit _ (fits 1) s 1 b within,
    shiftedByteBit _ (fits 2) s 2 b within, shiftedByteBit _ (fits 3) s 3 b within]
  fin_cases s <;> simp [Fin.ext_iff]

private theorem digitPackedByte (row : Point → Nat) (fits : ∀ s, row s < 2 ^ 8)
    (s t : Point) : digit (packFourBytes row) (4 * s.val + t.val) = digit (row s) t.val := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [digit, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases inside : b < 2
  · have ht := t.isLt
    have offset : 2 * t.val + b < 8 := by omega
    have split : 2 * (4 * s.val + t.val) + b = 8 * s.val + (2 * t.val + b) := by omega
    rw [split, packFourBytesBit row fits s _ offset]
  · have outside : 2 ≤ b := by omega
    have off : (3 : Nat).testBit b = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) outside))
    simp [off]

private noncomputable abbrev inverseIndex (rows : PointTranslations) : Nat :=
  encodeInverses (fun s => codeOf (rows.R s).symm)

private theorem inverseRowsPacked (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (s t : Point) :
    digit (packedInverseRows (inverseIndex rows)) (4 * s.val + t.val) = ((rows.R s).symm t).val := by
  let i := inverseIndex rows
  let bytes : Point → Nat := fun r => forwardRows[parameter i r.val]!
  have fits (r : Point) : bytes r < 2 ^ 8 := byteBound ⟨parameter i r.val, parameterLt _ _⟩
  have packed : packedInverseRows i = packFourBytes bytes := by
    simp only [packedInverseRows, packFourBytes, bytes]
    change forwardRows[0]! ||| (forwardRows[parameter i 1]! <<< 8) |||
        (forwardRows[parameter i 2]! <<< 16) ||| (forwardRows[parameter i 3]! <<< 24) =
      (forwardRows[0]! <<< 0) ||| (forwardRows[parameter i 1]! <<< 8) |||
        (forwardRows[parameter i 2]! <<< 16) ||| (forwardRows[parameter i 3]! <<< 24)
    rw [Nat.shiftLeft_zero]
  change digit (packedInverseRows i) (4 * s.val + t.val) = _
  rw [packed, digitPackedByte bytes fits]
  change digit forwardRows[parameter i s.val]! t.val = _
  rw [inverseParameter (fun r => codeOf (rows.R r).symm) first s, forwardDigit]

private noncomputable abbrev codeAddress (rows : PointTranslations) (u t : Point) : Nat :=
  (addressWords[(codeOf (rows.P u)).val]! >>> (4 * t.val)) &&& 15

private theorem packedQ (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (u t : Point) :
    digit (packedInverseRows (inverseIndex rows)) (codeAddress rows u t) = (rows.Q t u).val := by
  unfold codeAddress
  rw [addressWordCorrect, addressByCode, inverseRowsPacked rows first]
  exact congrArg (fun p : Point => p.val) (qFormula rows u t).symm

private theorem packedCount : ∀ (x₀ x₁ x₂ x₃ v : Point),
    (((1 <<< (3 * x₀.val)) + (1 <<< (3 * x₁.val)) +
      (1 <<< (3 * x₂.val)) + (1 <<< (3 * x₃.val))) >>> (3 * v.val)) &&& 7 =
    (if x₀ = v then 1 else 0) + (if x₁ = v then 1 else 0) +
      (if x₂ = v then 1 else 0) + (if x₃ = v then 1 else 0) := by
  decide +kernel

private noncomputable abbrev packedColumnCount (rows : PointTranslations) (u t : Point) : Nat :=
  let word := packedInverseRows (inverseIndex rows)
  (columnCounts word t.val >>> (3 * digit word (codeAddress rows u t))) &&& 7

private theorem columnCountUnpacked (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (u t : Point) : packedColumnCount rows u t =
      ∑ s : Point, if (rows.R s).symm t = rows.Q t u then 1 else 0 := by
  let word := packedInverseRows (inverseIndex rows)
  have h₀ : digit word t.val = ((rows.R 0).symm t).val := by
    simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add] using inverseRowsPacked rows first 0 t
  have h₁ : digit word (4 + t.val) = ((rows.R 1).symm t).val := inverseRowsPacked rows first 1 t
  have h₂ : digit word (8 + t.val) = ((rows.R 2).symm t).val := inverseRowsPacked rows first 2 t
  have h₃ : digit word (12 + t.val) = ((rows.R 3).symm t).val := inverseRowsPacked rows first 3 t
  change (columnCounts word t.val >>> (3 * digit word (codeAddress rows u t))) &&& 7 = _
  rw [show digit word (codeAddress rows u t) = (rows.Q t u).val from packedQ rows first u t,
    columnCounts, h₀, h₁, h₂, h₃, Fin.sum_univ_four]
  exact packedCount ((rows.R 0).symm t) ((rows.R 1).symm t) ((rows.R 2).symm t)
    ((rows.R 3).symm t) (rows.Q t u)

private theorem balanceExpanded (rows : PointTranslations) (u : Point) :
    (∑ t : Point, ∑ s : Point, if (rows.R s).symm t = rows.Q t u then 1 else 0) = 4 := by
  let pairs : BalancedPairs rows u ≃ (Σ t : Point, {s : Point // (rows.R s).symm t = rows.Q t u}) :=
    { toFun := fun x => ⟨x.val.2, ⟨x.val.1, x.property⟩⟩
      invFun := fun x => ⟨(x.2.val, x.1), x.2.property⟩
      left_inv := by rintro ⟨⟨s, t⟩, h⟩; rfl
      right_inv := by rintro ⟨t, ⟨s, h⟩⟩; rfl }
  have counts := Fintype.card_congr pairs
  rw [balancedPairsCard, Fintype.card_sigma] at counts
  calc
    _ = ∑ t : Point, Fintype.card {s : Point // (rows.R s).symm t = rows.Q t u} := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.card_subtype, Finset.card_filter]
    _ = 4 := counts.symm

private noncomputable abbrev pCode (rows : PointTranslations) (u : Point) : Fin 24 := codeOf (rows.P u)

private theorem balancedNormalized (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0) :
    balancedDirect addressWords (pCode rows 0).val (pCode rows 1).val
      (pCode rows 2).val (pCode rows 3).val (inverseIndex rows) = true := by
  let pass := fun u : Point =>
    (packedColumnCount rows u 0 + packedColumnCount rows u 1 +
      packedColumnCount rows u 2 + packedColumnCount rows u 3) == 4
  have all (u : Point) : pass u = true := by
    change (_ == 4) = true
    apply beq_iff_eq.mpr
    have expanded := balanceExpanded rows u
    rw [Fin.sum_univ_four] at expanded
    change packedColumnCount rows u 0 + packedColumnCount rows u 1 +
      packedColumnCount rows u 2 + packedColumnCount rows u 3 = 4
    simp only [columnCountUnpacked rows first]
    exact expanded
  change (pass 0 && pass 1 && pass 2 && pass 3) = true
  simp only [all, Bool.true_and]

private noncomputable abbrev pWord (rows : PointTranslations) : Nat :=
  (pCode rows 0).val + 32 * (pCode rows 1).val +
    1024 * (pCode rows 2).val + 32768 * (pCode rows 3).val

private theorem normalizedInversesInCertificate (rows : PointTranslations)
    (increasing : StrictMono (pCode rows)) (moves : ∀ u, rows.P u 0 ≠ 0)
    (first : codeOf (rows.R 0).symm = 0) :
    pWord rows + 1048576 * inverseIndex rows ∈ expectedInverseChoices := by
  rw [← checkedInverses]
  have findCode {p : Fin 24} (hp : p ∈ [pCode rows 0, pCode rows 1, pCode rows 2, pCode rows 3]) :
      ∃ u : Point, p = pCode rows u := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  apply normalizedPairCaptured _ _ _ _ (inversesInRange _) (increasing (by decide : (0 : Point) < 1))
    (increasing (by decide : (1 : Point) < 2)) (increasing (by decide : (2 : Point) < 3))
  · intro p hp
    obtain ⟨u, rfl⟩ := findCode hp
    exact movedZeroByCode (rows.P u) (moves u)
  · intro p hp q hq different z hz
    obtain ⟨u, rfl⟩ := findCode hp
    obtain ⟨v, rfl⟩ := findCode hq
    have neq : u ≠ v := fun same => different (congrArg (pCode rows) same)
    let t : Point := ⟨z, by simp [points] at hz; omega⟩
    exact distinctNumericQ rows first u v t neq
  · exact balancedNormalized rows first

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

private def rowPreimage (word value : Nat) : Nat :=
  if digit word 0 == value then 0
  else if digit word 1 == value then 1
  else if digit word 2 == value then 2
  else 3

private def rowValue (i : Nat) (address : Nat) : Nat :=
  digit forwardRows[parameter i (address / 4)]! (address % 4)

private def qRows (p : Array Nat) (i : Nat) : Array Nat :=
  points.toArray.map (fun z => points.foldl (fun word a =>
    word ||| (rowValue i (addresses z p[a]!) <<< (2 * a))) 0)

private def uRows (q : Array Nat) (i : Nat) : Array Nat :=
  points.toArray.map (fun s => points.foldl (fun word t =>
    let image := rowPreimage q[t]! (rowValue i (4 * s + t))
    word ||| (image <<< (2 * t))) 0)

private def expectedThirdOutputs : List (Nat × Nat × Nat × Nat) := [
  (770311, 0, 4289089800, 13),
  (770311, 532192, 3559099770, 1),
  (770407, 0, 4155134220, 13),
  (770407, 253440, 3261348255, 1),
  (770439, 0, 4288829700, 13),
  (770439, 253440, 3396088215, 1),
  (770535, 0, 4221719820, 13),
  (770535, 532192, 3492252030, 1),
  (773639, 0, 3484054800, 13),
  (773639, 532192, 3829104990, 1),
  (774663, 0, 3485095200, 13),
  (774663, 253440, 3527949735, 1)]

private def expectedAdmissibleSystems : List (Nat × Nat × Nat) := [
  (770311, 532192, 3559099770),
  (770407, 253440, 3261348255),
  (770439, 253440, 3396088215),
  (770535, 532192, 3492252030),
  (773639, 532192, 3829104990),
  (774663, 253440, 3527949735)]

-- A column records the values of E_c(s) over c, as one bit in each
-- of four disjoint blocks. Two columns are compatible exactly when
-- their entries differ in every row c.
private def eColumnMask (uRow inverseD : Nat) : Nat :=
  points.foldl (fun mask c =>
    let a := digit uRow (digit inverseRows[inverseD]! c)
    mask ||| (1 <<< (4 * c + a))) 0

private def pointPairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def admitsThirdIdentity (q d : Array Nat) (i : Nat) : Bool :=
  points.all (fun f =>
    let arguments := points.toArray.map (fun s =>
      let inverseI := inverseRows[parameter i s]!
      let inverseImage := digit inverseI f
      digit forwardRows[d[inverseImage]!]! s)
    let images := points.toArray.map (fun s => rowPreimage q[s]! f)
    pointPairs.all (fun (s, t) =>
      (arguments[s]! == arguments[t]!) == (images[s]! == images[t]!)))

private def wRows (p eColumns : Array Nat) : Array Nat :=
  points.toArray.map (fun c => points.foldl (fun word a =>
    let bit := 1 <<< (4 * c + a)
    let preimage := if eColumns[0]! &&& bit != 0 then 0
      else if eColumns[1]! &&& bit != 0 then 1
      else if eColumns[2]! &&& bit != 0 then 2
      else 3
    let image := digit inverseRows[p[a]!]! preimage
    word ||| (image <<< (2 * a))) 0)

private def traceAtNeighbor (w d : Array Nat) : Nat :=
  points.foldl (fun count s =>
    let col := digit forwardRows[d[s]!]! s
    count + (points.filter (fun a => digit w[col]! a == s)).length) 0

private abbrev ThirdOutput := Nat × Nat × Nat × Nat

private def diagonalChoices (choice : Nat) : List ThirdOutput :=
  let pWord := choice % 1048576
  let i := choice / 1048576
  let p := points.toArray.map (fun a => (pWord >>> (5 * a)) &&& 31)
  let q := qRows p i
  let u := uRows q i
  let e0 := eColumnMask u[0]! 0
  let options := fun s => codes.map (fun e => (e, eColumnMask u[s]! e))
  let options1 := options 1
  let options2 := options 2
  let options3 := options 3
  options1.flatMap (fun (d1, e1) =>
    if e0 &&& e1 != 0 then [] else
    let e01 := e0 ||| e1
    options2.flatMap (fun (d2, e2) =>
      if e01 &&& e2 != 0 then [] else
      let e012 := e01 ||| e2
      options3.filterMap (fun (d3, e3) =>
        if e012 &&& e3 != 0 then none else
        let d := #[0, d1, d2, d3]
        if admitsThirdIdentity q d i then
          let w := wRows p #[e0, e1, e2, e3]
          let dWord := 32 * d1 + 1024 * d2 + 32768 * d3
          let wWord := points.foldl (fun word c => word ||| (w[c]! <<< (8 * c))) 0
          some (pWord, dWord, wWord, traceAtNeighbor w d)
        else none)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem checkedDiagonals :
    expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs := by
  decide +kernel

private def neighborChoices (entries : List ThirdOutput) : List (Nat × Nat × Nat) :=
  entries.filterMap (fun (p, d, w, trace) =>
    if trace ≤ 4 then some (p, d, w) else none)

private theorem checkedNeighborChoices :
    neighborChoices (expectedInverseChoices.flatMap diagonalChoices) =
      expectedAdmissibleSystems := by
  rw [checkedDiagonals]
  decide +kernel

private theorem mappedPointsAt (f : Nat → Nat) (t : Point) :
    (points.toArray.map f)[t.val]! = f t.val := by
  rw [show points = List.range 4 by decide +kernel]
  exact mappedRangeAt f t.isLt

private def rowWord (f : Point → Point) : Nat :=
  (f 0).val ||| ((f 1).val <<< 2) ||| ((f 2).val <<< 4) ||| ((f 3).val <<< 6)

private theorem readRowWordFields : ∀ (a b c d t : Point),
    digit (a.val ||| (b.val <<< 2) ||| (c.val <<< 4) ||| (d.val <<< 6)) t.val =
      (if t = 0 then a else if t = 1 then b else if t = 2 then c else d).val := by
  decide +kernel

private theorem readRowWord (f : Point → Point) (t : Point) :
    digit (rowWord f) t.val = (f t).val := by
  have read := readRowWordFields (f 0) (f 1) (f 2) (f 3) t
  fin_cases t <;> simpa [rowWord, Fin.ext_iff] using read

private theorem preimageOfRowWord (f : Equiv.Perm Point) (v : Point) :
    rowPreimage (rowWord f) v.val = (f.symm v).val := by
  generalize preimage : f.symm v = u
  have image : f u = v := by rw [← preimage, Equiv.apply_symm_apply]
  have matchAt (t : Point) : digit (rowWord f) t.val = v.val ↔ t = u := by
    rw [readRowWord]
    constructor
    · intro eq
      exact f.injective ((Fin.ext eq).trans image.symm)
    · rintro rfl
      rw [image]
  have h₀ : digit (rowWord f) 0 = v.val ↔ (0 : Point) = u := matchAt 0
  have h₁ : digit (rowWord f) 1 = v.val ↔ (1 : Point) = u := matchAt 1
  have h₂ : digit (rowWord f) 2 = v.val ↔ (2 : Point) = u := matchAt 2
  simp only [rowPreimage, beq_iff_eq, h₀, h₁, h₂]
  fin_cases u <;> simp [Fin.ext_iff]

private theorem rowWordFromFold (f : Nat → Nat) (g : Point → Point)
    (value : ∀ t : Point, f t.val = (g t).val) :
    points.foldl (fun w t => w ||| (f t <<< (2 * t))) 0 = rowWord g := by
  have h₀ : f 0 = (g 0).val := value 0
  have h₁ : f 1 = (g 1).val := value 1
  have h₂ : f 2 = (g 2).val := value 2
  have h₃ : f 3 = (g 3).val := value 3
  simp [points, rowWord, h₀, h₁, h₂, h₃]

private def codeWord (c : Point → Fin 24) : Nat :=
  (c 0).val + 32 * (c 1).val + 1024 * (c 2).val + 32768 * (c 3).val

private theorem codeWordLt (c : Point → Fin 24) : codeWord c < 1048576 := by
  have h₀ := (c 0).isLt
  have h₁ := (c 1).isLt
  have h₂ := (c 2).isLt
  have h₃ := (c 3).isLt
  unfold codeWord
  omega

private theorem splitChoice (c : Point → Fin 24) (i : Nat) :
    (codeWord c + 1048576 * i) % 1048576 = codeWord c ∧
    (codeWord c + 1048576 * i) / 1048576 = i := by
  have small := codeWordLt c
  constructor <;> omega

private theorem codeWordAt (c : Point → Fin 24) (t : Point) :
    ((codeWord c >>> (5 * t.val)) &&& 31) = (c t).val := by
  have h₀ := (c 0).isLt
  have h₁ := (c 1).isLt
  have h₂ := (c 2).isLt
  have h₃ := (c 3).isLt
  rw [show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  fin_cases t <;> norm_num [codeWord] <;> omega

private noncomputable abbrev pValues (rows : PointTranslations) : Array Nat :=
  points.toArray.map (fun t => (pWord rows >>> (5 * t)) &&& 31)

private theorem pValuesAt (rows : PointTranslations) (t : Point) :
    (pValues rows)[t.val]! = (pCode rows t).val := by
  rw [pValues, mappedPointsAt]
  exact codeWordAt (pCode rows) t

private theorem qRowsSemantics (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (z : Point) : (qRows (pValues rows) (inverseIndex rows))[z.val]! = rowWord (rows.Q z) := by
  rw [qRows, mappedPointsAt]
  apply rowWordFromFold
  intro a
  rw [pValuesAt]
  exact firstLawByDigits rows first a z

private theorem rowValueByInverse (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (s t : Point) : rowValue (inverseIndex rows) (4 * s.val + t.val) = ((rows.R s).symm t).val := by
  have tsmall := t.isLt
  have quotient : (4 * s.val + t.val) / 4 = s.val := by omega
  have remainder : (4 * s.val + t.val) % 4 = t.val := by omega
  rw [rowValue, quotient, remainder, inverseParameter (fun r => codeOf (rows.R r).symm) first s,
    forwardDigit]

private abbrev uValue (rows : PointTranslations) (s t : Point) : Point :=
  (rows.Q t).symm ((rows.R s).symm t)

private theorem uRowsSemantics (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (s : Point) :
    (uRows (qRows (pValues rows) (inverseIndex rows)) (inverseIndex rows))[s.val]! =
      rowWord (uValue rows s) := by
  rw [uRows, mappedPointsAt]
  apply rowWordFromFold
  intro t
  rw [qRowsSemantics rows first, rowValueByInverse rows first, preimageOfRowWord]

private theorem pointMember (p : Point) : p.val ∈ points := by
  rw [show points = List.range 4 by decide +kernel]
  exact List.mem_range.mpr p.isLt

private theorem pointIndex {p : Nat} (member : p ∈ points) : p < 4 := by
  rw [show points = List.range 4 by decide +kernel] at member
  exact List.mem_range.mp member

private noncomputable abbrev dCode (rows : PointTranslations) (s : Point) : Fin 24 := codeOf (rows.D s)

private noncomputable def dValues (rows : PointTranslations) : Array Nat :=
  #[(dCode rows 0).val, (dCode rows 1).val, (dCode rows 2).val, (dCode rows 3).val]

private theorem dValuesAt (rows : PointTranslations) (s : Point) :
    (dValues rows)[s.val]! = (dCode rows s).val := by
  fin_cases s <;> rfl

private noncomputable abbrev qWords (rows : PointTranslations) : Array Nat :=
  qRows (pValues rows) (inverseIndex rows)

private noncomputable abbrev uWords (rows : PointTranslations) : Array Nat :=
  uRows (qWords rows) (inverseIndex rows)

private def columnValue (word d c : Nat) : Nat := digit word (digit inverseRows[d]! c)

private theorem maskSetAt (word d i : Nat) : (eColumnMask word d).testBit i = true ↔
    ∃ c : Point, 4 * c.val + columnValue word d c.val = i := by
  rw [eColumnMask, bitOfUnion]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, equality⟩
    exact ⟨⟨c, pointIndex hc⟩, by simpa only [columnValue, eq_comm] using equality⟩
  · rintro ⟨c, equality⟩
    exact ⟨c.val, pointMember c, by simpa only [columnValue, eq_comm] using equality⟩

private theorem maskAtField (word d : Nat) (c a : Point) :
    (eColumnMask word d).testBit (4 * c.val + a.val) = (columnValue word d c.val == a.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [maskSetAt, beq_iff_eq]
  constructor
  · rintro ⟨k, hit⟩
    have within : columnValue word d k.val < 4 := digitLt _ _
    have small := a.isLt
    have same : k = c := Fin.ext (by omega)
    subst k
    omega
  · intro valueEq
    exact ⟨c, by rw [valueEq]⟩

private noncomputable abbrev realColumnMask (rows : PointTranslations) (s : Point) : Nat :=
  eColumnMask (uWords rows)[s.val]! (dCode rows s).val

private theorem columnMaskAt (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (s c a : Point) : (realColumnMask rows s).testBit (4 * c.val + a.val) =
      decide (rows.E c s = a) := by
  rw [realColumnMask, maskAtField, columnValue, uRowsSemantics rows first,
    inverseDigit, readRowWord]
  change (((uValue rows s ((rows.D s).symm c)).val == a.val)) = decide (rows.E c s = a)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq,
    show uValue rows s ((rows.D s).symm c) = rows.E c s from (eFormula rows s c).symm,
    Fin.ext_iff]

private theorem disjointColumns (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (s t : Point) (distinct : s ≠ t) : realColumnMask rows s &&& realColumnMask rows t = 0 := by
  apply Nat.eq_of_testBit_eq
  intro index
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hs : (realColumnMask rows s).testBit index with
  | false => simp only [Bool.false_and]
  | true =>
    simp only [Bool.true_and]
    obtain ⟨c, hit⟩ := (maskSetAt _ _ _).mp hs
    let a : Point := ⟨columnValue (uWords rows)[s.val]! (dCode rows s).val c.val, digitLt _ _⟩
    change 4 * c.val + a.val = index at hit
    rw [← hit, columnMaskAt rows first] at hs
    have source : rows.E c s = a := of_decide_eq_true hs
    have other : rows.E c t ≠ a := fun ht => distinct ((rows.E c).injective (source.trans ht.symm))
    rw [← hit, columnMaskAt rows first]
    simp [other]

private noncomputable abbrev thirdArg (rows : PointTranslations) (s f : Point) : Nat :=
  let inverseI := inverseRows[parameter (inverseIndex rows) s.val]!
  let z := digit inverseI f.val
  digit forwardRows[(dValues rows)[z]!]! s.val

private theorem thirdArgAt (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (s f : Point) : thirdArg rows s f = (rows.D (rows.R s f) s).val := by
  dsimp only [thirdArg]
  rw [inverseParameter (fun r => codeOf (rows.R r).symm) first s, inverseDigit,
    dValuesAt, forwardDigit] <;> rfl

private theorem pointPairBound {s t : Nat} (pair : (s, t) ∈ pointPairs) : s < 4 ∧ t < 4 := by
  simp only [pointPairs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    Prod.mk.injEq] at pair
  omega

private theorem thirdIdentityPasses (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0) :
    admitsThirdIdentity (qWords rows) (dValues rows) (inverseIndex rows) = true := by
  unfold admitsThirdIdentity
  apply List.all_eq_true.mpr
  intro value member
  let f : Point := ⟨value, pointIndex member⟩
  have args (s : Point) : (points.toArray.map (fun v =>
      let inverseI := inverseRows[parameter (inverseIndex rows) v]!
      let z := digit inverseI value
      digit forwardRows[(dValues rows)[z]!]! v))[s.val]! = (rows.D (rows.R s f) s).val := by
    rw [mappedPointsAt]
    exact thirdArgAt rows first s f
  have values (s : Point) :
      (points.toArray.map (fun v => rowPreimage (qWords rows)[v]! value))[s.val]! =
        ((rows.Q s).symm f).val := by
    rw [mappedPointsAt, qRowsSemantics rows first]
    exact preimageOfRowWord (rows.Q s) f
  apply List.all_eq_true.mpr
  rintro ⟨left, right⟩ pair
  have within := pointPairBound pair
  let s : Point := ⟨left, within.1⟩
  let t : Point := ⟨right, within.2⟩
  dsimp only
  rw [args s, args t, values s, values t]
  apply beq_iff_eq.mpr
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro same
    have eq : rows.D (rows.R s f) s = rows.D (rows.R t f) t := Fin.ext same
    exact congrArg (fun a : Point => a.val) ((tFormula rows s f).symm.trans
      ((congrArg (rows.T f) eq).trans (tFormula rows t f)))
  · intro same
    apply congrArg (fun a : Point => a.val)
    apply (rows.T f).injective
    rw [tFormula rows s f, tFormula rows t f]
    exact Fin.ext same

private theorem singletonMaskZero (mask index : Nat) :
    mask &&& (1 <<< index) = 0 ↔ mask.testBit index = false := by
  constructor
  · intro zero
    have bit := congrArg (fun w : Nat => w.testBit index) zero
    simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using bit
  · intro clear
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : j = index
    · subst j
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, clear]
    · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, same, Ne.symm same]

private noncomputable def columnMasks (rows : PointTranslations) : Array Nat :=
  #[realColumnMask rows 0, realColumnMask rows 1, realColumnMask rows 2, realColumnMask rows 3]

private theorem columnMasksAt (rows : PointTranslations) (s : Point) :
    (columnMasks rows)[s.val]! = realColumnMask rows s := by
  fin_cases s <;> rfl

private theorem maskMatchesPreimage (rows : PointTranslations)
    (first : codeOf (rows.R 0).symm = 0) (c a s : Point) :
    (((columnMasks rows)[s.val]! &&& (1 <<< (4 * c.val + a.val))) != 0) =
      decide ((rows.E c).symm a = s) := by
  apply Bool.eq_iff_iff.mpr
  rw [columnMasksAt, bne_iff_ne, singletonMaskZero, columnMaskAt rows first]
  simp only [decide_eq_false_iff_not, not_not, decide_eq_true_eq]
  constructor
  · intro eq
    apply (rows.E c).injective
    simp [eq]
  · intro eq
    rw [← eq, Equiv.apply_symm_apply]

private theorem preimageIndex : ∀ s : Point,
    (if decide (s = 0) then 0 else if decide (s = 1) then 1 else if decide (s = 2) then 2 else 3)
      = s.val := by
  decide +kernel

private noncomputable abbrev maskedPreimage (rows : PointTranslations) (c a : Point) : Nat :=
  let bit := 1 <<< (4 * c.val + a.val)
  let masks := columnMasks rows
  if masks[0]! &&& bit != 0 then 0
  else if masks[1]! &&& bit != 0 then 1
  else if masks[2]! &&& bit != 0 then 2
  else 3

private theorem maskedPreimageAt (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (c a : Point) : maskedPreimage rows c a = ((rows.E c).symm a).val := by
  have h₀ := maskMatchesPreimage rows first c a 0
  have h₁ := maskMatchesPreimage rows first c a 1
  have h₂ := maskMatchesPreimage rows first c a 2
  dsimp only [maskedPreimage]
  rw [h₀, h₁, h₂] <;> exact preimageIndex _

private noncomputable abbrev wWords (rows : PointTranslations) : Array Nat :=
  wRows (pValues rows) (columnMasks rows)

private theorem wRowsSemantics (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (c : Point) : (wWords rows)[c.val]! = rowWord (wValue rows c) := by
  rw [wWords, wRows, mappedPointsAt]
  apply rowWordFromFold
  intro a
  change digit inverseRows[(pValues rows)[a.val]!]! (maskedPreimage rows c a) = _
  rw [pValuesAt, maskedPreimageAt rows first, inverseDigit] <;> rfl

private def wWord (rows : PointTranslations) : Nat :=
  packFourBytes (fun c => rowWord (wValue rows c))

private theorem wWordComputed (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0) :
    points.foldl (fun word c => word ||| ((wWords rows)[c]! <<< (8 * c))) 0 = wWord rows := by
  have h₀ : (wWords rows)[0]! = rowWord (wValue rows 0) := wRowsSemantics rows first 0
  have h₁ : (wWords rows)[1]! = rowWord (wValue rows 1) := wRowsSemantics rows first 1
  have h₂ : (wWords rows)[2]! = rowWord (wValue rows 2) := wRowsSemantics rows first 2
  have h₃ : (wWords rows)[3]! = rowWord (wValue rows 3) := wRowsSemantics rows first 3
  simp [points, wWord, packFourBytes, h₀, h₁, h₂, h₃]

private theorem pointsSum (f : Nat → Nat) :
    points.foldl (fun sum s => sum + f s) 0 = ∑ s : Point, f s.val := by
  simp [points, Fin.sum_univ_four]

private theorem pointsCount (p : Nat → Bool) :
    (points.filter p).length = ∑ a : Point, if p a.val = true then 1 else 0 := by
  cases h₀ : p 0 <;> cases h₁ : p 1 <;> cases h₂ : p 2 <;> cases h₃ : p 3 <;>
    simp [points, Fin.sum_univ_four, h₀, h₁, h₂, h₃]

private theorem traceComputed (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0) :
    traceAtNeighbor (wWords rows) (dValues rows) = Fintype.card (TracePairs rows) := by
  let pairs : TracePairs rows ≃ (Σ s : Point, {a : Point // wValue rows (rows.D s s) a = s}) :=
    { toFun := fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := by rintro ⟨⟨s, a⟩, h⟩; rfl
      right_inv := by rintro ⟨s, ⟨a, h⟩⟩; rfl }
  have counts := Fintype.card_congr pairs
  rw [Fintype.card_sigma] at counts
  rw [traceAtNeighbor, pointsSum, counts]
  apply Finset.sum_congr rfl
  intro s _
  rw [dValuesAt, forwardDigit, wRowsSemantics rows first, pointsCount,
    Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [readRowWord, beq_iff_eq, Fin.ext_iff]

private theorem disjointUnion (x y z : Nat) (hx : x &&& z = 0) (hy : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ax := congrArg (fun w : Nat => w.testBit i) hx
  have ay := congrArg (fun w : Nat => w.testBit i) hy
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit] at ax ay ⊢
  cases hz : z.testBit i <;> simp_all

private theorem normalizedDiagonalsCovered (rows : PointTranslations)
    (firstR : codeOf (rows.R 0).symm = 0) (firstD : codeOf (rows.D 0) = 0)
    (key : pWord rows + 1048576 * inverseIndex rows ∈ expectedInverseChoices) :
    (pWord rows, codeWord (dCode rows), wWord rows, Fintype.card (TracePairs rows)) ∈
      expectedThirdOutputs := by
  rw [← checkedDiagonals]
  refine List.mem_flatMap.mpr ⟨_, key, ?_⟩
  have halves := splitChoice (pCode rows) (inverseIndex rows)
  have low : (pWord rows + 1048576 * inverseIndex rows) % 1048576 = pWord rows := halves.1
  have high : (pWord rows + 1048576 * inverseIndex rows) / 1048576 = inverseIndex rows := halves.2
  have maskZero : eColumnMask (uWords rows)[0]! 0 = realColumnMask rows 0 := by
    change _ = eColumnMask (uWords rows)[0]! (codeOf (rows.D 0)).val
    rw [firstD]
  have optionAt (s : Point) : ((dCode rows s).val, realColumnMask rows s) ∈
      codes.map (fun d => (d, eColumnMask (uWords rows)[s.val]! d)) :=
    List.mem_map.mpr ⟨_, List.mem_range.mpr (dCode rows s).isLt, rfl⟩
  have sep01 := disjointColumns rows firstR 0 1 (by decide)
  have sep02 := disjointColumns rows firstR 0 2 (by decide)
  have sep12 := disjointColumns rows firstR 1 2 (by decide)
  have sep03 := disjointColumns rows firstR 0 3 (by decide)
  have sep13 := disjointColumns rows firstR 1 3 (by decide)
  have sep23 := disjointColumns rows firstR 2 3 (by decide)
  have sep012 := disjointUnion _ _ _ sep02 sep12
  have sep0123 := disjointUnion _ _ _ (disjointUnion _ _ _ sep03 sep13) sep23
  have diagonalRows : (#[0, (dCode rows 1).val, (dCode rows 2).val, (dCode rows 3).val] : Array Nat) =
      dValues rows := by
    simp [dValues, dCode, firstD]
  have maskRows : (#[realColumnMask rows 0, realColumnMask rows 1,
      realColumnMask rows 2, realColumnMask rows 3] : Array Nat) = columnMasks rows := rfl
  have encodedD : 32 * (dCode rows 1).val + 1024 * (dCode rows 2).val +
      32768 * (dCode rows 3).val = codeWord (dCode rows) := by
    simp [codeWord, dCode, firstD]
  simp only [diagonalChoices, low, high]
  refine List.mem_flatMap.mpr ⟨_, optionAt 1, ?_⟩
  simp [maskZero, sep01]
  refine List.mem_flatMap.mpr ⟨_, optionAt 2, ?_⟩
  simp [sep012]
  refine List.mem_filterMap.mpr ⟨_, optionAt 3, ?_⟩
  simp [sep0123, diagonalRows, maskRows, thirdIdentityPasses rows firstR, encodedD,
    wWordComputed rows firstR, traceComputed rows firstR]

private theorem normalizedSurvivor (rows : PointTranslations)
    (ordered : StrictMono (pCode rows)) (moves : ∀ u, rows.P u 0 ≠ 0)
    (firstR : codeOf (rows.R 0).symm = 0) (firstD : codeOf (rows.D 0) = 0)
    (unique : UniqueFixer rows) :
    (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems ∧
    Fintype.card (TracePairs rows) = 1 := by
  have member := normalizedDiagonalsCovered rows firstR firstD
    (normalizedInversesInCertificate rows ordered moves firstR)
  have bound := tracePairsCard rows unique
  constructor
  · rw [← checkedNeighborChoices, checkedDiagonals]
    unfold neighborChoices
    exact List.mem_filterMap.mpr ⟨_, member, by simp [bound]⟩
  · simp only [expectedThirdOutputs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at member
    omega

private theorem classifiedFailure {G : Type} [Magma G] [Finite G]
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
      let rows := labelRows (translations h r hc hq b) lab
      (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems ∧
        ∃ y : Fibre r j, y.val ≠ ((y.val ◇ y.val) ◇ y.val) ◇ y.val := by
  dsimp only
  obtain ⟨lab, _, ordered, moves, firstR, firstD⟩ := labelsAtFailure h r hc hq four b bad
  let rows := labelRows (translations h r hc hq b) lab
  have unique : UniqueFixer rows := labelledUnique _ lab (uniqueMagmaFixer h r hc hq b)
  have check := normalizedSurvivor rows ordered moves firstR firstD unique
  refine ⟨lab, check.1, traceForcesNeighborFailure h r hc hq b lab ?_⟩
  change Fintype.card (TracePairs rows) < 4
  rw [check.2]
  decide

private def permAtWord (word : Nat) (u : Point) : Equiv.Perm Point :=
  let c := ((word >>> (5 * u.val)) &&& 31) % 24
  decodePerm ⟨c, Nat.mod_lt _ (by decide)⟩

private theorem permWordMatches (rows : PointTranslations) : permAtWord (pWord rows) = rows.P := by
  funext u
  have field : ((pWord rows >>> (5 * u.val)) &&& 31) = (pCode rows u).val := codeWordAt (pCode rows) u
  have decoded : (⟨((pWord rows >>> (5 * u.val)) &&& 31) % 24,
      Nat.mod_lt _ (by decide)⟩ : Fin 24) = pCode rows u := by
    apply Fin.ext
    exact (congrArg (fun n : Nat => n % 24) field).trans (Nat.mod_eq_of_lt (pCode rows u).isLt)
  unfold permAtWord
  rw [decoded, decodeCodeOf]

private abbrev finiteHits (p : Point → Equiv.Perm Point) (x y : Point) : Nat :=
  Fintype.card {u : Point // p u x = y}

private abbrev finiteSingletonProfile (p : Point → Equiv.Perm Point) : Prop :=
  (∀ x : Point, 2 ≤ Fintype.card {y : Point // finiteHits p x y = 1}) ∧
    Fintype.card {xy : Point × Point // finiteHits p xy.1 xy.2 = 1} = 10

private theorem finiteProfileIff (p : Point → Equiv.Perm Point) :
    finiteSingletonProfile p ↔ SingletonProfile p := by
  simp only [finiteSingletonProfile, SingletonProfile, hitCount, Nat.card_eq_fintype_card]

private theorem checkedSingletonProfiles :
    expectedAdmissibleSystems.all (fun sys => decide (finiteSingletonProfile (permAtWord sys.1))) = true := by
  decide +kernel

private theorem profileFromSurvivor (rows : PointTranslations) (d w : Nat)
    (member : (pWord rows, d, w) ∈ expectedAdmissibleSystems) : SingletonProfile rows.P := by
  have checked := List.all_eq_true.mp checkedSingletonProfiles _ member
  have profile := (finiteProfileIff _).mp (of_decide_eq_true checked)
  simpa only [permWordMatches rows] using profile

private theorem labelPProfile {B C A F J K L : Type} (rows : TranslationData B C A F J K L)
    (lab : Labelling B C A F J K L) :
    SingletonProfile (labelRows rows lab).P ↔ SingletonProfile rows.P := by
  symm
  apply singletonProfilePreserved rows.P (labelRows rows lab).P lab.a lab.b
  intro x u
  simp only [labelRows, mapRow, Equiv.trans_apply, Equiv.symm_apply_apply]

private theorem labelNextProfile {B C A F J K L : Type} (rows : TranslationData B C A F J K L)
    (lab : Labelling B C A F J K L) :
    SingletonProfile (labelRows rows lab).nextP ↔ SingletonProfile rows.nextP := by
  symm
  apply singletonProfilePreserved rows.nextP (labelRows rows lab).nextP lab.l lab.j
  intro x u
  simp only [labelRows, mapRow, Equiv.trans_apply, Equiv.symm_apply_apply]

private theorem profileAtFailedNeighbor {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b))
    (four : ∀ b : G, Nat.card (Fibre r b) = 4) (b : G)
    (j : Fibre r ((b ◇ b) ◇ ((b ◇ b) ◇ b)))
    (bad : j.val ≠ ((j.val ◇ j.val) ◇ j.val) ◇ j.val) :
    SingletonProfile (translations h r hc hq b).nextP := by
  obtain ⟨lab, cert, _⟩ := classifiedFailure h r hc hq four j.val bad
  have localProfile := profileFromSurvivor _ _ _ cert
  have originalProfile := (labelPProfile (translations h r hc hq j.val) lab).mp localProfile
  obtain ⟨ej, el, commute⟩ := neighborRows h r hc hq b j
  exact (singletonProfilePreserved (translations h r hc hq b).nextP
    (translations h r hc hq j.val).P el ej commute).mpr originalProfile

private abbrev PointLabelling := Labelling Point Point Point Point Point Point Point

private noncomputable def labelNeighbor (rows : PointTranslations) : PointLabelling :=
  let order := Tuple.sort (fun j => codeOf (rows.V j))
  let keep := Equiv.refl Point
  ⟨keep, keep, keep, keep, order.symm, (rows.X (order 0)).symm, keep⟩

private theorem sortedNeighborRows (rows : PointTranslations) :
    Monotone (fun j => codeOf ((labelRows rows (labelNeighbor rows)).V j)) := by
  let codes := fun j => codeOf (rows.V j)
  let order := Tuple.sort codes
  have h (j : Point) : (labelRows rows (labelNeighbor rows)).V j = rows.V (order j) := by
    apply Equiv.ext
    intro c
    simp [labelNeighbor, labelRows, mapRow, order, codes]
  simpa only [h, codes] using Tuple.monotone_sort codes

private theorem firstNeighborRow (rows : PointTranslations) :
    codeOf ((labelRows rows (labelNeighbor rows)).X 0).symm = 0 := by
  have identity : (labelRows rows (labelNeighbor rows)).X 0 = Equiv.refl Point := by
    apply Equiv.ext
    intro x
    simp [labelNeighbor, labelRows, mapRow]
  rw [identity, Equiv.refl_symm, codeOfRefl]

private theorem relabelNeighborKeepsWords (rows : PointTranslations) :
    let labelled := labelRows rows (labelNeighbor rows)
    (pWord labelled, codeWord (dCode labelled), wWord labelled) =
      (pWord rows, codeWord (dCode rows), wWord rows) := by
  let labelled := labelRows rows (labelNeighbor rows)
  have sameP : labelled.P = rows.P := by
    funext u
    apply Equiv.ext
    intro t
    simp [labelled, labelNeighbor, labelRows, mapRow]
  have sameD : labelled.D = rows.D := by
    funext s
    apply Equiv.ext
    intro t
    simp [labelled, labelNeighbor, labelRows, mapRow]
  have sameE : labelled.E = rows.E := by
    funext c
    apply Equiv.ext
    intro s
    simp [labelled, labelNeighbor, labelRows, mapRow]
  change (pWord labelled, codeWord (dCode labelled), wWord labelled) = _
  simp only [pWord, pCode, dCode, wWord, wValue, sameP, sameD, sameE]

private theorem normalizedFinalData (rows : PointTranslations)
    (member : (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems)
    (profile : SingletonProfile rows.nextP) :
    let labelled := labelRows rows (labelNeighbor rows)
    (pWord labelled, codeWord (dCode labelled), wWord labelled) ∈ expectedAdmissibleSystems ∧
      Monotone (fun j => codeOf (labelled.V j)) ∧ codeOf (labelled.X 0).symm = 0 ∧
      SingletonProfile labelled.nextP := by
  exact ⟨(relabelNeighborKeepsWords rows).symm ▸ member,
    sortedNeighborRows rows, firstNeighborRow rows, (labelNextProfile rows (labelNeighbor rows)).mpr profile⟩

namespace E677Final

private abbrev Table := Array (Array Nat)

private def permutations : Table := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[0, 2, 1, 3], #[0, 2, 3, 1], #[0, 3, 1, 2], #[0, 3, 2, 1], #[1, 0, 2, 3], #[1, 0, 3, 2], #[1, 2, 0, 3], #[1, 2, 3, 0], #[1, 3, 0, 2], #[1, 3, 2, 0], #[2, 0, 1, 3], #[2, 0, 3, 1], #[2, 1, 0, 3], #[2, 1, 3, 0], #[2, 3, 0, 1], #[2, 3, 1, 0], #[3, 0, 1, 2], #[3, 0, 2, 1], #[3, 1, 0, 2], #[3, 1, 2, 0], #[3, 2, 0, 1], #[3, 2, 1, 0]]

private def inverses : Table := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[0, 2, 1, 3], #[0, 3, 1, 2], #[0, 2, 3, 1], #[0, 3, 2, 1], #[1, 0, 2, 3], #[1, 0, 3, 2], #[2, 0, 1, 3], #[3, 0, 1, 2], #[2, 0, 3, 1], #[3, 0, 2, 1], #[1, 2, 0, 3], #[1, 3, 0, 2], #[2, 1, 0, 3], #[3, 1, 0, 2], #[2, 3, 0, 1], #[3, 2, 0, 1], #[1, 2, 3, 0], #[1, 3, 2, 0], #[2, 1, 3, 0], #[3, 1, 2, 0], #[2, 3, 1, 0], #[3, 2, 1, 0]]

private def systems : List (Table × Table × Table) := [

  (#[#[1, 0, 3, 2], #[1, 2, 0, 3], #[2, 3, 0, 1], #[3, 2, 1, 0]],
   #[#[0, 1, 2, 3], #[3, 2, 1, 0], #[1, 0, 3, 2], #[2, 3, 0, 1]],
   #[#[2, 2, 3, 1], #[1, 3, 0, 2], #[3, 0, 2, 0], #[0, 1, 1, 3]]),

  (#[#[1, 0, 3, 2], #[1, 3, 2, 0], #[2, 3, 0, 1], #[3, 2, 1, 0]],
   #[#[0, 1, 2, 3], #[2, 3, 0, 1], #[3, 2, 1, 0], #[1, 0, 3, 2]],
   #[#[3, 3, 1, 2], #[1, 2, 3, 0], #[0, 1, 2, 1], #[2, 0, 0, 3]]),

  (#[#[1, 0, 3, 2], #[2, 0, 1, 3], #[2, 3, 0, 1], #[3, 2, 1, 0]],
   #[#[0, 1, 2, 3], #[2, 3, 0, 1], #[3, 2, 1, 0], #[1, 0, 3, 2]],
   #[#[3, 1, 1, 2], #[1, 0, 3, 0], #[0, 3, 2, 1], #[2, 2, 0, 3]]),

  (#[#[1, 0, 3, 2], #[2, 1, 3, 0], #[2, 3, 0, 1], #[3, 2, 1, 0]],
   #[#[0, 1, 2, 3], #[3, 2, 1, 0], #[1, 0, 3, 2], #[2, 3, 0, 1]],
   #[#[2, 3, 3, 1], #[1, 2, 0, 2], #[3, 1, 2, 0], #[0, 0, 1, 3]]),

  (#[#[1, 0, 3, 2], #[2, 3, 0, 1], #[3, 0, 2, 1], #[3, 2, 1, 0]],
   #[#[0, 1, 2, 3], #[3, 2, 1, 0], #[1, 0, 3, 2], #[2, 3, 0, 1]],
   #[#[2, 3, 1, 1], #[1, 0, 0, 2], #[3, 2, 3, 0], #[0, 1, 2, 3]]),

  (#[#[1, 0, 3, 2], #[2, 3, 0, 1], #[3, 1, 0, 2], #[3, 2, 1, 0]],
   #[#[0, 1, 2, 3], #[2, 3, 0, 1], #[3, 2, 1, 0], #[1, 0, 3, 2]],
   #[#[3, 1, 2, 2], #[1, 3, 3, 0], #[0, 2, 0, 1], #[2, 0, 1, 3]])

]

private def labels : List Nat := [0, 1, 2, 3]
private def points : Array Nat := #[0, 1, 2, 3]
private def codes : List Nat := List.range 24

private def cell (table : Table) (i j : Nat) : Nat :=
  (table[i]!)[j]!

private def rowValue (code index : Nat) : Nat := cell permutations code index

private def occurrences (test : Nat → Bool) : Nat := (labels.filter test).length

private def knownProfile (table : Table) : Bool :=
  let largest := fun j => labels.foldl (fun best l =>
    max best (occurrences (fun u => cell table u j == l))) 0
  occurrences (fun j => largest j == 1) == 1 &&
    occurrences (fun j => largest j == 2) == 3

private def candidateRows (W : Table) : List Nat :=
  codes.filter (fun code => labels.all (fun c =>
    labels.any (fun x => cell W c x == rowValue code c)))

private def vMatches (W V : Table) : Bool :=
  labels.all (fun c => labels.all (fun b =>
    occurrences (fun j => cell V j c == b) == occurrences (fun a => cell W c a == b)))

private def columnsDisjoint (Z : Table) (i j a b : Nat) : Bool :=
  labels.all (fun k => cell Z i (rowValue a k) != cell Z j (rowValue b k))

private def yTable (Z X : Table) : Table :=
  points.map (fun k => points.map (fun j => cell Z j (cell X j k)))

private def matrixProfile (Y X : Table) : Bool :=
  let largest := fun j => labels.foldl (fun best l =>
    max best (occurrences (fun k => cell Y k l == cell X j k))) 0
  occurrences (fun j => largest j == 1) == 1 &&
    occurrences (fun j => largest j == 2) == 3

private def noX (Z : Table) : Bool :=
  codes.all (fun a =>
    if columnsDisjoint Z 0 1 0 a then
      codes.all (fun b =>
        if columnsDisjoint Z 0 2 0 b && columnsDisjoint Z 1 2 a b then
          codes.all (fun c =>
            if columnsDisjoint Z 0 3 0 c && columnsDisjoint Z 1 3 a c &&
              columnsDisjoint Z 2 3 b c then
              let X := #[points, permutations[a]!, permutations[b]!, permutations[c]!]
              !matrixProfile (yTable Z X) X
            else true)
        else true)
    else true)

private def checkV (inverseD W : Table) (a b c d : Nat) : Bool :=
  let V := #[permutations[a]!, permutations[b]!, permutations[c]!, permutations[d]!]
  if vMatches W V then
    let inverseV := #[inverses[a]!, inverses[b]!, inverses[c]!, inverses[d]!]
    let Z := points.map (fun j => points.map (fun s => cell inverseD s (cell inverseV j s)))
    noX Z
  else true

private def checkSystem (sys : Table × Table × Table) : Bool :=
  let P := sys.1
  let inverseD := sys.2.1
  let W := sys.2.2
  let rows := candidateRows W
  knownProfile P && rows.all (fun a => rows.all (fun b => rows.all (fun c => rows.all (fun d =>
    if a ≤ b ∧ b ≤ c ∧ c ≤ d then checkV inverseD W a b c d else true))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checkNeighboring : systems.all checkSystem = true := by
  decide +kernel

end E677Final

private def matchingRow (rows : PointTranslations) (j k : Point) : Point :=
  (rows.Y k).symm ((rows.X j).symm k)

private theorem matchingRowHits (rows : PointTranslations) (j l : Point) :
    Nat.card {k : Point // matchingRow rows j k = l} = hitCount rows.nextP j l := by
  unfold hitCount
  rw [← matchProfile rows j l]
  refine Nat.card_congr ((Equiv.refl Point).subtypeEquiv ?_)
  intro k
  change (rows.Y k).symm ((rows.X j).symm k) = l ↔ rows.Y k l = (rows.X j).symm k
  constructor
  · intro eq
    rw [← eq, Equiv.apply_symm_apply]
  · intro eq
    rw [← eq, Equiv.symm_apply_apply]

private abbrev rowMultiplicity (f : Point → Point) (y : Point) : Nat :=
  Fintype.card {k : Point // f k = y}

private abbrev rowSingletons (f : Point → Point) : Nat :=
  Fintype.card {y : Point // rowMultiplicity f y = 1}

private def rowMaximum (f : Point → Point) : Nat :=
  max (max (max (max 0 (rowMultiplicity f 0)) (rowMultiplicity f 1))
    (rowMultiplicity f 2)) (rowMultiplicity f 3)

private theorem fourPointRow : ∀ f : Point → Point, 2 ≤ rowSingletons f →
    (rowMaximum f = 1 ∧ rowSingletons f = 4) ∨
    (rowMaximum f = 2 ∧ rowSingletons f = 2) := by
  decide +kernel

private theorem requiredMatrixProfile (rows : PointTranslations) (profile : SingletonProfile rows.nextP) :
    Fintype.card {j : Point // rowMaximum (matchingRow rows j) = 1} = 1 ∧
    Fintype.card {j : Point // rowMaximum (matchingRow rows j) = 2} = 3 := by
  have finite := (finiteProfileIff _).mpr profile
  have countAt (j l : Point) : rowMultiplicity (matchingRow rows j) l = finiteHits rows.nextP j l := by
    simpa only [rowMultiplicity, finiteHits, hitCount, Nat.card_eq_fintype_card] using matchingRowHits rows j l
  have classified (j : Point) := fourPointRow (matchingRow rows j) (by
    simpa only [rowSingletons, countAt] using finite.1 j)
  let pairs : {jl : Point × Point // rowMultiplicity (matchingRow rows jl.1) jl.2 = 1} ≃
      (Σ j : Point, {l : Point // rowMultiplicity (matchingRow rows j) l = 1}) :=
    { toFun := fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := by rintro ⟨⟨j, l⟩, h⟩; rfl
      right_inv := by rintro ⟨j, ⟨l, h⟩⟩; rfl }
  have total := Fintype.card_congr pairs
  have ten : Fintype.card {jl : Point × Point // rowMultiplicity (matchingRow rows jl.1) jl.2 = 1} = 10 := by
    simpa only [countAt] using finite.2
  rw [ten, Fintype.card_sigma, Fin.sum_univ_four] at total
  change 10 = rowSingletons (matchingRow rows 0) + rowSingletons (matchingRow rows 1) +
    rowSingletons (matchingRow rows 2) + rowSingletons (matchingRow rows 3) at total
  rcases classified 0 with ⟨m₀, n₀⟩ | ⟨m₀, n₀⟩ <;>
    rcases classified 1 with ⟨m₁, n₁⟩ | ⟨m₁, n₁⟩ <;>
    rcases classified 2 with ⟨m₂, n₂⟩ | ⟨m₂, n₂⟩ <;>
    rcases classified 3 with ⟨m₃, n₃⟩ | ⟨m₃, n₃⟩ <;>
    norm_num only [n₀, n₁, n₂, n₃] at total <;>
    constructor <;> rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_four] <;>
    norm_num [m₀, m₁, m₂, m₃]

private theorem neighborEntry (rows : PointTranslations) (j k : Point) :
    let s := (rows.X j).symm k
    rows.Y k j = (rows.D s).symm ((rows.V j).symm s) := by
  let s := (rows.X j).symm k
  apply (rows.D s).injective
  apply (rows.V j).injective
  simpa only [s, Equiv.apply_symm_apply] using (rows.xydv j s).symm

private def fourArray {α : Type} (f : Point → α) : Array α := #[f 0, f 1, f 2, f 3]

private theorem atFourArray {α : Type} [Inhabited α] (f : Point → α) (i : Point) :
    (fourArray f)[i.val]! = f i := by
  fin_cases i <;> rfl

private def tableOf (f : Point → Point → Point) : E677Final.Table :=
  fourArray (fun i => fourArray (fun j => (f i j).val))

private theorem atTable (f : Point → Point → Point) (i j : Point) :
    E677Final.cell (tableOf f) i.val j.val = (f i j).val := by
  simp only [E677Final.cell, tableOf, atFourArray]

private theorem rowWordBound (f : Point → Point) : rowWord f < 2 ^ 8 := by
  have bound : ∀ a b c d : Point,
      a.val ||| (b.val <<< 2) ||| (c.val <<< 4) ||| (d.val <<< 6) < 2 ^ 8 := by decide +kernel
  exact bound (f 0) (f 1) (f 2) (f 3)

private def unpackW (word : Nat) (c a : Point) : Point :=
  ⟨digit word (4 * c.val + a.val), digitLt _ _⟩

private theorem unpackWActual (rows : PointTranslations) : unpackW (wWord rows) = wValue rows := by
  funext c a
  apply Fin.ext
  change digit (wWord rows) (4 * c.val + a.val) = (wValue rows c a).val
  unfold wWord
  rw [digitPackedByte _ (fun s => rowWordBound _) c a, readRowWord]

private theorem permAtCodeWord (f : Point → Equiv.Perm Point) :
    permAtWord (codeWord (fun i => codeOf (f i))) = f := by
  funext i
  let code := fun j => codeOf (f j)
  have slot := codeWordAt code i
  have decoded : (⟨((codeWord code >>> (5 * i.val)) &&& 31) % 24,
      Nat.mod_lt _ (by decide)⟩ : Fin 24) = code i := by
    apply Fin.ext
    exact (congrArg (fun n : Nat => n % 24) slot).trans (Nat.mod_eq_of_lt (code i).isLt)
  change decodePerm (⟨((codeWord code >>> (5 * i.val)) &&& 31) % 24,
    Nat.mod_lt _ (by decide)⟩ : Fin 24) = f i
  rw [decoded]
  exact decodeCodeOf (f i)

private def finalView (p d w : Nat) : E677Final.Table × E677Final.Table × E677Final.Table :=
  (tableOf (fun u b => permAtWord p u b), tableOf (fun s c => (permAtWord d s).symm c),
    tableOf (unpackW w))

private theorem checkedView : expectedAdmissibleSystems.all (fun sys =>
    decide (finalView sys.1 sys.2.1 sys.2.2 ∈ E677Final.systems)) = true := by
  decide +kernel

private theorem actualView (rows : PointTranslations) :
    finalView (pWord rows) (codeWord (dCode rows)) (wWord rows) =
      (tableOf (fun u b => rows.P u b), tableOf (fun s c => (rows.D s).symm c),
        tableOf (wValue rows)) := by
  unfold finalView
  have d : permAtWord (codeWord (dCode rows)) = rows.D := permAtCodeWord rows.D
  rw [unpackWActual, permWordMatches, d]

private theorem memberOfFinalSystems (rows : PointTranslations)
    (member : (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems) :
    (tableOf (fun u b => rows.P u b), tableOf (fun s c => (rows.D s).symm c),
      tableOf (wValue rows)) ∈ E677Final.systems := by
  have found := of_decide_eq_true (List.all_eq_true.mp checkedView _ member)
  simpa only [actualView rows] using found

private theorem permutationTableAt : ∀ i : Fin 24,
    E677Final.permutations[i.val]! = fourArray (fun a => (decodePerm i a).val) := by
  decide +kernel

private theorem inverseTableAt : ∀ i : Fin 24,
    E677Final.inverses[i.val]! = fourArray (fun a => ((decodePerm i).symm a).val) := by
  decide +kernel

private theorem originalPRow (f : Equiv.Perm Point) :
    E677Final.permutations[(codeOf f).val]! = fourArray (fun a => (f a).val) := by
  rw [permutationTableAt, decodeCodeOf]

private theorem originalInverseRow (f : Equiv.Perm Point) :
    E677Final.inverses[(codeOf f).val]! = fourArray (fun a => (f.symm a).val) := by
  rw [inverseTableAt, decodeCodeOf]

private theorem codedNeighbor (rows : PointTranslations) (j : Point) :
    (codeOf (rows.V j)).val ∈ E677Final.candidateRows (tableOf (wValue rows)) := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (codeOf (rows.V j)).isLt, List.all_eq_true.mpr ?_⟩
  intro c hc
  let col : Point := ⟨c, pointIndex hc⟩
  let a := (rows.U col).symm j
  apply List.any_eq_true.mpr
  refine ⟨a.val, pointMember a, ?_⟩
  apply beq_iff_eq.mpr
  change E677Final.cell (tableOf (wValue rows)) col.val a.val =
    E677Final.cell E677Final.permutations (codeOf (rows.V j)).val col.val
  rw [atTable, E677Final.cell, originalPRow, atFourArray]
  exact congrArg (fun x : Point => x.val) (by
    simpa only [a, Equiv.apply_symm_apply, wValue] using (vFormula rows col a).symm)

private theorem countOfTableColumn (f : Point → Point → Point) (c b : Point) :
    E677Final.occurrences (fun i => E677Final.cell (tableOf f) i c.val == b.val) =
      Fintype.card {i : Point // f i c = b} := by
  change (points.filter _).length = _
  rw [pointsCount, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [atTable, beq_iff_eq, Fin.ext_iff]

private theorem countOfTableRow (f : Point → Point → Point) (c b : Point) :
    E677Final.occurrences (fun i => E677Final.cell (tableOf f) c.val i == b.val) =
      Fintype.card {i : Point // f c i = b} := by
  change (points.filter _).length = _
  rw [pointsCount, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [atTable, beq_iff_eq, Fin.ext_iff]

private theorem requiredColumnCounts (rows : PointTranslations) :
    E677Final.vMatches (tableOf (wValue rows)) (tableOf (fun j c => rows.V j c)) = true := by
  unfold E677Final.vMatches
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro b hb
  let col : Point := ⟨c, pointIndex hc⟩
  let target : Point := ⟨b, pointIndex hb⟩
  apply beq_iff_eq.mpr
  change E677Final.occurrences (fun j => E677Final.cell (tableOf (fun j c => rows.V j c)) j col.val == target.val) =
    E677Final.occurrences (fun a => E677Final.cell (tableOf (wValue rows)) col.val a == target.val)
  rw [countOfTableColumn, countOfTableRow]
  simpa only [Nat.card_eq_fintype_card] using vColumnCounts rows col target

private theorem cellAfterMapping (f : Nat → Nat → Nat) (i j : Point) :
    E677Final.cell (E677Final.points.map (fun a => E677Final.points.map (fun b => f a b)))
      i.val j.val = f i.val j.val := by
  fin_cases i <;> fin_cases j <;> rfl

private def zValue (rows : PointTranslations) (j s : Point) : Point :=
  (rows.D s).symm ((rows.V j).symm s)

private def zTable (rows : PointTranslations) : E677Final.Table :=
  let invD := tableOf (fun s c => (rows.D s).symm c)
  let invV := tableOf (fun j s => (rows.V j).symm s)
  E677Final.points.map (fun j => E677Final.points.map (fun s =>
    E677Final.cell invD s (E677Final.cell invV j s)))

private theorem zTableAt (rows : PointTranslations) (j s : Point) :
    E677Final.cell (zTable rows) j.val s.val = (zValue rows j s).val := by
  unfold zTable
  rw [cellAfterMapping, atTable (fun j s => (rows.V j).symm s) j s,
    atTable (fun s c => (rows.D s).symm c) s ((rows.V j).symm s)] <;> rfl

private def xTable (rows : PointTranslations) : E677Final.Table :=
  tableOf (fun j k => (rows.X j).symm k)

private theorem yTableAt (rows : PointTranslations) (k j : Point) :
    E677Final.cell (E677Final.yTable (zTable rows) (xTable rows)) k.val j.val = (rows.Y k j).val := by
  rw [E677Final.yTable, cellAfterMapping, xTable, atTable, zTableAt]
  exact congrArg (fun x : Point => x.val) (neighborEntry rows j k).symm

private noncomputable abbrev vCode (rows : PointTranslations) (j : Point) : Fin 24 := codeOf (rows.V j)
private noncomputable abbrev xCode (rows : PointTranslations) (j : Point) : Fin 24 := codeOf (rows.X j).symm

private theorem rowValueOfCode (f : Equiv.Perm Point) (k : Point) :
    E677Final.rowValue (codeOf f).val k.val = (f k).val := by
  rw [E677Final.rowValue, E677Final.cell, originalPRow, atFourArray]

private theorem requiredDisjoint (rows : PointTranslations) (i j : Point) (different : i ≠ j) :
    E677Final.columnsDisjoint (zTable rows) i.val j.val (xCode rows i).val (xCode rows j).val = true := by
  unfold E677Final.columnsDisjoint
  apply List.all_eq_true.mpr
  intro k hk
  let pt : Point := ⟨k, pointIndex hk⟩
  apply bne_iff_ne.mpr
  change E677Final.cell (zTable rows) i.val (E677Final.rowValue (xCode rows i).val pt.val) ≠
    E677Final.cell (zTable rows) j.val (E677Final.rowValue (xCode rows j).val pt.val)
  rw [rowValueOfCode, rowValueOfCode, zTableAt, zTableAt]
  intro same
  apply different ((rows.Y pt).injective (Fin.ext ?_))
  exact (congrArg (fun x : Point => x.val) (neighborEntry rows i pt)).trans
    (same.trans (congrArg (fun x : Point => x.val) (neighborEntry rows j pt)).symm)

private theorem occurrencesInActualY (rows : PointTranslations) (j l : Point) :
    E677Final.occurrences (fun k => E677Final.cell (E677Final.yTable (zTable rows) (xTable rows)) k l.val ==
      E677Final.cell (xTable rows) j.val k) = rowMultiplicity (matchingRow rows j) l := by
  change (points.filter _).length = Fintype.card {k : Point // matchingRow rows j k = l}
  rw [pointsCount, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro k _
  have matchAt : (rows.Y k l).val = ((rows.X j).symm k).val ↔ matchingRow rows j k = l := by
    unfold matchingRow
    constructor
    · intro eq
      rw [← Fin.ext eq, Equiv.symm_apply_apply]
    · intro eq
      rw [← eq, Equiv.apply_symm_apply]
  simp only [yTableAt, xTable, atTable, beq_iff_eq, matchAt]

private theorem matrixProfileForRows (rows : PointTranslations) (profile : SingletonProfile rows.nextP) :
    E677Final.matrixProfile (E677Final.yTable (zTable rows) (xTable rows)) (xTable rows) = true := by
  let largest := fun j => E677Final.labels.foldl (fun best l => max best
    (E677Final.occurrences (fun k => E677Final.cell (E677Final.yTable (zTable rows) (xTable rows)) k l ==
      E677Final.cell (xTable rows) j k))) 0
  have largestAt (j : Point) : largest j.val = rowMaximum (matchingRow rows j) := by
    change max (max (max (max 0 _) _) _) _ = _
    rw [occurrencesInActualY rows j 0, occurrencesInActualY rows j 1, occurrencesInActualY rows j 2,
      occurrencesInActualY rows j 3] <;> rfl
  have countMax (n : Nat) : E677Final.occurrences (fun j => largest j == n) =
      Fintype.card {j : Point // rowMaximum (matchingRow rows j) = n} := by
    change (points.filter _).length = _
    rw [pointsCount, Fintype.card_subtype, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [largestAt, beq_iff_eq]
  have needed := requiredMatrixProfile rows profile
  change ((E677Final.occurrences (fun j => largest j == 1) == 1) &&
    (E677Final.occurrences (fun j => largest j == 2) == 3)) = true
  simp [countMax, needed.1, needed.2]

private theorem finalCertificateForRows (rows : PointTranslations)
    (member : (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems)
    (ordered : Monotone (vCode rows)) : E677Final.noX (zTable rows) = true := by
  have check := List.all_eq_true.mp E677Final.checkNeighboring _ (memberOfFinalSystems rows member)
  simp only [E677Final.checkSystem, Bool.and_eq_true] at check
  have a := List.all_eq_true.mp check.2 _ (codedNeighbor rows 0)
  have b := List.all_eq_true.mp a _ (codedNeighbor rows 1)
  have c := List.all_eq_true.mp b _ (codedNeighbor rows 2)
  have d := List.all_eq_true.mp c _ (codedNeighbor rows 3)
  have order : (vCode rows 0).val ≤ (vCode rows 1).val ∧ (vCode rows 1).val ≤ (vCode rows 2).val ∧
      (vCode rows 2).val ≤ (vCode rows 3).val :=
    ⟨ordered (by decide : (0 : Point) ≤ 1), ordered (by decide : (1 : Point) ≤ 2),
      ordered (by decide : (2 : Point) ≤ 3)⟩
  simp only [if_pos order, E677Final.checkV] at d
  change (if E677Final.vMatches (tableOf (wValue rows))
      #[E677Final.permutations[(vCode rows 0).val]!, E677Final.permutations[(vCode rows 1).val]!,
        E677Final.permutations[(vCode rows 2).val]!, E677Final.permutations[(vCode rows 3).val]!]
    then _ else true) = true at d
  simp only [originalPRow] at d
  have vTable : (#[fourArray (fun a => (rows.V 0 a).val), fourArray (fun a => (rows.V 1 a).val),
      fourArray (fun a => (rows.V 2 a).val), fourArray (fun a => (rows.V 3 a).val)] : E677Final.Table) =
      tableOf (fun j c => rows.V j c) := rfl
  have invV : (#[E677Final.inverses[(vCode rows 0).val]!, E677Final.inverses[(vCode rows 1).val]!,
      E677Final.inverses[(vCode rows 2).val]!, E677Final.inverses[(vCode rows 3).val]!] : E677Final.Table) =
      tableOf (fun j s => (rows.V j).symm s) := by
    simp only [originalInverseRow, tableOf, fourArray]
  change (if E677Final.vMatches (tableOf (wValue rows)) _ then _ else true) = true at d
  simpa only [vTable, requiredColumnCounts rows, if_pos rfl, invV] using d

private theorem finalCertificateContradiction (rows : PointTranslations)
    (member : (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems)
    (ordered : Monotone (vCode rows)) (first : xCode rows 0 = 0)
    (profile : SingletonProfile rows.nextP) : False := by
  have check := finalCertificateForRows rows member ordered
  have h01 := requiredDisjoint rows 0 1 (by decide)
  have h02 := requiredDisjoint rows 0 2 (by decide)
  have h12 := requiredDisjoint rows 1 2 (by decide)
  have h03 := requiredDisjoint rows 0 3 (by decide)
  have h13 := requiredDisjoint rows 1 3 (by decide)
  have h23 := requiredDisjoint rows 2 3 (by decide)
  rw [first] at h01 h02 h03
  unfold E677Final.noX at check
  have a := List.all_eq_true.mp check (xCode rows 1).val (List.mem_range.mpr (xCode rows 1).isLt)
  simp only [h01, if_pos rfl] at a
  have b := List.all_eq_true.mp a (xCode rows 2).val (List.mem_range.mpr (xCode rows 2).isLt)
  simp only [h02, h12, Bool.true_and, if_pos rfl] at b
  have c := List.all_eq_true.mp b (xCode rows 3).val (List.mem_range.mpr (xCode rows 3).isLt)
  simp only [h03, h13, h23, Bool.true_and, if_pos rfl] at c
  have xs : (#[E677Final.points, E677Final.permutations[(xCode rows 1).val]!,
      E677Final.permutations[(xCode rows 2).val]!, E677Final.permutations[(xCode rows 3).val]!] :
      E677Final.Table) = xTable rows := by
    have firstRow : E677Final.points = fourArray (fun k => ((rows.X 0).symm k).val) := by
      rw [← originalPRow (rows.X 0).symm]
      change E677Final.points = E677Final.permutations[(xCode rows 0).val]!
      rw [first] <;> rfl
    simp only [firstRow, originalPRow, xTable, tableOf, fourArray]
  simp [xs, matrixProfileForRows rows profile] at c

theorem liftAtAllFourClasses {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b))
    (four : ∀ b : G, Nat.card (Fibre r b) = 4) : Equation255 G := by
  classical
  intro b
  by_contra bad
  obtain ⟨lab, member, j, badJ⟩ := classifiedFailure h r hc hq four b bad
  let raw := translations h r hc hq b
  let rows := labelRows raw lab
  have atNeighbor : SingletonProfile raw.nextP := profileAtFailedNeighbor h r hc hq four b j badJ
  have profile : SingletonProfile rows.nextP := (labelNextProfile raw lab).mpr atNeighbor
  obtain ⟨finalMember, sorted, first, finalProfile⟩ := normalizedFinalData rows member profile
  exact finalCertificateContradiction (labelRows rows (labelNeighbor rows)) finalMember sorted first finalProfile

theorem checkedFourClasses :
    OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2.H1 := by
  intro G _ _ h r hc _ _ hq four _
  exact liftAtAllFourClasses h r hc hq four

end OMA.E677AdjacentFibres
