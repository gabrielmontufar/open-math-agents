import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2
import Mathlib

/-! Lift E255 across congruence classes of cardinality four.
The proof restricts left translations to neighbouring classes and rules out
a failed lift by a finite certificate on labelled four-point fibres. -/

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

private structure CountMasks where
  zero : Nat
  one : Nat
  two : Nat
  three : Nat
  four : Nat

private def countMasks (lanes : Nat) : List Nat → CountMasks
  | [] => ⟨lanes, 0, 0, 0, 0⟩
  | mask :: tail =>
    let c := countMasks lanes tail
    let absent := lanes ^^^ mask
    ⟨c.zero &&& absent, (c.one &&& absent) ||| (c.zero &&& mask),
      (c.two &&& absent) ||| (c.one &&& mask),
      (c.three &&& absent) ||| (c.two &&& mask),
      (c.four &&& absent) ||| (c.three &&& mask)⟩

private theorem countMasksBit (lanes i : Nat) (lane : lanes.testBit i = true)
    (masks : List Nat) :
    let n := masks.countP fun p => p.testBit i
    let c := countMasks lanes masks
    c.zero.testBit i = decide (n = 0) ∧
      c.one.testBit i = decide (n = 1) ∧
      c.two.testBit i = decide (n = 2) ∧
      c.three.testBit i = decide (n = 3) ∧
      c.four.testBit i = decide (n = 4) := by
  induction masks with
  | nil => simp [countMasks, lane]
  | cons mask tail ih =>
    dsimp only at ih
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    cases value : mask.testBit i <;>
      simp [countMasks, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
        lane, value, h0, h1, h2, h3, h4]

private def balanceInputs (inequality : Array Nat) (p : Nat) : List Nat :=
  ([0, 1, 2, 3] : List Point).flatMap (fun t =>
    ([0, 1, 2, 3] : List Point).map (fun s =>
      allLanes ^^^ inequality[16 * (4 * s.val + t.val) + addresses t.val p]!))

private def balanceMasks : Array Nat :=
  let inequality := inequalityMasks
  codes.toArray.map (fun p => (countMasks allLanes (balanceInputs inequality p)).four)

private def normalizedInverseChoices : List Nat :=
  let pairs := pairMasks
  let balance := balanceMasks
  let compatible := fun p q => pairs[24 * p + q]!
  let moving := codes.filter (fun p => digit forwardRows[p]! 0 != 0)
  let later := fun p : Nat => moving.filter (fun q => p < q)
  moving.flatMap (fun a => (later a).flatMap (fun b =>
    let ab := compatible a b &&& balance[a]! &&& balance[b]!
    if ab == 0 then [] else
    (later b).flatMap (fun c =>
      let abc := ab &&& compatible a c &&& compatible b c &&& balance[c]!
      if abc == 0 then [] else
      (later c).flatMap (fun d =>
        let lanes := abc &&& compatible a d &&& compatible b d &&& compatible c d &&& balance[d]!
        let packed := a + 32 * b + 1024 * c + 32768 * d
        (setLanes 14 lanes 0).map (fun i => packed + 1048576 * i)))))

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
  rw [getElem!_pos ((List.range n).toArray.map f) k valid, Array.getElem_map]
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
  change 4 * digit inverseRows[p]! z + digit inverseRows[p]! (digit inverseRows[p]! z) < 16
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
    (balance : ∀ p ∈ [a, b, c, d], (balanceMasks[p.val]!).testBit i = true) :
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
  let firstTwo := compatible a b &&& balanceMasks[a.val]! &&& balanceMasks[b.val]!
  let firstThree := firstTwo &&& compatible a c &&& compatible b c &&& balanceMasks[c.val]!
  let all := firstThree &&& compatible a d &&& compatible b d &&& compatible c d &&& balanceMasks[d.val]!
  have aBalance := balance a (by simp)
  have bBalance := balance b (by simp)
  have cBalance := balance c (by simp)
  have dBalance := balance d (by simp)
  have abOn : firstTwo.testBit i = true := by
    simp [firstTwo, Nat.testBit_and, abSet, aBalance, bBalance]
  have abcSet : firstThree.testBit i = true := by
    simp [firstThree, Nat.testBit_and, abOn, acSet, bcSet, cBalance]
  have allSet : all.testBit i = true := by
    simp [all, Nat.testBit_and, abcSet, adSet, bdSet, cdSet, dBalance]
  have abNZ : firstTwo ≠ 0 := by
    intro h
    simp [h] at abOn
  have abcNZ : firstThree ≠ 0 := by
    intro h
    simp [h] at abcSet
  have visited : i ∈ setLanes 14 all 0 := by
    have size : i < 2 ^ 14 := lt_of_lt_of_le bound (by decide)
    simpa only [Nat.zero_add] using memSetLanes (first := 0) size allSet
  have next (p q : Fin 24) (mem : q ∈ [a, b, c, d]) (order : p < q) :
      q.val ∈ moving.filter (fun t => p.val < t) := by
    exact List.mem_filter.mpr ⟨movingAt q mem, by simp [show p.val < q.val from order]⟩
  unfold normalizedInverseChoices
  refine List.mem_flatMap.mpr ⟨a.val, movingAt a (by simp), ?_⟩
  refine List.mem_flatMap.mpr ⟨b.val, next a b (by simp) ab, ?_⟩
  change _ ∈ (if firstTwo == 0 then [] else _)
  rw [if_neg (show ¬ ((firstTwo == 0) = true) from fun h => abNZ (beq_iff_eq.mp h))]
  refine List.mem_flatMap.mpr ⟨c.val, next b c (by simp) bc, ?_⟩
  change _ ∈ (if firstThree == 0 then [] else _)
  rw [if_neg (show ¬ ((firstThree == 0) = true) from fun h => abcNZ (beq_iff_eq.mp h))]
  refine List.mem_flatMap.mpr ⟨d.val, next c d (by simp) cd, ?_⟩
  exact List.mem_map.mpr ⟨i, visited, rfl⟩

open scoped BigOperators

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

private theorem balancedNormalized (rows : PointTranslations) (first : codeOf (rows.R 0).symm = 0)
    (u : Point) : (balanceMasks[(pCode rows u).val]!).testBit (inverseIndex rows) = true := by
  let i := inverseIndex rows
  let p := pCode rows u
  have bound : i < laneCount := inversesInRange _
  have lane : allLanes.testBit i = true := by
    simp [allLanes, lowBitsBit, bound]
  have sameBit (s t : Point) :
      (allLanes ^^^ inequalityMasks[16 * (4 * s.val + t.val) + addresses t.val p.val]!).testBit i =
        decide ((rows.R s).symm t = rows.Q t u) := by
    let a : Fin 16 := ⟨4 * s.val + t.val, by have hs := s.isLt; have ht := t.isLt; omega⟩
    let b : Fin 16 := ⟨addresses t.val p.val, addressesLt _ _⟩
    have div : (4 * s.val + t.val) / 4 = s.val := by omega
    have mod : (4 * s.val + t.val) % 4 = t.val := by omega
    have imageA : addressImage i a.val = ((rows.R s).symm t).val := by
      simp only [addressImage, a, div, mod, i, inverseIndex,
        inverseParameter (fun r => codeOf (rows.R r).symm) first s, forwardDigit]
    have imageB : addressImage i b.val = (rows.Q t u).val :=
      firstLawByDigits rows first u t
    change (allLanes ^^^ inequalityMasks[16 * a.val + b.val]!).testBit i = _
    rw [Nat.testBit_xor, lane, inequalityMaskCorrect a b bound, imageA, imageB]
    by_cases eq : (rows.R s).symm t = rows.Q t u
    · simp [eq]
    · have diff : ((rows.R s).symm t).val ≠ (rows.Q t u).val :=
        fun same => eq (Fin.ext same)
      simp [eq, diff]
  change (balanceMasks[p.val]!).testBit i = true
  rw [balanceMasks, codes, mappedRangeAt _ p.isLt]
  rw [(countMasksBit allLanes i lane (balanceInputs inequalityMasks p.val)).2.2.2.2]
  apply decide_eq_true
  have total := balanceExpanded rows u
  simp only [Fin.sum_univ_four] at total
  simp only [balanceInputs, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.countP_cons, List.countP_nil, sameBit, decide_eq_true_eq]
  omega

private noncomputable abbrev pWord (rows : PointTranslations) : Nat :=
  (pCode rows 0).val + 32 * (pCode rows 1).val +
    1024 * (pCode rows 2).val + 32768 * (pCode rows 3).val

private theorem normalizedInversesInCertificate
    (checkedInverses : normalizedInverseChoices = expectedInverseChoices) (rows : PointTranslations)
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
  · intro p hp
    obtain ⟨u, rfl⟩ := findCode hp
    exact balancedNormalized rows first u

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

private def neighborChoices (entries : List ThirdOutput) : List (Nat × Nat × Nat) :=
  entries.filterMap (fun (p, d, w, trace) =>
    if trace ≤ 4 then some (p, d, w) else none)

private theorem checkedNeighborChoices :
    neighborChoices expectedThirdOutputs = expectedAdmissibleSystems := by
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
  have indices : ∀ t : Point, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide +kernel
  rcases indices t with rfl | rfl | rfl | rfl <;> norm_num [codeWord] <;> omega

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
  rw [columnMasksAt, bne_iff_ne]
  have clear := singletonMaskZero (realColumnMask rows s) (4 * c.val + a.val)
  rw [columnMaskAt rows first, decide_eq_false_iff_not] at clear
  change (¬ (realColumnMask rows s &&& (1 <<< (4 * c.val + a.val)) = 0)) ↔ _
  rw [not_congr clear]
  simp only [not_not, decide_eq_true_eq]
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
  have h₀ : (((columnMasks rows)[0]! &&& (1 <<< (4 * c.val + a.val))) != 0) =
      decide ((rows.E c).symm a = 0) := maskMatchesPreimage rows first c a 0
  have h₁ : (((columnMasks rows)[1]! &&& (1 <<< (4 * c.val + a.val))) != 0) =
      decide ((rows.E c).symm a = 1) := maskMatchesPreimage rows first c a 1
  have h₂ : (((columnMasks rows)[2]! &&& (1 <<< (4 * c.val + a.val))) != 0) =
      decide ((rows.E c).symm a = 2) := maskMatchesPreimage rows first c a 2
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
  rw [Fin.sum_univ_four]
  change ([0, 1, 2, 3].filter p).length =
    (if p 0 = true then 1 else 0) + (if p 1 = true then 1 else 0) +
      (if p 2 = true then 1 else 0) + (if p 3 = true then 1 else 0)
  cases h₀ : p 0 <;> cases h₁ : p 1 <;> cases h₂ : p 2 <;> cases h₃ : p 3 <;>
    simp [h₀, h₁, h₂, h₃]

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

private theorem normalizedDiagonalsCovered
    (checkedDiagonals : expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs) (rows : PointTranslations)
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
    rw [firstD] <;> rfl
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
  let e0 := eColumnMask (uWords rows)[0]! 0
  let e1 := realColumnMask rows 1
  let e2 := realColumnMask rows 2
  let e3 := realColumnMask rows 3
  have zeroMask : e0 = realColumnMask rows 0 := maskZero
  have ok01 : ¬ ((e0 &&& e1 != 0) = true) := by
    simp [zeroMask, e1, sep01]
  have ok012 : ¬ ((((e0 ||| e1) &&& e2) != 0) = true) := by
    simp [zeroMask, e1, e2, sep012]
  have ok0123 : ¬ (((((e0 ||| e1) ||| e2) &&& e3) != 0) = true) := by
    simp [zeroMask, e1, e2, e3, sep0123]
  simp only [diagonalChoices, low, high]
  refine List.mem_flatMap.mpr ⟨_, optionAt 1, ?_⟩
  change _ ∈ (if e0 &&& e1 != 0 then [] else _)
  rw [if_neg ok01]
  refine List.mem_flatMap.mpr ⟨_, optionAt 2, ?_⟩
  change _ ∈ (if ((e0 ||| e1) &&& e2) != 0 then [] else _)
  rw [if_neg ok012]
  refine List.mem_filterMap.mpr ⟨_, optionAt 3, ?_⟩
  change (if (((e0 ||| e1) ||| e2) &&& e3) != 0 then none else _) = _
  rw [if_neg ok0123]
  let d : Array Nat := #[0, (dCode rows 1).val, (dCode rows 2).val, (dCode rows 3).val]
  let e : Array Nat := #[e0, e1, e2, e3]
  have dEq : d = dValues rows := diagonalRows
  have eEq : e = columnMasks rows := by
    change (#[e0, realColumnMask rows 1, realColumnMask rows 2, realColumnMask rows 3] : Array Nat) =
      columnMasks rows
    rw [zeroMask]
    exact maskRows
  have third : admitsThirdIdentity (qWords rows) d (inverseIndex rows) = true := by
    rw [dEq]
    exact thirdIdentityPasses rows firstR
  change (if admitsThirdIdentity (qWords rows) d (inverseIndex rows) then
    some (pWord rows, 32 * (dCode rows 1).val + 1024 * (dCode rows 2).val +
      32768 * (dCode rows 3).val,
      points.foldl (fun word c => word ||| ((wRows (pValues rows) e)[c]! <<< (8 * c))) 0,
      traceAtNeighbor (wRows (pValues rows) e) d) else none) = _
  rw [if_pos third, encodedD, eEq, dEq]
  change some (pWord rows, codeWord (dCode rows),
    points.foldl (fun word c => word ||| ((wWords rows)[c]! <<< (8 * c))) 0,
    traceAtNeighbor (wWords rows) (dValues rows)) = _
  rw [wWordComputed rows firstR, traceComputed rows firstR]

private theorem normalizedSurvivor
    (checkedInverses : normalizedInverseChoices = expectedInverseChoices)
    (checkedDiagonals : expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs) (rows : PointTranslations)
    (ordered : StrictMono (pCode rows)) (moves : ∀ u, rows.P u 0 ≠ 0)
    (firstR : codeOf (rows.R 0).symm = 0) (firstD : codeOf (rows.D 0) = 0)
    (unique : UniqueFixer rows) :
    (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems ∧
    Fintype.card (TracePairs rows) = 1 := by
  have member := normalizedDiagonalsCovered checkedDiagonals rows firstR firstD
    (normalizedInversesInCertificate checkedInverses rows ordered moves firstR)
  have bound := tracePairsCard rows unique
  constructor
  · rw [← checkedNeighborChoices]
    unfold neighborChoices
    exact List.mem_filterMap.mpr ⟨_, member, by simp [bound]⟩
  · simp only [expectedThirdOutputs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at member
    omega

private theorem classifiedFailure {G : Type} [Magma G] [Finite G]
    (checkedInverses : normalizedInverseChoices = expectedInverseChoices)
    (checkedDiagonals : expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs)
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
  have check := normalizedSurvivor checkedInverses checkedDiagonals rows ordered moves firstR firstD unique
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
  exact (congrArg decodePerm decoded).trans (decodeCodeOf (rows.P u))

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
    (checkedInverses : normalizedInverseChoices = expectedInverseChoices)
    (checkedDiagonals : expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs)
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b))
    (four : ∀ b : G, Nat.card (Fibre r b) = 4) (b : G)
    (j : Fibre r ((b ◇ b) ◇ ((b ◇ b) ◇ b)))
    (bad : j.val ≠ ((j.val ◇ j.val) ◇ j.val) ◇ j.val) :
    SingletonProfile (translations h r hc hq b).nextP := by
  obtain ⟨lab, cert, _⟩ := classifiedFailure checkedInverses checkedDiagonals h r hc hq four j.val bad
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
  intro i j hij
  change codeOf ((labelRows rows (labelNeighbor rows)).V i) ≤
    codeOf ((labelRows rows (labelNeighbor rows)).V j)
  rw [h i, h j]
  exact Tuple.monotone_sort codes hij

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
  have sameDCode : dCode labelled = dCode rows := by
    funext s
    change codeOf (labelled.D s) = codeOf (rows.D s)
    rw [sameD]
  have sameWValue : wValue labelled = wValue rows := by
    funext c a
    change (labelled.P a).symm ((labelled.E c).symm a) =
      (rows.P a).symm ((rows.E c).symm a)
    rw [sameP, sameE]
  have sameWWord : wWord labelled = wWord rows :=
    congrArg (fun w : Point → Point → Point => packFourBytes (fun c => rowWord (w c))) sameWValue
  simp only [pWord, pCode, sameP, sameDCode, sameWWord]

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

private theorem mappedFourPoint {α : Type} [Inhabited α] (g : Nat → α) (i : Point) :
    (E677Final.points.map g)[i.val]! = g i.val := by
  have within : i.val < E677Final.points.size := i.isLt
  have mappedWithin : i.val < (E677Final.points.map g).size := by
    simpa only [Array.size_map] using within
  have atPoint : ∀ k : Point, E677Final.points[k.val]! = k.val := by decide +kernel
  have value := atPoint i
  rw [getElem!_pos E677Final.points i.val within] at value
  rw [getElem!_pos (E677Final.points.map g) i.val mappedWithin, Array.getElem_map, value]

private theorem cellAfterMapping (f : Nat → Nat → Nat) (i j : Point) :
    E677Final.cell (E677Final.points.map (fun a => E677Final.points.map (fun b => f a b)))
      i.val j.val = f i.val j.val := by
  unfold E677Final.cell
  rw [mappedFourPoint, mappedFourPoint]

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
  rw [yTableAt rows k l]
  simp only [xTable, atTable, beq_iff_eq, matchAt]

private theorem matrixProfileForRows (rows : PointTranslations) (profile : SingletonProfile rows.nextP) :
    E677Final.matrixProfile (E677Final.yTable (zTable rows) (xTable rows)) (xTable rows) = true := by
  let largest := fun j => E677Final.labels.foldl (fun best l => max best
    (E677Final.occurrences (fun k => E677Final.cell (E677Final.yTable (zTable rows) (xTable rows)) k l ==
      E677Final.cell (xTable rows) j k))) 0
  have largestAt (j : Point) : largest j.val = rowMaximum (matchingRow rows j) := by
    let tally := fun l : Nat => E677Final.occurrences (fun k =>
      E677Final.cell (E677Final.yTable (zTable rows) (xTable rows)) k l ==
        E677Final.cell (xTable rows) j.val k)
    have h0 : tally 0 = rowMultiplicity (matchingRow rows j) 0 := occurrencesInActualY rows j 0
    have h1 : tally 1 = rowMultiplicity (matchingRow rows j) 1 := occurrencesInActualY rows j 1
    have h2 : tally 2 = rowMultiplicity (matchingRow rows j) 2 := occurrencesInActualY rows j 2
    have h3 : tally 3 = rowMultiplicity (matchingRow rows j) 3 := occurrencesInActualY rows j 3
    change max (max (max (max 0 (tally 0)) (tally 1)) (tally 2)) (tally 3) = _
    rw [h0, h1, h2, h3] <;> rfl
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

private theorem finalCertificateForRows
    (checkNeighboring : E677Final.systems.all E677Final.checkSystem = true) (rows : PointTranslations)
    (member : (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems)
    (ordered : Monotone (vCode rows)) : E677Final.noX (zTable rows) = true := by
  have check := List.all_eq_true.mp checkNeighboring _ (memberOfFinalSystems rows member)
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
  rw [vTable, if_pos (requiredColumnCounts rows), invV] at d
  exact d

private theorem finalCertificateContradiction
    (checkNeighboring : E677Final.systems.all E677Final.checkSystem = true) (rows : PointTranslations)
    (member : (pWord rows, codeWord (dCode rows), wWord rows) ∈ expectedAdmissibleSystems)
    (ordered : Monotone (vCode rows)) (first : xCode rows 0 = 0)
    (profile : SingletonProfile rows.nextP) : False := by
  have check := finalCertificateForRows checkNeighboring rows member ordered
  have h01 : E677Final.columnsDisjoint (zTable rows) 0 1 0 (xCode rows 1).val = true := by
    have h := requiredDisjoint rows 0 1 (by decide)
    rw [first] at h
    exact h
  have h02 : E677Final.columnsDisjoint (zTable rows) 0 2 0 (xCode rows 2).val = true := by
    have h := requiredDisjoint rows 0 2 (by decide)
    rw [first] at h
    exact h
  have h12 : E677Final.columnsDisjoint (zTable rows) 1 2 (xCode rows 1).val (xCode rows 2).val = true := by
    exact requiredDisjoint rows 1 2 (by decide)
  have h03 : E677Final.columnsDisjoint (zTable rows) 0 3 0 (xCode rows 3).val = true := by
    have h := requiredDisjoint rows 0 3 (by decide)
    rw [first] at h
    exact h
  have h13 : E677Final.columnsDisjoint (zTable rows) 1 3 (xCode rows 1).val (xCode rows 3).val = true := by
    exact requiredDisjoint rows 1 3 (by decide)
  have h23 : E677Final.columnsDisjoint (zTable rows) 2 3 (xCode rows 2).val (xCode rows 3).val = true := by
    exact requiredDisjoint rows 2 3 (by decide)
  unfold E677Final.noX at check
  have a := List.all_eq_true.mp check (xCode rows 1).val (List.mem_range.mpr (xCode rows 1).isLt)
  rw [if_pos h01] at a
  have b := List.all_eq_true.mp a (xCode rows 2).val (List.mem_range.mpr (xCode rows 2).isLt)
  have firstTwo :
      (E677Final.columnsDisjoint (zTable rows) 0 2 0 (xCode rows 2).val &&
        E677Final.columnsDisjoint (zTable rows) 1 2 (xCode rows 1).val (xCode rows 2).val) = true := by
    simp only [h02, h12, Bool.true_and]
  rw [if_pos firstTwo] at b
  have c := List.all_eq_true.mp b (xCode rows 3).val (List.mem_range.mpr (xCode rows 3).isLt)
  have lastThree :
      (E677Final.columnsDisjoint (zTable rows) 0 3 0 (xCode rows 3).val &&
        E677Final.columnsDisjoint (zTable rows) 1 3 (xCode rows 1).val (xCode rows 3).val &&
        E677Final.columnsDisjoint (zTable rows) 2 3 (xCode rows 2).val (xCode rows 3).val) = true := by
    simp only [h03, h13, h23, Bool.true_and]
  rw [if_pos lastThree] at c
  have xs : (#[E677Final.points, E677Final.permutations[(xCode rows 1).val]!,
      E677Final.permutations[(xCode rows 2).val]!, E677Final.permutations[(xCode rows 3).val]!] :
      E677Final.Table) = xTable rows := by
    have firstRow : E677Final.points = fourArray (fun k => ((rows.X 0).symm k).val) := by
      rw [← originalPRow (rows.X 0).symm]
      change E677Final.points = E677Final.permutations[(xCode rows 0).val]!
      rw [first] <;> rfl
    simp only [firstRow, originalPRow, xTable, tableOf, fourArray]
  simp [xs, matrixProfileForRows rows profile] at c

private theorem liftAtAllFourClasses {G : Type} [Magma G] [Finite G]
    (checkedInverses : normalizedInverseChoices = expectedInverseChoices)
    (checkedDiagonals : expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs)
    (checkNeighboring : E677Final.systems.all E677Final.checkSystem = true)
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ b : G, r.r b (((b ◇ b) ◇ b) ◇ b))
    (four : ∀ b : G, Nat.card (Fibre r b) = 4) : Equation255 G := by
  classical
  intro b
  by_contra bad
  obtain ⟨lab, member, j, badJ⟩ := classifiedFailure checkedInverses checkedDiagonals h r hc hq four b bad
  let raw := translations h r hc hq b
  let rows := labelRows raw lab
  have atNeighbor : SingletonProfile raw.nextP := profileAtFailedNeighbor checkedInverses checkedDiagonals h r hc hq four b j badJ
  have profile : SingletonProfile rows.nextP := (labelNextProfile raw lab).mpr atNeighbor
  obtain ⟨finalMember, sorted, first, finalProfile⟩ := normalizedFinalData rows member profile
  exact finalCertificateContradiction checkNeighboring (labelRows rows (labelNeighbor rows)) finalMember sorted first finalProfile

private theorem checkedFourClasses
    (checkedInverses : normalizedInverseChoices = expectedInverseChoices)
    (checkedDiagonals : expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs)
    (checkNeighboring : E677Final.systems.all E677Final.checkSystem = true) :
    OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2.H1 := by
  intro G _ _ h r hc _ _ hq four _
  exact liftAtAllFourClasses checkedInverses checkedDiagonals checkNeighboring h r hc hq four

end OMA.E677AdjacentFibres

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H1_R1

open OMA.E677AdjacentFibres

/-- Enumerate the first balanced configurations. -/
def H1 : Prop := normalizedInverseChoices = expectedInverseChoices

/-- Filter the first configurations by the third identity and count the traces. -/
def H2 : Prop := expectedInverseChoices.flatMap diagonalChoices = expectedThirdOutputs

/-- Exclude a second failure among the neighboring profiles. -/
def H3 : Prop := E677Final.systems.all E677Final.checkSystem = true

/-- The three finite certificates imply the lift for congruence classes of size four. -/
theorem main : H1 → H2 → H3 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2.H1 :=
  checkedFourClasses

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H1_R1
