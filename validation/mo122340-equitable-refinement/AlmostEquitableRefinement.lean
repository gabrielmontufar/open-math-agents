import Mathlib

/-! External-degree refinement for finite weighted graphs. -/

open Finset
open scoped BigOperators

namespace MO122340.Refinement

variable {V R : Type*} [Fintype V]

/-- A class is represented by its finite set of vertices. -/
noncomputable def members (P : Setoid V) (b : V) : Finset V := by
  classical
  exact univ.filter fun v => P.r v b

@[simp] theorem mem_members {P : Setoid V} {v b : V} : v ∈ members P b ↔ P.r v b := by
  classical
  simp [members]

theorem members_subset {Q P : Setoid V} (h : Q ≤ P) (b : V) :
    members Q b ⊆ members P b :=
  fun _ hx => mem_members.mpr (h (mem_members.mp hx))

variable [AddCommMonoid R]

/-- The edge contribution can already include division by the weight of the first vertex. -/
noncomputable def degree (weight : V → V → R) (P : Setoid V) (v b : V) : R :=
  ∑ w ∈ members P b, weight v w

def AlmostEquitable (weight : V → V → R) (P : Setoid V) : Prop :=
  ∀ ⦃x y⦄, P.r x y → ∀ b, ¬ P.r x b → degree weight P x b = degree weight P y b

/-- Keep equal vertices of the old relation together only when all external signatures agree. -/
noncomputable def step (weight : V → V → R) (P : Setoid V) : Setoid V where
  r x y := P.r x y ∧ ∀ b, ¬ P.r x b → degree weight P x b = degree weight P y b
  iseqv := {
    refl := fun x => ⟨P.iseqv.refl x, fun _ _ => rfl⟩
    symm := by
      intro x y h
      refine ⟨P.iseqv.symm h.1, fun b outside => ?_⟩
      exact (h.2 b (fun hxb => outside (P.iseqv.trans (P.iseqv.symm h.1) hxb))).symm
    trans := by
      intro x y z h h'
      refine ⟨P.iseqv.trans h.1 h'.1, fun b outside => ?_⟩
      exact (h.2 b outside).trans (h'.2 b (fun hyb => outside (P.iseqv.trans h.1 hyb))) }

theorem step_le (weight : V → V → R) (P : Setoid V) : step weight P ≤ P := by
  intro x y together
  exact together.1

theorem step_eq_self_iff (weight : V → V → R) (P : Setoid V) :
    step weight P = P ↔ AlmostEquitable weight P := by
  constructor
  · intro eq x y together
    have h : (step weight P).r x y := by rw [eq]; exact together
    exact h.2
  · intro h
    apply le_antisymm (step_le weight P)
    intro x y together
    exact ⟨together, h together⟩

/-- Every almost-equitable refinement survives a simultaneous split. -/
theorem step_preserves (weight : V → V → R) {Q P : Setoid V}
    (equitable : AlmostEquitable weight Q) (h : Q ≤ P) : Q ≤ step weight P := by
  classical
  intro x y together
  refine ⟨h together, fun b outside => ?_⟩
  unfold degree
  rw [Finset.sum_partition (s := members P b) (f := weight x) Q,
    Finset.sum_partition (s := members P b) (f := weight y) Q]
  apply sum_congr rfl
  intro c hc
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  have fiber : ((members P b).filter (fun v => Quotient.mk Q v = Quotient.mk Q z)) =
      members Q z := by
    ext v
    simp only [mem_filter, mem_members]
    constructor
    · exact fun hv => Quotient.exact hv.2
    · intro hv
      exact ⟨P.iseqv.trans (h hv) (mem_members.mp hz), Quotient.sound hv⟩
  rw [fiber]
  exact equitable together z (fun hxz => outside (P.iseqv.trans (h hxz) (mem_members.mp hz)))

noncomputable def blockCount (P : Setoid V) : ℕ := Nat.card (Quotient P)

private def quotientMap {Q P : Setoid V} (h : Q ≤ P) : Quotient Q → Quotient P :=
  Quotient.lift (fun v => Quotient.mk P v) (fun _ _ same => Quotient.sound (h same))

omit [Fintype V] in
private theorem quotientMap_surjective {Q P : Setoid V} (h : Q ≤ P) :
    Function.Surjective (quotientMap h) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ v => exact ⟨Quotient.mk Q v, rfl⟩

theorem blockCount_le_of_le {Q P : Setoid V} (h : Q ≤ P) : blockCount P ≤ blockCount Q :=
  Nat.card_le_card_of_surjective (quotientMap h) (quotientMap_surjective h)

theorem blockCount_lt_of_lt {Q P : Setoid V} (h : Q < P) : blockCount P < blockCount Q := by
  by_contra! reverse
  have equal : blockCount Q = blockCount P := le_antisymm reverse (blockCount_le_of_le h.le)
  have inject : Function.Injective (quotientMap h.le) :=
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨quotientMap_surjective h.le, equal⟩).1
  apply h.not_ge
  intro x y together
  exact Quotient.exact (inject (Quotient.sound together))

theorem blockCount_le_size (P : Setoid V) : blockCount P ≤ Fintype.card V := by
  have onto : Function.Surjective (Quotient.mk P) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ v => exact ⟨v, rfl⟩
  simpa only [blockCount, Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_surjective (Quotient.mk P) onto

noncomputable def iterate (weight : V → V → R) (P : Setoid V) : ℕ → Setoid V
  | 0 => P
  | n + 1 => step weight (iterate weight P n)

theorem iterate_le (weight : V → V → R) (P : Setoid V) (n : ℕ) : iterate weight P n ≤ P := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (step_le weight (iterate weight P n)).trans ih

theorem iterate_preserves (weight : V → V → R) {Q P : Setoid V}
    (equitable : AlmostEquitable weight Q) (h : Q ≤ P) (n : ℕ) :
    Q ≤ iterate weight P n := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_preserves weight equitable ih

private theorem blockCount_step_lt (weight : V → V → R) {P : Setoid V}
    (unstable : ¬ AlmostEquitable weight P) : blockCount P < blockCount (step weight P) :=
  blockCount_lt_of_lt (lt_of_le_of_ne (step_le weight P)
    (fun eq => unstable ((step_eq_self_iff weight P).mp eq)))

private theorem grows_before_stable (weight : V → V → R) (P : Setoid V) (n : ℕ)
    (unstable : ¬ AlmostEquitable weight (iterate weight P n)) :
    blockCount P + n ≤ blockCount (iterate weight P n) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have prev : ¬ AlmostEquitable weight (iterate weight P n) := by
      intro old
      apply unstable
      rw [iterate, (step_eq_self_iff _ _).mpr old]
      exact old
    have increase := blockCount_step_lt weight prev
    have bound := ih prev
    change blockCount P + (n + 1) ≤ blockCount (step weight (iterate weight P n))
    omega

/-- The canonical output after at most the available number of strict splits. -/
noncomputable def coarsest (weight : V → V → R) (P : Setoid V) : Setoid V :=
  iterate weight P (Fintype.card V - blockCount P)

theorem coarsest_equitable (weight : V → V → R) (P : Setoid V) :
    AlmostEquitable weight (coarsest weight P) := by
  by_contra unstable
  have old_le := blockCount_le_size P
  have bound := grows_before_stable weight P (Fintype.card V - blockCount P) unstable
  have increase := blockCount_step_lt weight unstable
  have max_bound := blockCount_le_size (step weight (coarsest weight P))
  change _ ≤ blockCount (coarsest weight P) at bound
  omega

theorem coarsest_le (weight : V → V → R) (P : Setoid V) : coarsest weight P ≤ P :=
  iterate_le weight P _

/-- The output refines the seed, and every almost-equitable refinement refines it. -/
theorem coarsest_spec (weight : V → V → R) (P : Setoid V) :
    AlmostEquitable weight (coarsest weight P) ∧ coarsest weight P ≤ P ∧
      ∀ Q, AlmostEquitable weight Q → Q ≤ P → Q ≤ coarsest weight P :=
  ⟨coarsest_equitable weight P, coarsest_le weight P, fun _ eq h => iterate_preserves weight eq h _⟩

def splitBy (S : Finset V) : Setoid V where
  r x y := x ∈ S ↔ y ∈ S
  iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

theorem le_split_members (P : Setoid V) (b : V) : P ≤ splitBy (members P b) := by
  intro x y together
  change x ∈ members P b ↔ y ∈ members P b
  simp only [mem_members]
  exact ⟨fun h => P.iseqv.trans (P.iseqv.symm together) h, P.iseqv.trans together⟩

def Separated (P : Setoid V) : Prop := ∃ x y, ¬ P.r x y

def Nontrivial (P : Setoid V) : Prop := Separated P ∧ ∃ x y, x ≠ y ∧ P.r x y

def LowerSize (minimum : ℕ) (P : Setoid V) : Prop :=
  ∀ x, minimum ≤ (members P x).card

def UpperSize (maximum : ℕ) (P : Setoid V) : Prop :=
  ∀ x, (members P x).card ≤ maximum

def Fits (minimum maximum : ℕ) (P : Setoid V) : Prop :=
  Nontrivial P ∧ LowerSize minimum P ∧ UpperSize maximum P

omit [Fintype V] in
private theorem separated_of_le {Q P : Setoid V} (h : Q ≤ P) (sep : Separated P) :
    Separated Q := by
  obtain ⟨x, y, different⟩ := sep
  exact ⟨x, y, fun same => different (h same)⟩

theorem lowerSize_of_le {Q P : Setoid V} (h : Q ≤ P) {minimum : ℕ}
    (size : LowerSize minimum Q) : LowerSize minimum P :=
  fun x => (size x).trans (card_le_card (members_subset h x))

private theorem separated_split {S : Finset V} (hin : S.Nonempty) (proper : S ≠ univ) :
    Separated (splitBy S) := by
  obtain ⟨x, hx⟩ := hin
  have outside : ¬ univ ⊆ S := fun h => proper (subset_antisymm (subset_univ _) h)
  obtain ⟨y, _, hy⟩ := not_subset.mp outside
  exact ⟨x, y, fun same => hy (same.mp hx)⟩

private theorem proper_class {P : Setoid V} (sep : Separated P) (pivot : V) :
    members P pivot ≠ univ := by
  intro all
  obtain ⟨x, y, different⟩ := sep
  have relates (v : V) : P.r v pivot := by
    apply mem_members.mp
    rw [all]
    exact mem_univ v
  exact different (P.iseqv.trans (relates x) (P.iseqv.symm (relates y)))

private theorem nontrivial_of_between {Q C P : Setoid V} (hQ : Q ≤ C) (hP : C ≤ P)
    (sep : Separated P) (nontrivial : Nontrivial Q) : Nontrivial C := by
  obtain ⟨x, y, different, together⟩ := nontrivial.2
  exact ⟨separated_of_le hP sep, ⟨x, y, different, hQ together⟩⟩

/-- Testing the bipartitions that contain a fixed pivot detects every nontrivial solution
with a lower size bound, using only one canonical refinement per bipartition. -/
theorem seed_search_iff (weight : V → V → R) (pivot : V) (minimum : ℕ) :
    (∃ Q : Setoid V, AlmostEquitable weight Q ∧ Nontrivial Q ∧ LowerSize minimum Q) ↔
      ∃ S : Finset V, pivot ∈ S ∧ S ≠ univ ∧
        Nontrivial (coarsest weight (splitBy S)) ∧ LowerSize minimum (coarsest weight (splitBy S)) := by
  constructor
  · rintro ⟨Q, eqQ, nontrivial, size⟩
    let S := members Q pivot
    have inside : pivot ∈ S := mem_members.mpr (Q.iseqv.refl pivot)
    have proper : S ≠ univ := proper_class nontrivial.1 pivot
    have h : Q ≤ coarsest weight (splitBy S) :=
      (coarsest_spec weight (splitBy S)).2.2 Q eqQ (le_split_members Q pivot)
    exact ⟨S, inside, proper,
      nontrivial_of_between h (coarsest_le weight _) (separated_split ⟨pivot, inside⟩ proper) nontrivial,
      lowerSize_of_le h size⟩
  · rintro ⟨S, _, _, nontrivial, size⟩
    exact ⟨coarsest weight (splitBy S), coarsest_equitable weight _, nontrivial, size⟩

theorem strict_cut (P : Setoid V) {x : V} {S : Finset V}
    (nonempty : S.Nonempty) (proper : S ⊂ members P x) : P ⊓ splitBy S < P := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro eq
  obtain ⟨v, hv⟩ := nonempty
  have not_all : ¬ members P x ⊆ S := fun reverse => proper.ne (subset_antisymm proper.le reverse)
  obtain ⟨w, hw, outside⟩ := not_subset.mp not_all
  have same : P.r v w :=
    P.iseqv.trans (mem_members.mp (proper.le hv)) (P.iseqv.symm (mem_members.mp hw))
  have not_cut : (P ⊓ splitBy S).r v w := by rw [eq]; exact same
  exact outside (not_cut.2.mp hv)

/-- An oversized class has a proper cut compatible with any successful finer partition. -/
theorem oversize_cut {Q P : Setoid V} (h : Q ≤ P) {maximum : ℕ}
    (size : UpperSize maximum Q) (x : V) (large : maximum < (members P x).card) :
    ∃ S : Finset V, S.Nonempty ∧ S ⊂ members P x ∧ Q ≤ P ⊓ splitBy S := by
  have lt_size := (size x).trans_lt large
  have proper : members Q x ⊂ members P x := by
    apply lt_of_le_of_ne (members_subset h x)
    intro eq
    rw [eq] at lt_size
    exact (lt_irrefl _) lt_size
  exact ⟨members Q x, ⟨x, mem_members.mpr (Q.iseqv.refl x)⟩, proper, le_inf h (le_split_members Q x)⟩

/-- Finite search tree after an initial separating cut. A branch cuts an oversized class. -/
noncomputable def boundedSearch (weight : V → V → R) (minimum maximum : ℕ) :
    ℕ → Setoid V → Prop
  | 0, P => Fits minimum maximum (coarsest weight P)
  | fuel + 1, P =>
    let C := coarsest weight P
    Fits minimum maximum C ∨
      (LowerSize minimum C ∧ ∃ x, maximum < (members C x).card ∧
        ∃ S : Finset V, S.Nonempty ∧ S ⊂ members C x ∧
          boundedSearch weight minimum maximum fuel (C ⊓ splitBy S))

theorem boundedSearch_sound (weight : V → V → R) (minimum maximum fuel : ℕ)
    (P : Setoid V) (found : boundedSearch weight minimum maximum fuel P) :
    ∃ Q : Setoid V, Q ≤ P ∧ AlmostEquitable weight Q ∧ Fits minimum maximum Q := by
  induction fuel generalizing P with
  | zero => exact ⟨coarsest weight P, coarsest_le weight P, coarsest_equitable weight P, found⟩
  | succ fuel ih =>
    rcases found with solved | ⟨_, _, _, S, _, _, branch⟩
    · exact ⟨coarsest weight P, coarsest_le weight P, coarsest_equitable weight P, solved⟩
    · obtain ⟨Q, sub, stable, size⟩ := ih (coarsest weight P ⊓ splitBy S) branch
      exact ⟨Q, sub.trans (inf_le_left.trans (coarsest_le weight P)), stable, size⟩

theorem boundedSearch_complete (weight : V → V → R) (minimum maximum fuel : ℕ)
    (P Q : Setoid V) (budget : Fintype.card V - blockCount P ≤ fuel) (sep : Separated P)
    (sub : Q ≤ P) (eqQ : AlmostEquitable weight Q) (size : Fits minimum maximum Q) :
    boundedSearch weight minimum maximum fuel P := by
  induction fuel generalizing P with
  | zero =>
    let C := coarsest weight P
    have Q_C : Q ≤ C := (coarsest_spec weight P).2.2 Q eqQ sub
    have C_P : C ≤ P := coarsest_le weight P
    have nontrivial := nontrivial_of_between Q_C C_P sep size.1
    have large_enough := lowerSize_of_le Q_C size.2.1
    have small_enough : UpperSize maximum C := by
      intro x
      by_contra! excess
      obtain ⟨S, nonempty, proper, _⟩ := oversize_cut Q_C size.2.2 x excess
      have grows := blockCount_lt_of_lt (strict_cut C nonempty proper)
      have cap := blockCount_le_size (C ⊓ splitBy S)
      have not_fewer := blockCount_le_of_le C_P
      omega
    exact ⟨nontrivial, large_enough, small_enough⟩
  | succ fuel ih =>
    let C := coarsest weight P
    have Q_C : Q ≤ C := (coarsest_spec weight P).2.2 Q eqQ sub
    have C_P : C ≤ P := coarsest_le weight P
    have nontrivial := nontrivial_of_between Q_C C_P sep size.1
    have large_enough := lowerSize_of_le Q_C size.2.1
    by_cases small_enough : UpperSize maximum C
    · exact Or.inl ⟨nontrivial, large_enough, small_enough⟩
    · have oversized : ∃ x, maximum < (members C x).card := by
        simpa only [UpperSize, not_forall, not_le] using small_enough
      obtain ⟨x, excess⟩ := oversized
      obtain ⟨S, nonempty, proper, Q_D⟩ := oversize_cut Q_C size.2.2 x excess
      let D := C ⊓ splitBy S
      have D_P : D ≤ P := inf_le_left.trans C_P
      have grows : blockCount C < blockCount D :=
        blockCount_lt_of_lt (strict_cut C nonempty proper)
      have not_fewer := blockCount_le_of_le C_P
      have next_budget : Fintype.card V - blockCount D ≤ fuel := by omega
      exact Or.inr ⟨large_enough, x, excess, S, nonempty, proper,
        ih D next_budget (separated_of_le D_P sep) Q_D⟩

/-- A complete finite search with simultaneous lower and upper cell-size bounds. -/
theorem bounded_search_iff (weight : V → V → R) (pivot : V) (minimum maximum : ℕ) :
    (∃ Q : Setoid V, AlmostEquitable weight Q ∧ Fits minimum maximum Q) ↔
      ∃ S : Finset V, pivot ∈ S ∧ S ≠ univ ∧
        boundedSearch weight minimum maximum
          (Fintype.card V - blockCount (splitBy S)) (splitBy S) := by
  constructor
  · rintro ⟨Q, eqQ, size⟩
    let S := members Q pivot
    have inside : pivot ∈ S := mem_members.mpr (Q.iseqv.refl pivot)
    have proper : S ≠ univ := proper_class size.1.1 pivot
    exact ⟨S, inside, proper, boundedSearch_complete weight minimum maximum _ (splitBy S) Q
      le_rfl (separated_split ⟨pivot, inside⟩ proper) (le_split_members Q pivot) eqQ size⟩
  · rintro ⟨S, _, _, found⟩
    obtain ⟨Q, _, eqQ, size⟩ := boundedSearch_sound weight minimum maximum _ (splitBy S) found
    exact ⟨Q, eqQ, size⟩

end MO122340.Refinement

#print axioms MO122340.Refinement.step_preserves
#print axioms MO122340.Refinement.blockCount_lt_of_lt
#print axioms MO122340.Refinement.coarsest_spec
#print axioms MO122340.Refinement.seed_search_iff
#print axioms MO122340.Refinement.bounded_search_iff
