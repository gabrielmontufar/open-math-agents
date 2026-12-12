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

theorem step_le (weight : V → V → R) (P : Setoid V) : step weight P ≤ P :=
  fun h => h.1

theorem step_eq_self_iff (weight : V → V → R) (P : Setoid V) :
    step weight P = P ↔ AlmostEquitable weight P := by
  constructor
  · intro eq x y together
    have h : (step weight P).r x y := by rw [eq]; exact together
    exact h.2
  · intro h
    exact le_antisymm (step_le weight P) (fun together => ⟨together, h together⟩)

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

end MO122340.Refinement

#print axioms MO122340.Refinement.step_preserves
#print axioms MO122340.Refinement.blockCount_lt_of_lt
#print axioms MO122340.Refinement.coarsest_spec
