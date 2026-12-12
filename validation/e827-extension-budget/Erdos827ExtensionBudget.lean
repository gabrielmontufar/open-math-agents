import Mathlib

/-! Counting exterior matches and internal radius collisions on a five-point face. -/

open Finset
open scoped BigOperators Classical

namespace Erdos827.ExtensionBudget

abbrev Slot (V : Type) := Finset V × V

noncomputable def slots {V : Type} [DecidableEq V] (face : Finset V) : Finset (Slot V) :=
  (face.powersetCard 2).biUnion (fun chord => (face \ chord).image (Prod.mk chord))

theorem mem_slots {V : Type} [DecidableEq V] {face : Finset V} {s : Slot V} :
    s ∈ slots face ↔ s.1 ∈ face.powersetCard 2 ∧ s.2 ∈ face \ s.1 := by
  constructor
  · intro hs
    obtain ⟨e, he, h⟩ := mem_biUnion.mp hs
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    exact ⟨he,hz⟩
  · rintro ⟨he,hz⟩
    exact mem_biUnion.mpr ⟨s.1, he, mem_image.mpr ⟨s.2,hz,rfl⟩⟩

theorem slots_card {V : Type} [DecidableEq V] {face : Finset V} (five : face.card = 5) :
    (slots face).card = 30 := by
  have disjoint_parts : (↑(face.powersetCard 2) : Set (Finset V)).PairwiseDisjoint
      (fun chord => (face \ chord).image (Prod.mk chord)) := by
    intro e he f hf different
    apply Finset.disjoint_left.mpr
    intro s h₁ h₂
    obtain ⟨a, _, ha⟩ := mem_image.mp h₁
    obtain ⟨b, _, hb⟩ := mem_image.mp h₂
    exact different (congrArg Prod.fst (ha.trans hb.symm))
  have parts_card (e : Finset V) (he : e ∈ face.powersetCard 2) :
      ((face \ e).image (Prod.mk e)).card = 3 := by
    obtain ⟨esub, esize⟩ := mem_powersetCard.mp he
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      card_sdiff_of_subset esub, five, esize]
  rw [slots, card_biUnion disjoint_parts, sum_const_nat parts_card, card_powersetCard, five]
  decide

def ChordCap {V C : Type} [DecidableEq V] (face external : Finset V)
    (color : Finset V → V → C) : Prop :=
  ∀ e ∈ face.powersetCard 2, ∀ a b c : V,
    a ∈ (face ∪ external) \ e → b ∈ (face ∪ external) \ e →
    c ∈ (face ∪ external) \ e → a ≠ b → a ≠ c → b ≠ c →
    color e a = color e b → color e a = color e c → False

noncomputable def internalSlots {V C : Type} [DecidableEq V]
    (face : Finset V) (color : Finset V → V → C) (Q : Finset V) : Finset (Slot V) :=
  (slots face).filter (fun s => ∃ w ∈ face \ s.1, w ≠ s.2 ∧
    color s.1 s.2 = color s.1 w ∧ Q = insert w (insert s.2 s.1))

private theorem in_left_universe {V : Type} [DecidableEq V] {face external e : Finset V}
    {z : V} (hz : z ∈ face \ e) : z ∈ (face ∪ external) \ e :=
  mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩

private theorem in_right_universe {V : Type} [DecidableEq V] {face external e : Finset V}
    {z : V} (hz : z ∈ external) (he : z ∉ e) : z ∈ (face ∪ external) \ e :=
  mem_sdiff.mpr ⟨mem_union_right _ hz, he⟩

private theorem collision_pair_subset {V C : Type} [DecidableEq V]
    {face e Q : Finset V} {color : Finset V → V → C} {a b : V}
    (he : e ∈ face.powersetCard 2) (ha : a ∈ face \ e) (hb : b ∈ face \ e)
    (hne : a ≠ b) (equal : color e a = color e b)
    (shape : Q = insert b (insert a e)) :
    ({(e,a), (e,b)} : Finset (Slot V)) ⊆ internalSlots face color Q := by
  intro s hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact mem_filter.mpr ⟨mem_slots.mpr ⟨he,ha⟩, b,hb,hne.symm,equal,shape⟩
  · exact mem_filter.mpr ⟨mem_slots.mpr ⟨he,hb⟩, a,ha,hne,equal.symm,
      shape.trans (insert_comm _ _ _)⟩

theorem two_internal_slots {V C : Type} [DecidableEq V]
    {face e Q : Finset V} {color : Finset V → V → C} {a b : V}
    (he : e ∈ face.powersetCard 2) (ha : a ∈ face \ e) (hb : b ∈ face \ e)
    (hne : a ≠ b) (equal : color e a = color e b)
    (shape : Q = insert b (insert a e)) : 2 ≤ (internalSlots face color Q).card := by
  have hcard := card_le_card (collision_pair_subset he ha hb hne equal shape)
  rw [card_pair (fun h => hne (congrArg Prod.snd h))] at hcard
  exact hcard

theorem four_internal_slots {V C : Type} [DecidableEq V]
    {face e f Q : Finset V} {color : Finset V → V → C} {a b c d : V}
    (he : e ∈ face.powersetCard 2) (hf : f ∈ face.powersetCard 2) (distinct : e ≠ f)
    (ha : a ∈ face \ e) (hb : b ∈ face \ e) (hc : c ∈ face \ f) (hd : d ∈ face \ f)
    (ne₁ : a ≠ b) (ne₂ : c ≠ d) (eq₁ : color e a = color e b) (eq₂ : color f c = color f d)
    (shape₁ : Q = insert b (insert a e)) (shape₂ : Q = insert d (insert c f)) :
    4 ≤ (internalSlots face color Q).card := by
  let first : Finset (Slot V) := {(e,a),(e,b)}
  let second : Finset (Slot V) := {(f,c),(f,d)}
  have disjoint : Disjoint first second := by
    apply Finset.disjoint_left.mpr
    intro s hs₁ hs₂
    have ef₁ : s.1 = e := by
      simp only [first,mem_insert,mem_singleton] at hs₁
      rcases hs₁ with rfl | rfl <;> rfl
    have ef₂ : s.1 = f := by
      simp only [second,mem_insert,mem_singleton] at hs₂
      rcases hs₂ with rfl | rfl <;> rfl
    exact distinct (ef₁.symm.trans ef₂)
  have first_two : first.card = 2 := card_pair (fun h => ne₁ (congrArg Prod.snd h))
  have second_two : second.card = 2 := card_pair (fun h => ne₂ (congrArg Prod.snd h))
  have hc := card_le_card (union_subset
    (collision_pair_subset he ha hb ne₁ eq₁ shape₁)
    (collision_pair_subset hf hc hd ne₂ eq₂ shape₂))
  change (first ∪ second).card ≤ _ at hc
  rwa [card_union_of_disjoint disjoint, first_two, second_two] at hc

/-- The same old chord-point slot cannot pay for two different exterior vertices or
for both an exterior vertex and an internal radius collision. -/
theorem extension_collision_budget {V C : Type} [DecidableEq V]
    {face external : Finset V} (five : face.card = 5) (separate : Disjoint face external)
    (color : Finset V → V → C) (cap : ChordCap face external color)
    (witness : ∀ x ∈ external, ∃ s ∈ slots face, x ∉ s.1 ∧ color s.1 s.2 = color s.1 x)
    (quads : Finset (Finset V)) :
    external.card + ∑ Q ∈ quads, (internalSlots face color Q).card ≤ 30 := by
  classical
  let place (x : {x // x ∈ external}) : Slot V := (witness x.1 x.2).choose
  have place_spec (x : {x // x ∈ external}) :
      place x ∈ slots face ∧ x.1 ∉ (place x).1 ∧ color (place x).1 (place x).2 = color (place x).1 x.1 :=
    (witness x.1 x.2).choose_spec
  have place_inj : Function.Injective place := by
    intro x y eq
    apply Subtype.ext
    by_contra different
    obtain ⟨hs, hx, hc₁⟩ := place_spec x
    have hy_spec := place_spec y
    rw [← eq] at hy_spec
    obtain ⟨_, hy, hc₂⟩ := hy_spec
    have parts := mem_slots.mp hs
    have old : (place x).2 ∈ face := (mem_sdiff.mp parts.2).1
    exact cap (place x).1 parts.1 (place x).2 x.1 y.1
      (in_left_universe parts.2) (in_right_universe x.2 hx) (in_right_universe y.2 hy)
      (fun h => Finset.disjoint_left.mp separate old (h ▸ x.2))
      (fun h => Finset.disjoint_left.mp separate old (h ▸ y.2)) different hc₁ hc₂
  let exterior := external.attach.image place
  have exterior_card : exterior.card = external.card := by
    change (external.attach.image place).card = external.card
    rw [card_image_of_injective _ place_inj, card_attach]
  have internal_disjoint : (quads : Set (Finset V)).PairwiseDisjoint (internalSlots face color) := by
    intro Q hQ R hR different
    apply Finset.disjoint_left.mpr
    intro s hsQ hsR
    obtain ⟨old, a, ha, haz, hca, eqQ⟩ := mem_filter.mp hsQ
    obtain ⟨_, b, hb, hbz, hcb, eqR⟩ := mem_filter.mp hsR
    have parts := mem_slots.mp old
    have same : a = b := by
      by_contra ne
      exact cap s.1 parts.1 s.2 a b (in_left_universe parts.2)
        (in_left_universe ha) (in_left_universe hb) haz.symm hbz.symm ne hca hcb
    exact different (eqQ.trans (same ▸ eqR.symm))
  let inside := quads.biUnion (internalSlots face color)
  have interior_exterior : Disjoint exterior inside := by
    apply Finset.disjoint_left.mpr
    intro s hs hs'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hs
    obtain ⟨Q, hQ, hmem⟩ := mem_biUnion.mp hs'
    obtain ⟨_, y, hy, hyz, old_equal, _⟩ := mem_filter.mp hmem
    obtain ⟨spec,hx,new_equal⟩ := place_spec x
    have parts := mem_slots.mp spec
    have x_ne_z : (place x).2 ≠ x.1 :=
      fun h => Finset.disjoint_left.mp separate (mem_sdiff.mp parts.2).1 (h ▸ x.2)
    have x_ne_y : y ≠ x.1 :=
      fun h => Finset.disjoint_left.mp separate (mem_sdiff.mp hy).1 (h ▸ x.2)
    exact cap (place x).1 parts.1 (place x).2 y x.1
      (in_left_universe parts.2) (in_left_universe hy) (in_right_universe x.2 hx)
      hyz.symm x_ne_z x_ne_y old_equal new_equal
  have union_inside : exterior ∪ inside ⊆ slots face := by
    apply union_subset
    · intro s hs
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      exact (place_spec x).1
    · intro s hs
      obtain ⟨Q, hQ, hmem⟩ := mem_biUnion.mp hs
      exact (mem_filter.mp hmem).1
  have total := card_le_card union_inside
  rw [card_union_of_disjoint interior_exterior, exterior_card, slots_card five] at total
  change external.card + (quads.biUnion (internalSlots face color)).card ≤ 30 at total
  rwa [card_biUnion internal_disjoint] at total

theorem extension_bounds {V C : Type} [DecidableEq V]
    {face external : Finset V} (five : face.card = 5) (separate : Disjoint face external)
    (color : Finset V → V → C) (cap : ChordCap face external color)
    (witness : ∀ x ∈ external, ∃ s ∈ slots face, x ∉ s.1 ∧ color s.1 s.2 = color s.1 x)
    (bad rich : Finset (Finset V)) (rich_sub : rich ⊆ bad)
    (two : ∀ Q ∈ bad, 2 ≤ (internalSlots face color Q).card)
    (four : ∀ Q ∈ rich, 4 ≤ (internalSlots face color Q).card) :
    external.card + 2*bad.card + 2*rich.card ≤ 30 := by
  classical
  have counts := extension_collision_budget five separate color cap witness bad
  have bound : 2*bad.card+2*rich.card ≤ ∑ Q ∈ bad, (internalSlots face color Q).card := by
    have inner : ∀ Q ∈ bad, (2 + if Q ∈ rich then 2 else 0) ≤ (internalSlots face color Q).card := by
      intro Q hQ
      by_cases h : Q ∈ rich
      · simpa [h] using four Q h
      · simpa [h] using two Q hQ
    have rich_filter : bad.filter (fun Q => Q ∈ rich) = rich := by
      ext Q
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨rich_sub h,h⟩⟩
    calc
      _ = ∑ Q ∈ bad, (2 + if Q ∈ rich then 2 else 0) := by
        rw [sum_add_distrib, ← sum_filter, rich_filter]
        simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum inner
  omega

end Erdos827.ExtensionBudget

#print axioms Erdos827.ExtensionBudget.two_internal_slots
#print axioms Erdos827.ExtensionBudget.four_internal_slots
#print axioms Erdos827.ExtensionBudget.extension_collision_budget
#print axioms Erdos827.ExtensionBudget.extension_bounds
