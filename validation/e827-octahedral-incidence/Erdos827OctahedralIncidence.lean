import Mathlib

open scoped BigOperators

namespace Erdos827OctahedralIncidence

def MidpointFree {V : Type} [AddCommGroup V] (points : Finset V) : Prop :=
  ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
    a ≠ b → b ≠ c → a ≠ c → a + c ≠ b + b

theorem midpoint_free_of_noncollinear (points : Finset (ℝ × ℝ))
    (position : ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
      a ≠ b → b ≠ c → a ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    MidpointFree points := by
  intro a ha b hb c hc hab hbc hac eq
  have hx : a.1 + c.1 = b.1 + b.1 := congrArg Prod.fst eq
  have hy : a.2 + c.2 = b.2 + b.2 := congrArg Prod.snd eq
  have dx : c.1 - a.1 = 2 * (b.1 - a.1) := by linarith only [hx]
  have dy : c.2 - a.2 = 2 * (b.2 - a.2) := by linarith only [hy]
  apply position a ha b hb c hc hab hbc hac
  rw [dx, dy]
  ring

theorem planar_double_cancel (p : ℝ × ℝ) (zero : p + p = 0) : p = 0 := by
  apply Prod.ext
  · have hx : p.1 + p.1 = 0 := congrArg Prod.fst zero
    change p.1 = 0
    linarith only [hx]
  · have hy : p.2 + p.2 = 0 := congrArg Prod.snd zero
    change p.2 = 0
    linarith only [hy]

private theorem filter_card_bound {A V : Type} [DecidableEq V]
    (source : Finset A) (face : Finset V) (extra : V) (f : A → V)
    (injective : Function.Injective f)
    (maps : ∀ a ∈ source, f a ∈ insert extra face) :
    source.card ≤ (source.filter (fun a => f a ∈ face)).card + 1 := by
  classical
  let outside := source.filter (fun a => f a ∉ face)
  have image_bound : outside.image f ⊆ ({extra} : Finset V) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ha_source, ha_outside⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (maps a ha_source)).resolve_right ha_outside)
  have outside_bound := Finset.card_le_card image_bound
  rw [Finset.card_image_of_injective outside injective, Finset.card_singleton] at outside_bound
  have split_source : source.filter (fun a => f a ∈ face) ∪ outside = source := by
    ext a
    by_cases h : f a ∈ face <;> simp [outside, h]
  have bound := Finset.card_union_le (source.filter (fun a => f a ∈ face)) outside
  rw [split_source] at bound
  omega

private theorem reflection_injective {V : Type} [AddCommGroup V] (s : V) :
    Function.Injective (fun x => s - x) := by
  intro x y h
  calc
    x = s - (s - x) := by abel
    _ = s - (s - y) := congrArg (fun v => s - v) h
    _ = y := by abel

theorem unique_symmetric_extension {V : Type} [AddCommGroup V] [DecidableEq V]
    (face : Finset V) (five : face.card = 5) (no_midpoint : MidpointFree face)
    (cancel_double : ∀ v : V, v + v = 0 → v = 0) {x y s t : V}
    (hx : x ∉ face) (hy : y ∉ face)
    (symmetry_x : ∀ p ∈ insert x face, s - p ∈ insert x face)
    (symmetry_y : ∀ p ∈ insert y face, t - p ∈ insert y face) :
    x = y := by
  by_cases centers : s = t
  · subst t
    by_contra different
    have fixed (u v : V) (different' : u ≠ v) (hu : u ∉ face)
        (own : ∀ p ∈ insert u face, s - p ∈ insert u face)
        (other : ∀ p ∈ insert v face, s - p ∈ insert v face) :
        s - u = u := by
      rcases Finset.mem_insert.mp (own u (Finset.mem_insert_self u face)) with h | h
      · exact h
      have back := other (s - u) (Finset.mem_insert_of_mem h)
      have twice : s - (s - u) = u := by abel
      rw [twice] at back
      exact False.elim (different' ((Finset.mem_insert.mp back).resolve_right hu))
    have fx := fixed x y different hx symmetry_x symmetry_y
    have fy := fixed y x (Ne.symm different) hy symmetry_y symmetry_x
    have hxs : x + x = s := by
      calc
        x + x = (s - x) + x := by rw [fx]
        _ = s := by abel
    have hys : y + y = s := by
      calc
        y + y = (s - y) + y := by rw [fy]
        _ = s := by abel
    apply different
    apply sub_eq_zero.mp
    apply cancel_double
    calc
      (x - y) + (x - y) = (x + x) - (y + y) := by abel
      _ = 0 := by rw [hxs, hys, sub_self]
  · let reflection (a : V) := s - a
    let shift (a : V) := t - (s - a)
    let inside := face.filter (fun a => reflection a ∈ face)
    let twice_inside := inside.filter (fun a => shift a ∈ face)
    have shift_injective : Function.Injective shift :=
      (reflection_injective t).comp (reflection_injective s)
    have first_count : face.card ≤ inside.card + 1 :=
      filter_card_bound face face x reflection (reflection_injective s)
        (fun a ha => symmetry_x a (Finset.mem_insert_of_mem ha))
    have second_count : inside.card ≤ twice_inside.card + 1 :=
      filter_card_bound inside face y shift shift_injective
        (fun a ha => symmetry_y (reflection a)
          (Finset.mem_insert_of_mem (Finset.mem_filter.mp ha).2))
    have twice_subset : twice_inside ⊆ face := by
      intro a ha
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have image_subset : twice_inside.image shift ⊆ face := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hb).2
    have hUnion := Finset.card_le_card (Finset.union_subset twice_subset image_subset)
    have hCard := Finset.card_union_add_card_inter twice_inside (twice_inside.image shift)
    rw [Finset.card_image_of_injective twice_inside shift_injective] at hCard
    have positive : 0 < (twice_inside ∩ twice_inside.image shift).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp positive
    obtain ⟨hb_inside, hb_image⟩ := Finset.mem_inter.mp hb
    obtain ⟨a, ha_inside, rfl⟩ := Finset.mem_image.mp hb_image
    have one_step (a : V) : shift a ≠ a := by
      intro h
      apply centers
      symm
      calc
        t = shift a + (s - a) := by dsimp [shift]; abel
        _ = a + (s - a) := by rw [h]
        _ = s := by abel
    have two_steps (a : V) : shift (shift a) ≠ a := by
      intro h
      apply centers
      symm
      apply sub_eq_zero.mp
      apply cancel_double
      calc
        (t - s) + (t - s) = shift (shift a) - a := by dsimp [shift]; abel
        _ = 0 := by rw [h, sub_self]
    exact False.elim (no_midpoint a (twice_subset ha_inside)
      (shift a) (twice_subset hb_inside) (shift (shift a)) ((Finset.mem_filter.mp hb_inside).2)
      (Ne.symm (one_step a)) (Ne.symm (one_step (shift a))) (Ne.symm (two_steps a))
      (by dsimp [shift]; abel))

private theorem six_from_five {V : Type} [DecidableEq V] {face whole : Finset V}
    (five : face.card = 5) (six : whole.card = 6) (contained : face ⊆ whole) :
    ∃ x ∉ face, whole = insert x face := by
  have difference_card : (whole \ face).card = 1 := by
    rw [Finset.card_sdiff_of_subset contained, five, six]
  obtain ⟨x, difference⟩ := Finset.card_eq_one.mp difference_card
  have x_in : x ∈ whole \ face := by rw [difference]; simp
  refine ⟨x, (Finset.mem_sdiff.mp x_in).2, ?_⟩
  ext a
  constructor
  · intro ha
    by_cases h : a ∈ face
    · exact Finset.mem_insert_of_mem h
    have ha_diff : a ∈ whole \ face := Finset.mem_sdiff.mpr ⟨ha, h⟩
    rw [difference] at ha_diff
    exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ha_diff))
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact (Finset.mem_sdiff.mp x_in).1
    · exact contained h

theorem symmetric_faces_unique {V : Type} [AddCommGroup V] [DecidableEq V]
    {face A B : Finset V} (five : face.card = 5)
    (no_midpoint : MidpointFree face) (cancel_double : ∀ v : V, v + v = 0 → v = 0)
    (sixA : A.card = 6) (sixB : B.card = 6) (hA : face ⊆ A) (hB : face ⊆ B)
    (symA : ∃ s : V, ∀ a ∈ A, s - a ∈ A)
    (symB : ∃ s : V, ∀ b ∈ B, s - b ∈ B) :
    A = B := by
  obtain ⟨x, hx, rfl⟩ := six_from_five five sixA hA
  obtain ⟨y, hy, rfl⟩ := six_from_five five sixB hB
  obtain ⟨s, symmetry_x⟩ := symA
  obtain ⟨t, symmetry_y⟩ := symB
  rw [unique_symmetric_extension face five no_midpoint cancel_double hx hy symmetry_x symmetry_y]

abbrev SignChoice := Fin 3 → Bool

def signCode (choice : SignChoice) : ℕ :=
  (if choice 0 then 1 else 0) + (if choice 1 then 2 else 0) + (if choice 2 then 4 else 0)

def agreements (a b : SignChoice) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => a i = b i)

def signPairs : Finset (SignChoice × SignChoice) :=
  Finset.univ.filter (fun p => (agreements p.1 p.2).card = 1 ∧ signCode p.1 < signCode p.2)

theorem signPairs_card : signPairs.card = 12 := by decide

def transversal {V : Type} [DecidableEq V] (label : Fin 3 × Bool → V)
    (a : SignChoice) : Finset V :=
  (Finset.univ : Finset (Fin 3)).image (fun i => label (i, a i))

theorem transversal_card {V : Type} [DecidableEq V] {label : Fin 3 × Bool → V}
    (injective : Function.Injective label) (a : SignChoice) :
    (transversal label a).card = 3 := by
  have input_injective : Function.Injective (fun i : Fin 3 => label (i, a i)) :=
    fun _ _ h => congrArg Prod.fst (injective h)
  calc
    (transversal label a).card = (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_image_of_injective _ input_injective
    _ = 3 := by simp

theorem transversal_injective {V : Type} [DecidableEq V] {label : Fin 3 × Bool → V}
    (injective : Function.Injective label) : Function.Injective (transversal label) := by
  intro a b h
  funext i
  have memA : label (i, a i) ∈ transversal label a :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [h] at memA
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp memA
  have eq := injective hj
  have hji : j = i := congrArg Prod.fst eq
  subst j
  exact (congrArg Prod.snd eq).symm

theorem inter_transversals_card {V : Type} [DecidableEq V] {label : Fin 3 × Bool → V}
    (injective : Function.Injective label) (a b : SignChoice) :
    (transversal label a ∩ transversal label b).card = (agreements a b).card := by
  have inter_eq : transversal label a ∩ transversal label b =
      (agreements a b).image (fun i => label (i, a i)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
      have eq := injective (hi.trans hj.symm)
      have hij : i = j := congrArg Prod.fst eq
      subst j
      have bit : a i = b i := congrArg Prod.snd eq
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit⟩, hi⟩
    · intro hp
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hp
      have bit : a i = b i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi_eq⟩,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [← bit, hi_eq]⟩⟩
  have input_injective : Function.Injective (fun i : Fin 3 => label (i, a i)) :=
    fun _ _ eq => congrArg Prod.fst (injective eq)
  rw [inter_eq, Finset.card_image_of_injective _ input_injective]

def trianglePair {V : Type} [DecidableEq V] (label : Fin 3 × Bool → V)
    (p : SignChoice × SignChoice) : Finset (Finset V) :=
  {transversal label p.1, transversal label p.2}

def witnesses {V : Type} [DecidableEq V] (label : Fin 3 × Bool → V) :
    Finset (Finset (Finset V)) :=
  signPairs.image (trianglePair label)

theorem witnesses_card {V : Type} [DecidableEq V] {label : Fin 3 × Bool → V}
    (injective : Function.Injective label) : (witnesses label).card = 12 := by
  let ti := transversal_injective injective
  have distinct_pairs : Set.InjOn (trianglePair label) (↑signPairs : Set (SignChoice × SignChoice)) := by
    intro p hp q hq eq
    have hp_order := ((Finset.mem_filter.mp hp).2).2
    have hq_order := ((Finset.mem_filter.mp hq).2).2
    have h₁ : transversal label p.1 ∈ trianglePair label q := by
      rw [← eq]
      simp [trianglePair]
    have h₂ : transversal label p.2 ∈ trianglePair label q := by
      rw [← eq]
      simp [trianglePair]
    simp only [trianglePair, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · have hsame : p.1 = p.2 := ti (h₁.trans h₂.symm)
      rw [hsame] at hp_order
      omega
    · exact Prod.ext (ti h₁) (ti h₂)
    · rw [ti h₁, ti h₂] at hp_order
      omega
    · have hsame : p.1 = p.2 := ti (h₁.trans h₂.symm)
      rw [hsame] at hp_order
      omega
  rw [witnesses, Finset.card_image_of_injOn distinct_pairs, signPairs_card]

theorem witnesses_spec {V R : Type} [DecidableEq V] {label : Fin 3 × Bool → V}
    (injective : Function.Injective label)
    (radius : Finset V → R) (common : R)
    (octahedral : ∀ a, radius (transversal label a) = common)
    {w : Finset (Finset V)} (member : w ∈ witnesses label) :
    ∃ A B : Finset V, w = {A, B} ∧ A.card = 3 ∧ B.card = 3 ∧
      (A ∩ B).card = 1 ∧ (A ∪ B).card = 5 ∧ radius A = radius B := by
  obtain ⟨p, hp, hw⟩ := Finset.mem_image.mp member
  let A := transversal label p.1
  let B := transversal label p.2
  have hA : A.card = 3 := transversal_card injective _
  have hB : B.card = 3 := transversal_card injective _
  have hi : (A ∩ B).card = 1 :=
    (inter_transversals_card injective p.1 p.2).trans ((Finset.mem_filter.mp hp).2).1
  have hu : (A ∪ B).card = 5 := by
    have hc := Finset.card_union_add_card_inter A B
    omega
  exact ⟨A, B, hw.symm, hA, hB, hi, hu,
    (octahedral p.1).trans (octahedral p.2).symm⟩

theorem complete_witness_budget {V W : Type} [AddCommGroup V]
    [DecidableEq V] [DecidableEq W]
    (complete : Finset (Finset V)) (family : Finset V → Finset W)
    (target : Finset W) (carrier : W → Finset V)
    (cancel_double : ∀ v : V, v + v = 0 → v = 0)
    (shape : ∀ A ∈ complete,
      A.card = 6 ∧ MidpointFree A ∧ ∃ s : V, ∀ a ∈ A, s - a ∈ A)
    (count : ∀ A ∈ complete, 12 ≤ (family A).card)
    (valid : ∀ A ∈ complete, ∀ w ∈ family A,
      (carrier w).card = 5 ∧ carrier w ⊆ A ∧ w ∈ target) :
    12 * complete.card ≤ target.card := by
  have disjoint_witnesses : (↑complete : Set (Finset V)).PairwiseDisjoint family := by
    intro A hA B hB different
    apply Finset.disjoint_left.mpr
    intro w hwA hwB
    obtain ⟨five, coverA, _⟩ := valid A hA w hwA
    obtain ⟨_, coverB, _⟩ := valid B hB w hwB
    obtain ⟨sixA, no_midpoint, symmetryA⟩ := shape A hA
    obtain ⟨sixB, _, symmetryB⟩ := shape B hB
    have no_midpoint_face : MidpointFree (carrier w) := by
      intro a ha b hb c hc
      exact no_midpoint a (coverA ha) b (coverA hb) c (coverA hc)
    exact different (symmetric_faces_unique five no_midpoint_face cancel_double
      sixA sixB coverA coverB symmetryA symmetryB)
  have union_subset : complete.biUnion family ⊆ target := by
    intro w hw
    obtain ⟨A, hA, hmem⟩ := Finset.mem_biUnion.mp hw
    exact (valid A hA w hmem).2.2
  calc
    12 * complete.card = ∑ _A ∈ complete, (12 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ A ∈ complete, (family A).card := Finset.sum_le_sum count
    _ = (complete.biUnion family).card := (Finset.card_biUnion disjoint_witnesses).symm
    _ ≤ target.card := Finset.card_le_card union_subset

theorem deficit_with_octahedral_sets (D P H Q T X F K complete incidences : ℕ)
    (triangles : T = Q + P + 5 * H)
    (deficit : 2 * T + D = 22644)
    (budget : 8 * X + 12 * F + 20 * K + 458 * D + 596 * P + 2980 * H ≤ 5802192)
    (degree_three : 4 * Q ≤ incidences + 15540 + 2 * X + 12 * F)
    (complete_charge : incidences ≤ 20 * complete)
    (distinct_pairs : 12 * complete ≤ K) :
    3 * (456 * D + 592 * P + 2960 * H) + 18 * X + 55 * K ≤ 17317332 := by
  omega

theorem complete_sets_at_boundary {D P H X K complete : ℕ}
    (budget : 3 * (456 * D + 592 * P + 2960 * H) + 18 * X + 55 * K ≤ 17317332)
    (distinct_pairs : 12 * complete ≤ K) :
    (12458 ≤ D → 154 ≤ P → complete ≤ 1) ∧
    (12456 ≤ D → 156 ≤ P → complete = 0) ∧
    (12452 ≤ D → 154 ≤ P → 1 ≤ H → complete = 0) := by
  omega

theorem repeated_neighborhood_charge {degree groups leaves extra : ℕ}
    (degree_cap : degree ≤ 34)
    (no_group : groups = 0 → leaves = 0)
    (with_groups : 0 < groups → 4 ≤ degree ∧ leaves + 2 ≤ degree)
    (extra_count : extra + groups = leaves) :
    extra ≤ degree.choose 2 + 3 - 2 * degree := by
  by_cases empty : groups = 0
  · have h := no_group empty
    omega
  obtain ⟨degree_lower, leaf_bound⟩ := with_groups (by omega)
  have difference : extra ≤ degree - 3 := by omega
  have support : degree - 3 ≤ degree.choose 2 + 3 - 2 * degree := by
    interval_cases degree <;> decide
  exact difference.trans support

theorem partial_face_charge {badQuads firstCount outside extras : ℕ} (twiceWeight : ℚ)
    (lower : 2 ≤ badQuads) (upper : badQuads ≤ 4)
    (first_bound : firstCount ≤ badQuads.choose 2)
    (second_bound : twiceWeight ≤ (badQuads.choose 3 : ℚ) + extras)
    (no_outside : outside = 0 → twiceWeight = 0)
    (one_outside : outside = 1 → twiceWeight ≤ 4)
    (two_outside : badQuads = 4 → 2 ≤ outside → firstCount = 0) :
    2 * (firstCount : ℚ) + twiceWeight ≤ 16 + extras := by
  have extras_nonneg : 0 ≤ (extras : ℚ) := by positivity
  rcases (show badQuads = 2 ∨ badQuads = 3 ∨ badQuads = 4 by omega) with rfl | rfl | rfl
  · norm_num [Nat.choose] at first_bound second_bound
    have bound : (firstCount : ℚ) ≤ 1 := by exact_mod_cast first_bound
    linarith
  · norm_num [Nat.choose] at first_bound second_bound
    have bound : (firstCount : ℚ) ≤ 3 := by exact_mod_cast first_bound
    linarith
  · norm_num [Nat.choose] at first_bound second_bound
    have bound : (firstCount : ℚ) ≤ 6 := by exact_mod_cast first_bound
    rcases (show outside = 0 ∨ outside = 1 ∨ 2 ≤ outside by omega) with h | h | h
    · have hWeight := no_outside h
      linarith
    · have hWeight := one_outside h
      linarith
    · have hzero : firstCount = 0 := two_outside rfl h
      simp [hzero]
      linarith

theorem strengthened_deficit (D P H Q T X F K complete incidences : ℕ)
    (triangles : T = Q + P + 5 * H)
    (deficit : 2 * T + D = 22644)
    (budget : 8 * X + 12 * F + 20 * K + 458 * D + 596 * P + 2980 * H ≤ 5802192)
    (degree_three : 8 * Q ≤ 2 * incidences + 31080 + 5 * X + 16 * F)
    (complete_charge : incidences ≤ 20 * complete)
    (distinct_pairs : 12 * complete ≤ K) :
    1820 * D + 2360 * P + 11800 * H + 17 * X + 70 * K ≤ 23030280 := by
  omega

theorem strengthened_boundary {D P H T X K complete : ℕ}
    (parity : 2 * T + D = 22644)
    (budget : 1820 * D + 2360 * P + 11800 * H + 17 * X + 70 * K ≤ 23030280)
    (distinct_pairs : 12 * complete ≤ K) :
    D ≤ 12654 ∧
    (154 ≤ P → D ≤ 12454) ∧
    (155 ≤ P → D ≤ 12452) ∧
    (154 ≤ P → 1 ≤ H → D ≤ 12446) ∧
    (12454 ≤ D → 154 ≤ P → complete = 0) := by
  omega

theorem ordinary_partial_face_charge {badQuads firstCount outside extras : ℕ}
    (twiceWeight : ℚ)
    (lower : 2 ≤ badQuads) (upper : badQuads ≤ 4)
    (first_bound : firstCount ≤ badQuads.choose 2)
    (second_bound : twiceWeight ≤ (badQuads.choose 3 : ℚ) + extras)
    (no_outside : outside = 0 → twiceWeight = 0)
    (one_outside : outside = 1 → twiceWeight ≤ 1)
    (two_outside : badQuads = 4 → 2 ≤ outside → firstCount = 0) :
    2 * (firstCount : ℚ) + twiceWeight ≤ 13 + extras := by
  have extras_nonneg : 0 ≤ (extras : ℚ) := by positivity
  rcases (show badQuads = 2 ∨ badQuads = 3 ∨ badQuads = 4 by omega) with rfl | rfl | rfl
  · norm_num [Nat.choose] at first_bound second_bound
    have bound : (firstCount : ℚ) ≤ 1 := by exact_mod_cast first_bound
    linarith
  · norm_num [Nat.choose] at first_bound second_bound
    have bound : (firstCount : ℚ) ≤ 3 := by exact_mod_cast first_bound
    linarith
  · norm_num [Nat.choose] at first_bound second_bound
    have bound : (firstCount : ℚ) ≤ 6 := by exact_mod_cast first_bound
    rcases (show outside = 0 ∨ outside = 1 ∨ 2 ≤ outside by omega) with h | h | h
    · have hWeight := no_outside h
      linarith
    · have hWeight := one_outside h
      linarith
    · have hzero : firstCount = 0 := two_outside rfl h
      simp [hzero]
      linarith

theorem near_complete_surplus {m X K : ℕ}
    (low_slack : 8 * X + 20 * K ≤ 14800)
    (multiplicity : m ≤ 32)
    (excess : 3 * m * (m - 1) ≤ X) :
    (40 + 18 * m) * K ≤ 260 * K + 44 * X := by
  by_cases small : m ≤ 12
  · have factor : 40 + 18 * m ≤ 260 := by omega
    have term := Nat.mul_le_mul_right K factor
    omega
  have large : 13 ≤ m := by omega
  interval_cases m <;> norm_num at * <;> omega

theorem near_complete_deficit (D P Q T X F K B complete incidences nearly m : ℕ)
    (triangles : T = Q + P)
    (deficit : 2 * T + D = 22644)
    (slack : B + 458 * D + 596 * P = 5802192)
    (budget : 8 * X + 12 * F + 20 * K ≤ B)
    (low_slack : B ≤ 14800)
    (degree_three : 8 * Q ≤ 2 * incidences + 31080 + 5 * X + 13 * F + 6 * nearly)
    (complete_charge : incidences ≤ 20 * complete)
    (distinct_pairs : 12 * complete ≤ K)
    (nearly_pairs : 4 * nearly ≤ m * K)
    (multiplicity : m ≤ 32)
    (excess : 3 * m * (m - 1) ≤ X) :
    5906 * D + 7652 * P ≤ 74714544 := by
  have reallocate := near_complete_surplus (by omega : 8 * X + 20 * K ≤ 14800)
    multiplicity excess
  rw [show (40 + 18 * m) * K = 40 * K + 18 * (m * K) by ring] at reallocate
  omega

theorem final_boundary_caps {D P H T B : ℕ}
    (parity : 2 * T + D = 22644)
    (slack : B + 458 * D + 596 * P + 2980 * H = 5802192)
    (octahedral : 1820 * D + 2360 * P + 11800 * H ≤ 23030280)
    (nearly : H = 0 → B ≤ 14800 → 5906 * D + 7652 * P ≤ 74714544) :
    D ≤ 12650 ∧
    (154 ≤ P → D ≤ 12450) ∧
    (155 ≤ P → D ≤ 12448) ∧
    (157 ≤ P → D ≤ 12446) ∧
    (154 ≤ P → 1 ≤ H → D ≤ 12446) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have better := nearly (by omega) (by omega)
    omega
  · intro many
    by_contra! h
    have better := nearly (by omega) (by omega)
    omega
  · intro many
    by_contra! h
    have better := nearly (by omega) (by omega)
    omega
  · intro many
    by_contra! h
    have better := nearly (by omega) (by omega)
    omega
  · omega

end Erdos827OctahedralIncidence

#print axioms Erdos827OctahedralIncidence.midpoint_free_of_noncollinear
#print axioms Erdos827OctahedralIncidence.unique_symmetric_extension
#print axioms Erdos827OctahedralIncidence.witnesses_card
#print axioms Erdos827OctahedralIncidence.witnesses_spec
#print axioms Erdos827OctahedralIncidence.complete_witness_budget
#print axioms Erdos827OctahedralIncidence.deficit_with_octahedral_sets
#print axioms Erdos827OctahedralIncidence.complete_sets_at_boundary
#print axioms Erdos827OctahedralIncidence.repeated_neighborhood_charge
#print axioms Erdos827OctahedralIncidence.partial_face_charge
#print axioms Erdos827OctahedralIncidence.strengthened_deficit
#print axioms Erdos827OctahedralIncidence.strengthened_boundary
#print axioms Erdos827OctahedralIncidence.ordinary_partial_face_charge
#print axioms Erdos827OctahedralIncidence.near_complete_surplus
#print axioms Erdos827OctahedralIncidence.near_complete_deficit
#print axioms Erdos827OctahedralIncidence.final_boundary_caps
