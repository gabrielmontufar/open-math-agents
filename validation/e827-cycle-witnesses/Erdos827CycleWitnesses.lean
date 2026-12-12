import Erdos827OctahedralIncidence

open scoped BigOperators

namespace Erdos827CycleWitnesses

open Erdos827OctahedralIncidence

def witnessCarrier {V : Type} [DecidableEq V] (pair : Finset (Finset V)) : Finset V :=
  pair.biUnion id

/-- The four nonshared vertices of a pair of triangles with one common vertex. -/
def witnessBase {V : Type} [DecidableEq V] (pair : Finset (Finset V)) : Finset V :=
  (witnessCarrier pair).filter (fun v => ∃ triangle ∈ pair, v ∉ triangle)

theorem carrier_pair {V : Type} [DecidableEq V] (a b : Finset V) :
    witnessCarrier {a, b} = a ∪ b := by
  ext v
  simp only [witnessCarrier, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, id_eq]
  aesop

theorem mem_base_pair {V : Type} [DecidableEq V] {a b : Finset V} {v : V} :
    v ∈ witnessBase {a, b} ↔ (v ∈ a ∧ v ∉ b) ∨ (v ∈ b ∧ v ∉ a) := by
  simp only [witnessBase, carrier_pair, Finset.mem_filter, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  aesop

private def mapFinsets {V W : Type} (label : V ↪ W) : Finset V ↪ Finset W :=
  ⟨Finset.map label, Finset.map_injective label⟩

@[simp] private theorem mapFinsets_apply {V W : Type} (label : V ↪ W) (s : Finset V) :
    mapFinsets label s = s.map label := rfl

private theorem mapped_base {V W : Type} [DecidableEq V] [DecidableEq W]
    (label : V ↪ W) (a b : Finset V) :
    witnessBase {a.map label, b.map label} = (witnessBase {a, b}).map label := by
  ext v
  constructor
  · intro hv
    apply Finset.mem_map.mpr
    rcases mem_base_pair.mp hv with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨x, mem_base_pair.mpr (Or.inl ⟨hx, by simpa only [Finset.mem_map'] using hb⟩), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
      exact ⟨x, mem_base_pair.mpr (Or.inr ⟨hx, by simpa only [Finset.mem_map'] using ha⟩), rfl⟩
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    apply mem_base_pair.mpr
    simpa only [Finset.mem_map'] using mem_base_pair.mp hx

private def codedTriangle (u v : Fin 5) : Finset (Fin 5) := {4, u, v}

private def oppositePairs : Finset (Finset (Finset (Fin 5))) :=
  {{codedTriangle 0 1, codedTriangle 2 3}, {codedTriangle 1 2, codedTriangle 3 0}}

def cycleWitnesses {V : Type} (label : Fin 5 ↪ V) : Finset (Finset (Finset V)) :=
  oppositePairs.map (mapFinsets (mapFinsets label))

theorem cycle_witnesses_card {V : Type} (label : Fin 5 ↪ V) :
    (cycleWitnesses label).card = 2 := by
  rw [cycleWitnesses, Finset.card_map]
  decide

theorem cycle_witness_base {V : Type} [DecidableEq V] (label : Fin 5 ↪ V)
    {pair : Finset (Finset V)} (hp : pair ∈ cycleWitnesses label) :
    witnessBase pair = ({0, 1, 2, 3} : Finset (Fin 5)).map label := by
  obtain ⟨coded, hc, rfl⟩ := Finset.mem_map.mp hp
  simp only [oppositePairs, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp only [mapFinsets_apply, Finset.map_insert, Finset.map_singleton, mapped_base]
    simpa only [Finset.map_insert, Finset.map_singleton] using congrArg (Finset.map label)
      (show witnessBase {codedTriangle 0 1, codedTriangle 2 3} = {0, 1, 2, 3} by decide)
  · simp only [mapFinsets_apply, Finset.map_insert, Finset.map_singleton, mapped_base]
    simpa only [Finset.map_insert, Finset.map_singleton] using congrArg (Finset.map label)
      (show witnessBase {codedTriangle 1 2, codedTriangle 3 0} = {0, 1, 2, 3} by decide)

private theorem opposite_pair_spec {V R : Type} [DecidableEq V] (label : Fin 5 ↪ V)
    (a b : Finset (Fin 5)) (radius : Finset V → R) (ha : a.card = 3) (hb : b.card = 3)
    (common_vertex : (a ∩ b).card = 1)
    (equal_radius : radius (a.map label) = radius (b.map label)) :
    ∃ s t : Finset V, ({a, b} : Finset (Finset (Fin 5))).map (mapFinsets label) = {s, t} ∧
      s.card = 3 ∧ t.card = 3 ∧ (s ∩ t).card = 1 ∧ (s ∪ t).card = 5 ∧
      radius s = radius t := by
  refine ⟨a.map label, b.map label, ?_, ?_, ?_, ?_, ?_, equal_radius⟩
  · simp only [Finset.map_insert, Finset.map_singleton, mapFinsets_apply]
  · simpa only [Finset.card_map] using ha
  · simpa only [Finset.card_map] using hb
  · rwa [← Finset.map_inter, Finset.card_map]
  · rw [← Finset.map_union, Finset.card_map]
    have card_relation := Finset.card_union_add_card_inter a b
    omega

theorem cycle_witness_spec {V R : Type} [DecidableEq V] (label : Fin 5 ↪ V)
    (radius : Finset V → R) (common : R)
    (first : radius ((codedTriangle 0 1).map label) = common)
    (second : radius ((codedTriangle 1 2).map label) = common)
    (third : radius ((codedTriangle 2 3).map label) = common)
    (fourth : radius ((codedTriangle 3 0).map label) = common)
    {pair : Finset (Finset V)} (hp : pair ∈ cycleWitnesses label) :
    ∃ s t : Finset V, pair = {s, t} ∧ s.card = 3 ∧ t.card = 3 ∧
      (s ∩ t).card = 1 ∧ (s ∪ t).card = 5 ∧ radius s = radius t := by
  obtain ⟨coded, hc, rfl⟩ := Finset.mem_map.mp hp
  simp only [oppositePairs, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact opposite_pair_spec label _ _ radius (by decide) (by decide) (by decide)
      (first.trans third.symm)
  · exact opposite_pair_spec label _ _ radius (by decide) (by decide) (by decide)
      (second.trans fourth.symm)

private def pairedBases {V : Type} [DecidableEq V] (label : Fin 3 × Bool → V) :
    Finset (Finset V) :=
  Finset.univ.image fun j : Fin 3 =>
    (Finset.univ.filter fun p : Fin 3 × Bool => p.1 ≠ j).image label

theorem paired_bases_card {V : Type} [DecidableEq V] (label : Fin 3 × Bool → V) :
    (pairedBases label).card ≤ 3 := by
  unfold pairedBases
  exact Finset.card_image_le.trans (by simp)

private theorem mem_transversal_label {V : Type} [DecidableEq V] {label : Fin 3 × Bool → V}
    (injective : Function.Injective label) (sign : SignChoice) (i : Fin 3) (bit : Bool) :
    label (i, bit) ∈ transversal label sign ↔ sign i = bit := by
  constructor
  · intro h
    obtain ⟨j, _, equal⟩ := Finset.mem_image.mp h
    have pair_eq := injective equal
    have hji : j = i := congrArg Prod.fst pair_eq
    subst j
    exact congrArg Prod.snd pair_eq
  · intro h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [h]⟩

theorem octahedral_witness_base {V : Type} [DecidableEq V] {label : Fin 3 × Bool → V}
    (injective : Function.Injective label) {pair : Finset (Finset V)}
    (hp : pair ∈ witnesses label) : witnessBase pair ∈ pairedBases label := by
  obtain ⟨choices, hchoices, rfl⟩ := Finset.mem_image.mp hp
  have one_agreement := ((Finset.mem_filter.mp hchoices).2).1
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp one_agreement
  have agrees_iff (i : Fin 3) : choices.1 i = choices.2 i ↔ i = j := by
    have same : i ∈ agreements choices.1 choices.2 ↔ i ∈ ({j} : Finset (Fin 3)) := by
      rw [hj]
    simpa only [agreements, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] using same
  refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
  ext v
  rw [Finset.mem_image, trianglePair, mem_base_pair]
  constructor
  · rintro ⟨⟨i, bit⟩, hi, rfl⟩
    have different : choices.1 i ≠ choices.2 i :=
      fun h => (Finset.mem_filter.mp hi).2 ((agrees_iff i).mp h)
    simp only [mem_transversal_label injective]
    cases h1 : choices.1 i <;> cases h2 : choices.2 i <;> cases bit <;> simp_all
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨(i, choices.1 i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact fun h => hb ((mem_transversal_label injective _ _ _).mpr ((agrees_iff i).mpr h).symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨(i, choices.2 i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact fun h => ha ((mem_transversal_label injective _ _ _).mpr ((agrees_iff i).mpr h))

/-- At most six of the twelve witnesses of an octahedron can be picked by four-cycles:
each of its three possible bases picks only two pairs. -/
theorem witness_budget {B C W : Type} [DecidableEq B] [DecidableEq W]
    (active : Finset B) (complete : Finset C) (target : Finset W) (base : W → B)
    (picked : B → Finset W) (octahedral : C → Finset W) (bases : C → Finset B)
    (picked_count : ∀ b ∈ active, (picked b).card = 2)
    (picked_valid : ∀ b ∈ active, ∀ w ∈ picked b, base w = b ∧ w ∈ target)
    (octahedral_count : ∀ c ∈ complete, (octahedral c).card = 12)
    (octahedral_valid : ∀ c ∈ complete, ∀ w ∈ octahedral c, base w ∈ bases c ∧ w ∈ target)
    (bases_count : ∀ c ∈ complete, (bases c).card ≤ 3)
    (distinct_octahedra : (↑complete : Set C).PairwiseDisjoint octahedral) :
    2 * active.card + 6 * complete.card ≤ target.card := by
  let selected := active.biUnion picked
  let extra (c : C) := octahedral c \ selected
  have picked_disjoint : (↑active : Set B).PairwiseDisjoint picked := by
    intro b hb d hd hbd
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact hbd ((picked_valid b hb w hw).1.symm.trans (picked_valid d hd w hw').1)
  have selected_count : selected.card = 2 * active.card := by
    change (active.biUnion picked).card = 2 * active.card
    rw [Finset.card_biUnion picked_disjoint, Finset.sum_const_nat picked_count, Nat.mul_comm]
  have selected_valid : selected ⊆ target := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.mp hw
    exact (picked_valid b hb w hwb).2
  have extra_count (c : C) (hc : c ∈ complete) : 6 ≤ (extra c).card := by
    have inside : octahedral c ∩ selected ⊆ (bases c ∩ active).biUnion picked := by
      intro w hw
      obtain ⟨hwo, hws⟩ := Finset.mem_inter.mp hw
      obtain ⟨b, hb, hwp⟩ := Finset.mem_biUnion.mp hws
      have hbase := (octahedral_valid c hc w hwo).1
      rw [(picked_valid b hb w hwp).1] at hbase
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_inter.mpr ⟨hbase, hb⟩, hwp⟩
    have fewer :
        (octahedral c ∩ selected).card ≤ ∑ b ∈ bases c ∩ active, (picked b).card :=
      (Finset.card_le_card inside).trans Finset.card_biUnion_le
    rw [Finset.sum_const_nat (fun b hb => picked_count b (Finset.mem_inter.mp hb).2)] at fewer
    have at_most_three : (bases c ∩ active).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (bases_count c hc)
    have split := Finset.card_sdiff_add_card_inter (octahedral c) selected
    change (extra c).card + (octahedral c ∩ selected).card = (octahedral c).card at split
    rw [octahedral_count c hc] at split
    omega
  have extra_disjoint : (↑complete : Set C).PairwiseDisjoint extra := by
    intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact Finset.disjoint_left.mp (distinct_octahedra hc hd hcd)
      (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw').1
  have extra_valid : complete.biUnion extra ⊆ target := by
    intro w hw
    obtain ⟨c, hc, hwc⟩ := Finset.mem_biUnion.mp hw
    exact (octahedral_valid c hc w (Finset.mem_sdiff.mp hwc).1).2
  have separate : Disjoint selected (complete.biUnion extra) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨c, _, hwc⟩ := Finset.mem_biUnion.mp hw'
    exact (Finset.mem_sdiff.mp hwc).2 hw
  calc
    2 * active.card + 6 * complete.card =
        selected.card + ∑ _c ∈ complete, (6 : ℕ) := by simp [selected_count, Nat.mul_comm]
    _ ≤ selected.card + ∑ c ∈ complete, (extra c).card :=
      Nat.add_le_add_left (Finset.sum_le_sum extra_count) _
    _ = (selected ∪ complete.biUnion extra).card := by
      rw [Finset.card_union_of_disjoint separate, Finset.card_biUnion extra_disjoint]
    _ ≤ target.card := Finset.card_le_card (Finset.union_subset selected_valid extra_valid)

theorem cycle_and_octahedron_pairs {V : Type} [AddCommGroup V] [DecidableEq V]
    (active complete : Finset (Finset V)) (target : Finset (Finset (Finset V)))
    (cycle : Finset V → (Fin 5 ↪ V)) (octa : Finset V → (Fin 3 × Bool → V))
    (cancel_double : ∀ v : V, v + v = 0 → v = 0)
    (cycle_base : ∀ b ∈ active, ({0, 1, 2, 3} : Finset (Fin 5)).map (cycle b) = b)
    (cycle_valid : ∀ b ∈ active, cycleWitnesses (cycle b) ⊆ target)
    (shape : ∀ c ∈ complete,
      c.card = 6 ∧ MidpointFree c ∧ ∃ s : V, ∀ v ∈ c, s - v ∈ c)
    (octa_injective : ∀ c ∈ complete, Function.Injective (octa c))
    (octa_valid : ∀ c ∈ complete, ∀ w ∈ witnesses (octa c),
      (witnessCarrier w).card = 5 ∧ witnessCarrier w ⊆ c ∧ w ∈ target) :
    2 * active.card + 6 * complete.card ≤ target.card := by
  let octa_family (c : Finset V) := witnesses (octa c)
  have distinct : (↑complete : Set (Finset V)).PairwiseDisjoint octa_family := by
    intro c hc d hd different
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨five, cover_c, _⟩ := octa_valid c hc w hw
    obtain ⟨_, cover_d, _⟩ := octa_valid d hd w hw'
    obtain ⟨six_c, midpoint_free, symmetry_c⟩ := shape c hc
    obtain ⟨six_d, _, symmetry_d⟩ := shape d hd
    have face_free : MidpointFree (witnessCarrier w) := by
      intro a ha b hb p hp
      exact midpoint_free a (cover_c ha) b (cover_c hb) p (cover_c hp)
    exact different (symmetric_faces_unique five face_free cancel_double
      six_c six_d cover_c cover_d symmetry_c symmetry_d)
  exact witness_budget active complete target witnessBase
    (fun b => cycleWitnesses (cycle b)) octa_family (fun c => pairedBases (octa c))
    (fun b _ => cycle_witnesses_card (cycle b))
    (fun b hb w hw => ⟨(cycle_witness_base (cycle b) hw).trans (cycle_base b hb), cycle_valid b hb hw⟩)
    (fun c hc => witnesses_card (octa_injective c hc))
    (fun c hc w hw => ⟨octahedral_witness_base (octa_injective c hc) hw, (octa_valid c hc w hw).2.2⟩)
    (fun c _ => paired_bases_card (octa c)) distinct

theorem cycle_deficit_budget (D P A H Q T X F K C N : ℕ)
    (triangles : T = Q + P + 5 * H)
    (deficit : 2 * T + D = 22644)
    (budget : 8 * X + 12 * F + 20 * K + 458 * D + 596 * P + 2980 * H ≤ 5802192)
    (degree_three : 8 * Q ≤ 2 * N + 31080 + 5 * X + 16 * F)
    (complete_charge : N ≤ 20 * C)
    (joint_pairs : 2 * A + 6 * C ≤ K) :
    1820 * D + 2360 * P + 11800 * H + 17 * X + 60 * K + 40 * A ≤ 23030280 := by
  omega

theorem cycle_branch_bound {D P A H T X K C : ℕ}
    (parity : 2 * T + D = 22644) (active_subset : A ≤ P)
    (budget : 1820 * D + 2360 * P + 11800 * H + 17 * X + 60 * K + 40 * A ≤ 23030280)
    (joint_pairs : 2 * A + 6 * C ≤ K) (active_min : 154 ≤ A) :
    D ≤ 12440 ∧ (12440 ≤ D →
      P = 154 ∧ A = 154 ∧ H = 0 ∧ X ≤ 82 ∧ K ≤ 331 ∧ C ≤ 3) := by
  omega

end Erdos827CycleWitnesses

#print axioms Erdos827CycleWitnesses.cycle_witnesses_card
#print axioms Erdos827CycleWitnesses.cycle_witness_base
#print axioms Erdos827CycleWitnesses.cycle_witness_spec
#print axioms Erdos827CycleWitnesses.octahedral_witness_base
#print axioms Erdos827CycleWitnesses.witness_budget
#print axioms Erdos827CycleWitnesses.cycle_and_octahedron_pairs
#print axioms Erdos827CycleWitnesses.cycle_deficit_budget
#print axioms Erdos827CycleWitnesses.cycle_branch_bound
