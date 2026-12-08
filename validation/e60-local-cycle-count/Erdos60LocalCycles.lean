import Mathlib

open SimpleGraph

namespace Erdos60Local

variable {V : Type}

private def cycleVertices (x a b y : V) : Fin 4 → V := ![x, a, b, y]

private theorem cycle_adj (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  have h : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by decide
  exact h i j

private theorem cycleVertices_injective {x a b y : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxy : x ≠ y)
    (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y) :
    Function.Injective (cycleVertices x a b y) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [cycleVertices, eq_comm]

private def fourCycle {G : SimpleGraph V} {x a b y : V}
    (hxa : G.Adj x a) (hab : G.Adj a b) (hby : G.Adj b y) (hxy : G.Adj x y)
    (hxb : x ≠ b) (hay : a ≠ y) : (cycleGraph 4).Copy G where
  toHom := {
    toFun := cycleVertices x a b y
    map_rel' := by
      intro i j hij
      rcases (cycle_adj i j).mp hij with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxa
      · exact hxa.symm
      · exact hab
      · exact hab.symm
      · exact hby
      · exact hby.symm
      · exact hxy.symm
      · exact hxy }
  injective' := cycleVertices_injective hxa.ne hxb hxy.ne hab.ne hay hby.ne

private theorem fourCycle_adj_start {G : SimpleGraph V} {x a b y w : V}
    (hxa : G.Adj x a) (hab : G.Adj a b) (hby : G.Adj b y) (hxy : G.Adj x y)
    (hxb : x ≠ b) (hay : a ≠ y) :
    (fourCycle hxa hab hby hxy hxb hay).toSubgraph.Adj x w ↔ w = a ∨ w = y := by
  let C := fourCycle hxa hab hby hxy hxb hay
  change (Subgraph.map C.toHom (⊤ : (cycleGraph 4).Subgraph)).Adj x w ↔ _
  rw [Subgraph.map_adj]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    have hi0 : i = 0 := C.injective (hi.trans (by rfl : x = C 0))
    subst i
    have h : (cycleGraph 4).Adj 0 j := Subgraph.top_adj.mp hij
    have hj13 : j = 1 ∨ j = 3 := by simpa using (cycle_adj 0 j).mp h
    rcases hj13 with rfl | rfl
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0, 1, Subgraph.top_adj.mpr (by decide), rfl, rfl⟩
    · exact ⟨0, 3, Subgraph.top_adj.mpr (by decide), rfl, rfl⟩

/-- If `xy` is added, each eligible first neighbor gives a distinct square containing `xy`.
    The squares are counted as subgraphs, as in Erdős problem 60. -/
theorem eligible_neighbors_le_new_cycles [Finite V] {H G : SimpleGraph V}
    (hHG : H ≤ G) {x y : V} (missing : ¬ H.Adj x y) (added : G.Adj x y)
    (S : Finset V) (hS : ∀ a ∈ S, H.Adj x a ∧ ∃ b, H.Adj a b ∧ H.Adj b y) :
    S.card ≤ {Q : G.Subgraph | Q.Adj x y ∧ Nonempty (Q.coe ≃g cycleGraph 4)}.ncard := by
  classical
  let b (a : ↥S) : V := Classical.choose (hS a a.property).2
  have hb (a : ↥S) : H.Adj (a : V) (b a) ∧ H.Adj (b a) y :=
    Classical.choose_spec (hS a a.property).2
  have hxb (a : ↥S) : x ≠ b a := by
    intro h
    exact missing (h.symm ▸ (hb a).2)
  have hay (a : ↥S) : (a : V) ≠ y := by
    intro h
    exact missing (h ▸ (hS a a.property).1)
  let cycle (a : ↥S) := fourCycle (hHG (hS a a.property).1) (hHG (hb a).1)
    (hHG (hb a).2) added (hxb a) (hay a)
  have adj_start (a : ↥S) (w : V) :
      (cycle a).toSubgraph.Adj x w ↔ w = (a : V) ∨ w = y :=
    fourCycle_adj_start _ _ _ _ _ _
  let target : Set G.Subgraph := {Q | Q.Adj x y ∧ Nonempty (Q.coe ≃g cycleGraph 4)}
  let f (a : ↥S) : ↥target :=
    ⟨(cycle a).toSubgraph, (adj_start a y).mpr (Or.inr rfl), ⟨(cycle a).isoToSubgraph.symm⟩⟩
  have hinj : Function.Injective f := by
    intro a a' h
    apply Subtype.ext
    have hcycle : (cycle a).toSubgraph = (cycle a').toSubgraph := congrArg Subtype.val h
    have ha : (cycle a').toSubgraph.Adj x a := by
      rw [← hcycle]
      exact (adj_start a a).mpr (Or.inl rfl)
    exact ((adj_start a' a).mp ha).resolve_right (hay a)
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact hcard

/-- Two distinct common neighbors already give a square in the original graph. -/
theorem common_neighbors_unique_of_no_squares {H : SimpleGraph V}
    (hfree : ∀ Q : H.Subgraph, IsEmpty (Q.coe ≃g cycleGraph 4))
    {x y : V} (hxy : x ≠ y) {a b : V}
    (hxa : H.Adj x a) (hay : H.Adj a y) (hxb : H.Adj x b) (hby : H.Adj b y) : a = b := by
  classical
  by_contra hab
  let C := fourCycle hxa hay hby.symm hxb hxy hab
  exact (hfree C.toSubgraph).false C.isoToSubgraph.symm

/-- In a square-free graph, at most one neighbor is adjacent to the other endpoint.
    If every other neighbor has a common neighbor with that endpoint, adding `xy`
    creates at least `degree x - 1` squares through `xy`. -/
theorem degree_le_new_cycles_add_one [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] (hHG : H ≤ G) {x y : V}
    (missing : ¬ H.Adj x y) (added : G.Adj x y)
    (hfree : ∀ Q : H.Subgraph, IsEmpty (Q.coe ≃g cycleGraph 4))
    (reach : ∀ a, H.Adj x a → ¬ H.Adj a y → ∃ b, H.Adj a b ∧ H.Adj b y) :
    H.degree x ≤ {Q : G.Subgraph | Q.Adj x y ∧ Nonempty (Q.coe ≃g cycleGraph 4)}.ncard + 1 := by
  let N := H.neighborFinset x
  let C := N.filter (fun a => H.Adj a y)
  let S := N.filter (fun a => ¬ H.Adj a y)
  have hC : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨hxa, hay⟩ := Finset.mem_filter.mp ha
    obtain ⟨hxb, hby⟩ := Finset.mem_filter.mp hb
    exact common_neighbors_unique_of_no_squares hfree added.ne
      ((H.mem_neighborFinset x a).mp hxa) hay ((H.mem_neighborFinset x b).mp hxb) hby
  have hS := eligible_neighbors_le_new_cycles hHG missing added S (by
    intro a ha
    obtain ⟨hxa, hay⟩ := Finset.mem_filter.mp ha
    have hxa := (H.mem_neighborFinset x a).mp hxa
    exact ⟨hxa, reach a hxa hay⟩)
  have hsplit : C.card + S.card = H.degree x := by
    simpa only [C, S, N, SimpleGraph.card_neighborFinset_eq_degree] using
      Finset.card_filter_add_card_filter_not (s := H.neighborFinset x) (fun a => H.Adj a y)
  omega

/-- In the diameter-two case, any endpoint of degree at least three forces two squares. -/
theorem two_cycles_of_diameter_two [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] (hHG : H ≤ G) {x y : V}
    (missing : ¬ H.Adj x y) (added : G.Adj x y)
    (hfree : ∀ Q : H.Subgraph, IsEmpty (Q.coe ≃g cycleGraph 4))
    (diameter_two : ∀ a b, a ≠ b → ¬ H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj c b)
    (degree_ge_three : 3 ≤ H.degree x) :
    2 ≤ {Q : G.Subgraph | Nonempty (Q.coe ≃g cycleGraph 4)}.ncard := by
  classical
  have h := degree_le_new_cycles_add_one hHG missing added hfree (by
    intro a ha hy
    apply diameter_two a y _ hy
    intro h
    exact missing (h ▸ ha))
  have hsub : {Q : G.Subgraph | Q.Adj x y ∧ Nonempty (Q.coe ≃g cycleGraph 4)} ⊆
      {Q : G.Subgraph | Nonempty (Q.coe ≃g cycleGraph 4)} := fun _ hQ => hQ.2
  have hle := Set.ncard_le_ncard hsub
  omega

end Erdos60Local

#print axioms Erdos60Local.eligible_neighbors_le_new_cycles
#print axioms Erdos60Local.common_neighbors_unique_of_no_squares
#print axioms Erdos60Local.degree_le_new_cycles_add_one
#print axioms Erdos60Local.two_cycles_of_diameter_two
