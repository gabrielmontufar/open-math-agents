import FormalConjectures.ErdosProblems.«1182»

/-! # A linear bound for the triangle-goodness threshold -/
-- Credit: @steveDOTdigital
namespace OMA.FiveCycleBound
open Erdos1182 Filter Finset
open scoped Classical

private def near (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i
private lemma irref : ∀ i : Fin 5, ¬ near i i := by unfold near; decide
private lemma noTriangle : ∀ i j l : Fin 5, near i j → near j l → ¬ near i l := by
  unfold near
  decide

private noncomputable def cls {n : ℕ} (c : Fin n → Fin 5) (i : Fin 5) : Finset (Fin n) :=
  univ.filter fun x => c x = i

private noncomputable def forbidden {n : ℕ} (c : Fin n → Fin 5) : Finset (Fin n × Fin n) :=
  univ.filter fun e => near (c e.1) (c e.2)

-- Both orientations of a crossing edge count. The sets of oriented edges
-- are disjoint since the two vertex classes are disjoint.
private lemma rectangle {n : ℕ} (c : Fin n → Fin 5) (A B : Finset (Fin n))
    (h : ∀ a ∈ A, ∀ b ∈ B, near (c a) (c b)) :
    2 * A.card * B.card ≤ (forbidden c).card := by
  classical
  have inc : (A ×ˢ B) ∪ (B ×ˢ A) ⊆ forbidden c := by
    rintro ⟨a,b⟩ hab
    simp only [mem_union, mem_product] at hab
    simp only [forbidden, mem_filter, mem_univ, true_and]
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact h a ha b hb
    · exact (h b hb a ha).symm
  have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    refine disjoint_left.mpr ?_
    rintro ⟨a,b⟩ ab ba
    simp only [mem_product] at ab ba
    exact irref _ (h a ab.1 a ba.1)
  have card := card_le_card inc
  rw [card_union_of_disjoint dis,card_product,card_product] at card
  nlinarith only [card]

-- Center at the largest class. Either its two neighbors together contain
-- a tenth of all vertices, or the two opposite (adjacent) classes are large.
private lemma manyForbidden {n : ℕ} (hn : 200 ≤ n) (c : Fin n → Fin 5)
    (cap : ∀ i, (cls c i).card ≤ (2*n+4)/5) : n^2 ≤ 25*(forbidden c).card := by
  classical
  obtain ⟨i,_,largest⟩ := exists_max_image univ (fun j => (cls c j).card)
    ⟨(0 : Fin 5),mem_univ _⟩
  let A (j : Fin 5) := cls c (i+j)
  let a (j : Fin 5) := (A j).card
  have mx (j : Fin 5) : a j ≤ a 0 := by
    simpa [a,A] using largest (i+j) (mem_univ _)
  have cap' (j : Fin 5) : 200*a j ≤ 81*n := by
    have : a j ≤ (2*n+4)/5 := cap (i+j)
    omega
  have total : ∑ j, a j = n := by
    have fib := sum_card_fiberwise_eq_card_filter univ univ (fun x => c x - i)
    have eq (j : Fin 5) : A j = univ.filter (fun x => c x - i = j) := by
      ext x
      simp [A,cls,sub_eq_iff_eq_add,add_comm]
    simpa [a,eq] using fib
  simp [Fin.sum_univ_succ] at total
  have maxbig : n ≤ 5*a 0 := by
    have := mx 1; have := mx 2; have := mx 3; have := mx 4; omega
  have member {x j} (hx : x ∈ A j) : c x = i+j := (mem_filter.mp hx).2
  by_cases h : n ≤ 10*(a 1 + a 4)
  · have cross := rectangle c (A 0) (A 1 ∪ A 4) (by
      intro x hx y hy
      have close : ∀ i j : Fin 5, j = 1 ∨ j = 4 → near (i+0) (i+j) := by unfold near; decide
      rw [member hx]
      rcases mem_union.mp hy with hy | hy <;> rw [member hy] <;> exact close _ _ (by decide))
    have dis : Disjoint (A 1) (A 4) := disjoint_left.mpr fun x h1 h4 =>
      (by decide : (1 : Fin 5) ≠ 4) (add_left_cancel ((member h1).symm.trans (member h4)))
    rw [card_union_of_disjoint dis] at cross
    change 2*a 0*(a 1+a 4) ≤ _ at cross
    nlinarith only [Nat.mul_le_mul maxbig h,cross]
  · have cross := rectangle c (A 2) (A 3) (by
      intro x hx y hy
      rw [member hx,member hy]
      exact (by unfold near; decide : ∀ i : Fin 5, near (i+2) (i+3)) i)
    change 2*a 2*a 3 ≤ _ at cross
    have cases : (n ≤ 12*a 2 ∧ 6*n ≤ 25*a 3) ∨ (n ≤ 12*a 3 ∧ 6*n ≤ 25*a 2) := by
      have := cap' 0; have := cap' 2; have := cap' 3; omega
    rcases cases with p | p <;> nlinarith only [Nat.mul_le_mul p.1 p.2,cross]

-- Count all ordered lists of 45n edges. For each admissible partition,
-- at most 24/25 of the ordered pairs avoid its forbidden edges, and
-- there are at most 5^n partitions.
private lemma hitting {n : ℕ} (hn : 200 ≤ n) :
    ∃ L : Fin (45*n) → Fin n × Fin n, ∀ c : Fin n → Fin 5,
      (∀ i, (cls c i).card ≤ (2*n+4)/5) → ∃ t, L t ∈ forbidden c := by
  classical
  let m := 45*n
  let K := 24*n^2/25
  let P := univ.filter (fun c : Fin n → Fin 5 => ∀ i, (cls c i).card ≤ (2*n+4)/5)
  let miss (c : Fin n → Fin 5) := Fintype.piFinset (fun _ : Fin m => (forbidden c)ᶜ)
  have one (c) (hc : c ∈ P) : (miss c).card ≤ K^m := by
    have hf := manyForbidden hn c (mem_filter.mp hc).2
    have rest := card_compl_add_card (forbidden c)
    rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at rest
    have bound : (forbidden c)ᶜ.card ≤ K := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    simpa [miss] using Nat.pow_le_pow_left bound m
  have pcount : P.card ≤ 5^n := by simpa using (card_filter_le _ _ : P.card ≤ _)
  have union : (P.biUnion miss).card ≤ 5^n * K^m := by
    calc
      _ ≤ ∑ c ∈ P, (miss c).card := card_biUnion_le
      _ ≤ ∑ _c ∈ P, K^m := sum_le_sum one
      _ = P.card * K^m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ pcount
  have gap : 5^n * K^m < (n^2)^m := by
    have base : 5*(24:ℕ)^45 < 25^45 := by norm_num1
    have exp := Nat.pow_lt_pow_left base (show n ≠ 0 by omega)
    rw [mul_pow, ← pow_mul, ← pow_mul] at exp
    have powers := Nat.pow_le_pow_left (Nat.div_mul_le_self (24*n^2) 25) m
    change (K*25)^m ≤ _ at powers
    rw [mul_pow,mul_pow] at powers
    have scaled : (5^n * K^m)*25^m < (n^2)^m*25^m := calc
      _ = 5^n*(K^m*25^m) := by ac_rfl
      _ ≤ 5^n*(24^m*(n^2)^m) := Nat.mul_le_mul_left _ powers
      _ = (5^n*24^m)*(n^2)^m := by ac_rfl
      _ < (n^2)^m*25^m := by
        rw [Nat.mul_comm ((n^2)^m)]
        exact Nat.mul_lt_mul_of_pos_right exp (by positivity)
    exact Nat.lt_of_mul_lt_mul_right scaled
  have all : (univ : Finset (Fin m → Fin n × Fin n)).card = (n^2)^m := by simp [pow_two]
  obtain ⟨L,_,out⟩ := exists_mem_notMem_of_card_lt_card (union.trans_lt (gap.trans_eq all.symm))
  refine ⟨L,fun c cap => ?_⟩
  by_contra! avoid
  apply out
  exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,cap⟩,
    Fintype.mem_piFinset.mpr fun t => mem_compl.mpr (avoid t)⟩

private lemma graph_exists {n : ℕ} (hn : 200 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard ≤ 46*n ∧ ¬ IsTriangleGood G := by
  classical
  obtain ⟨L,hit⟩ := hitting hn
  let root : Fin n := ⟨0,by omega⟩
  let listed := univ.image fun t => s((L t).1,(L t).2)
  let spokes := univ.image fun v => s(root,v)
  let E := listed ∪ spokes
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  refine ⟨G, SimpleGraph.Connected.of_isUniversal (v := root) ?_, ?_, ?_⟩
  · intro w h
    exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ w)),h⟩
  · have bound : G.edgeSet.ncard ≤ E.card := by
      change (SimpleGraph.fromEdgeSet _).edgeSet.ncard ≤ _
      rw [SimpleGraph.edgeSet_fromEdgeSet, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard Set.sdiff_subset
    have a : listed.card ≤ 45*n := card_image_le.trans_eq (by simp)
    have b : spokes.card ≤ n := card_image_le.trans_eq (by simp)
    have union := card_union_le listed spokes
    dsimp [E] at bound
    omega
  · intro good
    let N := 2*n-1
    let sizes : Set ℕ := {m | ∀ D : SimpleGraph (Fin m),
      (⊤ : SimpleGraph (Fin 3)).IsContained D ∨ G.IsContained Dᶜ}
    change sInf sizes = N at good
    have ne : sizes.Nonempty := by
      by_contra! hempty
      simp [hempty, N] at good
      omega
    have minimal := csInf_mem ne
    rw [good] at minimal
    obtain ⟨e⟩ : Nonempty (Fin N ↪ Fin 5 × Fin ((2*n+4)/5)) :=
      Function.Embedding.nonempty_of_card_le (by simp [N]; omega)
    let D : SimpleGraph (Fin N) := {
      Adj := fun a b => near (e a).1 (e b).1
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun _ => irref _⟩ }
    rcases minimal D with red | blue
    · let T := red.some
      exact noTriangle _ _ _
        (T.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide))
        (T.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide))
        (T.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide))
    · let f := blue.some
      let c (x : Fin n) := (e (f x)).1
      have cap (i : Fin 5) : (cls c i).card ≤ (2*n+4)/5 := by
        have bound := card_le_card_of_injOn
          (s := cls c i) (t := (univ : Finset (Fin ((2*n+4)/5))))
          (fun x => (e (f x)).2) (fun _ _ => mem_univ _) (by
            intro x hx y hy heq
            apply f.injective
            apply e.injective
            exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq)
        simpa using bound
      obtain ⟨t,ht⟩ := hit c cap
      have adj := (mem_filter.mp ht).2
      have edge : G.Adj (L t).1 (L t).2 := (SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ t)),
          fun h => irref (c (L t).2) (by simpa only [h] using adj)⟩
      exact (f.toHom.map_rel' edge).2 adj

end OMA.FiveCycleBound

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.nikiforov_rousseau := by
  filter_upwards [Filter.eventually_ge_atTop 200] with n hn
  have lower : 46*n < 50*n := by omega
  apply lt_of_le_of_lt _ lower
  obtain ⟨G,conn,small,bad⟩ := OMA.FiveCycleBound.graph_exists hn
  unfold Erdos1182.F
  apply csSup_le'
  rintro q ⟨_,hq⟩
  by_contra! h
  exact bad (hq G conn (small.trans h.le))
