import Mathlib

/-!
The capacity-two case of the urn allocation problem in MathOverflow 212623.
A weighted edge allocates one equal-sized piece from each endpoint.
A loop allocates two pieces from the same endpoint.
-/

noncomputable section

open scoped BigOperators

namespace MO212623

structure Edge (V : Type*) where
  left : V
  right : V
  weight : ℕ

variable {V : Type*} [DecidableEq V]

def edgeDegree (e : Edge V) (v : V) : ℕ :=
  (if e.left = v then e.weight else 0) + (if e.right = v then e.weight else 0)

def degree (es : List (Edge V)) (v : V) : ℕ :=
  (es.map (fun e => edgeDegree e v)).sum

def mass (es : List (Edge V)) : ℕ := (es.map Edge.weight).sum

def Positive (es : List (Edge V)) : Prop := ∀ e ∈ es, 0 < e.weight

@[simp] theorem degree_append (es fs : List (Edge V)) (v : V) :
    degree (es ++ fs) v = degree es v + degree fs v := by simp [degree]

theorem positive_append {es fs : List (Edge V)} (he : Positive es) (hf : Positive fs) :
    Positive (es ++ fs) := fun e h => (List.mem_append.mp h).elim (he e) (hf e)

theorem degree_sum (S : Finset V) (es : List (Edge V)) :
    (∑ v ∈ S, degree es v) =
      (es.map (fun e =>
        (if e.left ∈ S then e.weight else 0) + (if e.right ∈ S then e.weight else 0))).sum := by
  induction es with
  | nil => simp [degree]
  | cons e es ih =>
    simp only [degree, List.map_cons, List.sum_cons] at *
    rw [Finset.sum_add_distrib, ih]
    simp [edgeDegree, Finset.sum_add_distrib, Finset.sum_ite_eq]

theorem total_degree [Fintype V] (es : List (Edge V)) :
    (∑ v : V, degree es v) = 2 * mass es := by
  rw [degree_sum]
  induction es with
  | nil => simp [mass]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, Finset.mem_univ, if_true, mass] at *
    rw [ih, mul_add]
    omega

theorem length_le_mass {es : List (Edge V)} (he : Positive es) : es.length ≤ mass es := by
  induction es with
  | nil => simp [mass]
  | cons e es ih =>
    have hp := he e (by simp)
    have h := ih (fun f hf => he f (List.mem_cons_of_mem _ hf))
    simp only [List.length_cons, mass, List.map_cons, List.sum_cons] at *
    omega

abbrev Part (V : Type*) := Finset V × Finset V

def vertices (p : Part V) : Finset V := p.1 ∪ p.2

def Packed (F : Finset (Part V)) : Prop :=
  (∀ p ∈ F, Disjoint p.1 p.2 ∧ (vertices p).Nonempty) ∧
    ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (vertices p) (vertices q)

def Respects (e : Edge V) (p : Part V) : Prop :=
  (e.left ∈ p.1 ↔ e.right ∈ p.2) ∧ (e.left ∈ p.2 ↔ e.right ∈ p.1)

def Balanced (b : V → ℕ) (F : Finset (Part V)) : Prop :=
  ∀ p ∈ F, p.1.Nonempty ∧ p.2.Nonempty ∧ (∑ v ∈ p.1, b v) = ∑ v ∈ p.2, b v

theorem packed_subset {F G : Finset (Part V)} (hF : Packed F) (hG : G ⊆ F) : Packed G :=
  ⟨fun p hp => hF.1 p (hG hp), fun p hp q hq hn => hF.2 p (hG hp) q (hG hq) hn⟩

theorem respects_outside (e : Edge V) (p : Part V)
    (ha : e.left ∉ vertices p) (hb : e.right ∉ vertices p) : Respects e p := by
  simp only [vertices, Finset.mem_union, not_or] at ha hb
  simp [Respects, ha.1, ha.2, hb.1, hb.2]

private theorem orient_left {p : Part V} {v : V} (hv : v ∈ vertices p)
    (hd : Disjoint p.1 p.2) :
    ∃ q : Part V, v ∈ q.1 ∧ Disjoint q.1 q.2 ∧ vertices q = vertices p ∧
      ∀ e, Respects e p → Respects e q := by
  rcases Finset.mem_union.mp hv with h | h
  · exact ⟨p, h, hd, rfl, fun _ he => he⟩
  · exact ⟨(p.2, p.1), h, hd.symm, Finset.union_comm _ _, fun _ he => ⟨he.2, he.1⟩⟩

private theorem orient_right {p : Part V} {v : V} (hv : v ∈ vertices p)
    (hd : Disjoint p.1 p.2) :
    ∃ q : Part V, v ∈ q.2 ∧ Disjoint q.1 q.2 ∧ vertices q = vertices p ∧
      ∀ e, Respects e p → Respects e q := by
  obtain ⟨q, hq, hdq, heq, hr⟩ := orient_left hv hd
  exact ⟨(q.2, q.1), hq, hdq.symm, (Finset.union_comm _ _).trans heq,
    fun e he => ⟨(hr e he).2, (hr e he).1⟩⟩

private theorem drop_part {F : Finset (Part V)} {es : List (Edge V)}
    (hF : Packed F) (hE : ∀ p ∈ F, ∀ e ∈ es, Respects e p)
    (e : Edge V) (p : Part V) (hp : p ∈ F)
    (hout : ∀ q ∈ F.erase p, e.left ∉ vertices q ∧ e.right ∉ vertices q) :
    ∃ H : Finset (Part V), Packed H ∧ (∀ q ∈ H, ∀ f ∈ e :: es, Respects f q) ∧
      F.card ≤ H.card + 1 := by
  refine ⟨F.erase p, packed_subset hF (Finset.erase_subset _ _), ?_, ?_⟩
  · intro q hq f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact respects_outside e q (hout q hq).1 (hout q hq).2
    · exact hE q (Finset.mem_of_mem_erase hq) f hf
  · rw [Finset.card_erase_of_mem hp, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p,hp⟩)]
 
private theorem join_parts {F : Finset (Part V)} {es : List (Edge V)}
    (hF : Packed F) (hE : ∀ p ∈ F, ∀ e ∈ es, Respects e p)
    (e : Edge V) (p q : Part V) (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q)
    (ha : e.left ∈ vertices p) (hb : e.right ∈ vertices q) :
    ∃ H : Finset (Part V), Packed H ∧ (∀ q ∈ H, ∀ f ∈ e :: es, Respects f q) ∧
      F.card ≤ H.card + 1 := by
  classical
  obtain ⟨l, hl, hdL, hLv, hL⟩ := orient_left ha (hF.1 p hp).1
  obtain ⟨r, hr, hdR, hRv, hR⟩ := orient_right hb (hF.1 q hq).1
  let w : Part V := (l.1 ∪ r.1, l.2 ∪ r.2)
  let rest := (F.erase p).erase q
  have hsup : vertices w = vertices p ∪ vertices q := by
    rw [← hLv, ← hRv]
    ext v
    simp only [w, vertices, Finset.mem_union]
    tauto
  have hsep : Disjoint (vertices l) (vertices r) := by
    rw [hLv, hRv]
    exact hF.2 p hp q hq hpq
  have hwSides : Disjoint w.1 w.2 := by
    refine Finset.disjoint_left.mpr (fun v hvL hvR => ?_)
    rcases Finset.mem_union.mp hvL with h1 | h1 <;>
      rcases Finset.mem_union.mp hvR with h2 | h2
    · exact Finset.disjoint_left.mp hdL h1 h2
    · exact Finset.disjoint_left.mp hsep (Finset.mem_union_left _ h1) (Finset.mem_union_right _ h2)
    · exact Finset.disjoint_left.mp hsep (Finset.mem_union_right _ h2) (Finset.mem_union_left _ h1)
    · exact Finset.disjoint_left.mp hdR h1 h2
  have hwNe : (vertices w).Nonempty := ⟨e.left, Finset.mem_union_left _
    (Finset.mem_union_left _ hl)⟩
  have hre (z : Part V) (hz : z ∈ rest) : z ∈ F ∧ z ≠ p ∧ z ≠ q := by
    have hh := Finset.mem_erase.mp hz
    have hj := Finset.mem_erase.mp hh.2
    exact ⟨hj.2, hj.1, hh.1⟩
  have hdis (z : Part V) (hz : z ∈ rest) : Disjoint (vertices w) (vertices z) := by
    have hm := hre z hz
    rw [hsup, Finset.disjoint_union_left]
    exact ⟨hF.2 p hp z hm.1 hm.2.1.symm, hF.2 q hq z hm.1 hm.2.2.symm⟩
  have hnot : w ∉ rest := by
    intro hh
    obtain ⟨v, hv⟩ := hwNe
    exact Finset.disjoint_left.mp (hdis w hh) hv hv
  refine ⟨insert w rest, ?_, ?_, ?_⟩
  · constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hh
      · exact ⟨hwSides, hwNe⟩
      · exact hF.1 z (hre z hh).1
    · intro x hx z hz hn
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hn rfl).elim
      · exact hdis _ hz
      · exact (hdis _ hx).symm
      · exact hF.2 x (hre x hx).1 z (hre z hz).1 hn
  · intro z hz f hf
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rcases List.mem_cons.mp hf with rfl | hf
      · have hu : e.left ∈ w.1 := Finset.mem_union_left _ hl
        have hv : e.right ∈ w.2 := Finset.mem_union_right _ hr
        have hu' : e.left ∉ w.2 := fun h => Finset.disjoint_left.mp hwSides hu h
        have hv' : e.right ∉ w.1 := fun h => Finset.disjoint_left.mp hwSides h hv
        simp [Respects, hu, hv, hu', hv']
      · have H1 := hL f (hE p hp f hf)
        have H2 := hR f (hE q hq f hf)
        simp only [Respects, w, Finset.mem_union] at *
        tauto
    · rcases List.mem_cons.mp hf with rfl | hf
      · have hm := hre z hz
        exact respects_outside e z
          (fun hu => Finset.disjoint_left.mp (hF.2 p hp z hm.1 hm.2.1.symm) ha hu)
          (fun hv => Finset.disjoint_left.mp (hF.2 q hq z hm.1 hm.2.2.symm) hb hv)
      · exact hE z (hre z hz).1 f hf
  · have hq' : q ∈ F.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hc₁ := Finset.card_erase_of_mem hp
    have hc₂ := Finset.card_erase_of_mem hq'
    have hpos₁ := Finset.card_pos.mpr ⟨p, hp⟩
    have hpos₂ := Finset.card_pos.mpr ⟨q, hq'⟩
    rw [Finset.card_insert_of_notMem hnot]
    change F.card ≤ ((F.erase p).erase q).card + 1 + 1
    omega

theorem insert_edge_certificate {F : Finset (Part V)} {es : List (Edge V)}
    (hF : Packed F) (hE : ∀ p ∈ F, ∀ e ∈ es, Respects e p) (e : Edge V) :
    ∃ H : Finset (Part V), Packed H ∧ (∀ q ∈ H, ∀ f ∈ e :: es, Respects f q) ∧
      F.card ≤ H.card + 1 := by
  classical
  by_cases hL : ∃ p ∈ F, e.left ∈ vertices p
  · obtain ⟨p, hp, ha⟩ := hL
    by_cases hR : ∃ q ∈ F, q ≠ p ∧ e.right ∈ vertices q
    · obtain ⟨q, hq, hn, hb⟩ := hR
      exact join_parts hF hE e p q hp hq hn.symm ha hb
    · refine drop_part hF hE e p hp (fun q hq => ?_)
      obtain ⟨hn, hqF⟩ := Finset.mem_erase.mp hq
      exact ⟨fun hx => Finset.disjoint_left.mp (hF.2 p hp q hqF hn.symm) ha hx,
        fun hx => hR ⟨q, hqF, hn, hx⟩⟩
  · by_cases hR : ∃ q ∈ F, e.right ∈ vertices q
    · obtain ⟨q, hq, hb⟩ := hR
      refine drop_part hF hE e q hq (fun p hp => ?_)
      obtain ⟨hn, hpF⟩ := Finset.mem_erase.mp hp
      exact ⟨fun hx => hL ⟨p, hpF, hx⟩,
        fun hx => Finset.disjoint_left.mp (hF.2 q hq p hpF hn.symm) hb hx⟩
    · refine ⟨F, hF, ?_, by omega⟩
      intro p hp f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact respects_outside e p (fun hx => hL ⟨p,hp,hx⟩) (fun hx => hR ⟨p,hp,hx⟩)
      · exact hE p hp f hf

theorem edge_list_certificate [Fintype V] (es : List (Edge V)) :
    ∃ F : Finset (Part V), Packed F ∧ (∀ p ∈ F, ∀ e ∈ es, Respects e p) ∧
      Fintype.card V ≤ es.length + F.card := by
  classical
  induction es with
  | nil =>
    let f : V → Part V := fun v => ({v}, ∅)
    have hf : Function.Injective f := by
      intro u v h
      have hh : ({u} : Finset V) = {v} := congrArg Prod.fst h
      simpa using hh
    refine ⟨Finset.univ.image f, ?_, by simp, ?_⟩
    · constructor
      · intro p hp
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
        simp [f, vertices]
      · intro p hp q hq hne
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
        have huv : u ≠ v := fun he => hne (congrArg f he)
        simp [f, vertices, huv]
    · rw [Finset.card_image_of_injective _ hf]
      simp
  | cons e es ih =>
    obtain ⟨F, hF, hE, hc⟩ := ih
    obtain ⟨H, hH, hE', hd⟩ := insert_edge_certificate hF hE e
    exact ⟨H, hH, hE', by simp only [List.length_cons]; omega⟩

theorem respected_balance {es : List (Edge V)} {p : Part V}
    (h : ∀ e ∈ es, Respects e p) : (∑ v ∈ p.1, degree es v) = ∑ v ∈ p.2, degree es v := by
  rw [degree_sum, degree_sum]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have hr := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [List.map_cons, List.sum_cons]
    rw [hr, he.1, he.2]
    ac_rfl

theorem balanced_certificate [Fintype V] {es : List (Edge V)} {b : V → ℕ}
    (hb : ∀ v, 0 < b v) (hdeg : degree es = b) :
    ∃ F : Finset (Part V), Packed F ∧ Balanced b F ∧ Fintype.card V ≤ es.length + F.card := by
  obtain ⟨F,hF,he,hc⟩ := edge_list_certificate es
  refine ⟨F, hF, ?_, hc⟩
  intro p hp
  have hs := respected_balance (he p hp)
  rw [hdeg] at hs
  have hN := (hF.1 p hp).2
  obtain ⟨v,hv⟩ := hN
  have nonzero (A : Finset V) (h : v ∈ A) : 0 < ∑ w ∈ A, b w :=
    (hb v).trans_le (Finset.single_le_sum (fun w _ => (hb w).le) h)
  have hpos : 0 < ∑ w ∈ p.1, b w := by
    rcases Finset.mem_union.mp hv with h | h
    · exact nonzero p.1 h
    · rw [hs]
      exact nonzero p.2 h
  have hpos' : 0 < ∑ w ∈ p.2, b w := hs ▸ hpos
  exact ⟨Finset.nonempty_of_ne_empty (by rintro h; simp [h] at hpos),
    Finset.nonempty_of_ne_empty (by rintro h; simp [h] at hpos'), hs⟩

private def demand (xs : List (V × ℕ)) : ℕ := (xs.map Prod.snd).sum

private def load (xs : List (V × ℕ)) (v : V) : ℕ :=
  (xs.map (fun x => if x.1 = v then x.2 else 0)).sum

private def PositiveLoads (xs : List (V × ℕ)) : Prop := ∀ x ∈ xs, 0 < x.2

private theorem loads_tail {p : V × ℕ} {xs : List (V × ℕ)} (h : PositiveLoads (p :: xs)) :
    PositiveLoads xs := fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem loads_cons {v : V} {a : ℕ} {xs : List (V × ℕ)}
    (ha : 0 < a) (hx : PositiveLoads xs) : PositiveLoads ((v,a) :: xs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ha
  · exact hx q hq

private theorem demand_pos {p : V × ℕ} {xs : List (V × ℕ)} (h : PositiveLoads (p :: xs)) :
    0 < demand (p :: xs) := by
  have hp := h p (by simp)
  change 0 < p.2 + demand xs
  omega

/-- Satisfy two lists of equal total loads by putting positive weights between
their heads and deleting each head once its residual load vanishes. -/
private theorem transport (xs ys : List (V × ℕ)) (hx : PositiveLoads xs) (hy : PositiveLoads ys)
    (hm : demand xs = demand ys) :
    ∃ es : List (Edge V), Positive es ∧ (∀ v, degree es v = load xs v + load ys v) ∧
      es.length ≤ xs.length + ys.length - 1 := by
  generalize hk : xs.length + ys.length = k
  induction k using Nat.strong_induction_on generalizing xs ys with
  | h k ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact ⟨[], by simp [Positive], by simp [degree, load], by simp⟩
      | cons q ys =>
        have hh := demand_pos hy
        simp [demand] at hm hh
        omega
    | cons p xs =>
      cases ys with
      | nil =>
        have hh := demand_pos hx
        simp [demand] at hm hh
        omega
      | cons q ys =>
        obtain ⟨u,a⟩ := p
        obtain ⟨v,b⟩ := q
        have ha : 0 < a := hx (u,a) (by simp)
        have hb : 0 < b := hy (v,b) (by simp)
        have hm' : a + demand xs = b + demand ys := hm
        have hk' : xs.length + 1 + (ys.length + 1) = k := hk
        have hxt := loads_tail hx
        have hyt := loads_tail hy
        rcases lt_trichotomy a b with hab | hab | hab
        · let zs := (v,b-a) :: ys
          have hz : demand xs = demand zs := by
            change demand xs = (b-a)+demand ys
            omega
          have hZ : PositiveLoads zs := loads_cons (by omega) hyt
          have hlt : xs.length + zs.length < k := by simp [zs]; omega
          obtain ⟨es, he, hd, hc⟩ := ih _ hlt xs zs hxt hZ hz rfl
          let e : Edge V := ⟨u,v,a⟩
          refine ⟨e :: es, ?_, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact ha
            · exact he f hf
          · intro j
            change edgeDegree e j + degree es j = load ((u,a)::xs) j + load ((v,b)::ys) j
            rw [hd]
            simp only [edgeDegree, e, zs, load, List.map_cons, List.sum_cons]
            split_ifs <;> omega
          · simp only [List.length_cons, zs] at *
            have hxne : xs ≠ [] := by
              intro h
              rw [h] at hz
              simp [demand,zs] at hz
              omega
            have hp := List.length_pos.mpr hxne
            omega
        · have hz : demand xs = demand ys := by omega
          have hlt : xs.length + ys.length < k := by omega
          obtain ⟨es, he, hd, hc⟩ := ih _ hlt xs ys hxt hyt hz rfl
          let e : Edge V := ⟨u,v,a⟩
          refine ⟨e :: es, ?_, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact ha
            · exact he f hf
          · intro j
            change edgeDegree e j + degree es j = load ((u,a)::xs) j + load ((v,b)::ys) j
            rw [hd]
            simp only [edgeDegree, e, load, hab, List.map_cons, List.sum_cons]
            omega
          · simp only [List.length_cons]
            omega
        · let zs := (u,a-b) :: xs
          have hz : demand zs = demand ys := by
            change (a-b)+demand xs = demand ys
            omega
          have hZ : PositiveLoads zs := loads_cons (by omega) hxt
          have hlt : zs.length + ys.length < k := by simp [zs]; omega
          obtain ⟨es, he, hd, hc⟩ := ih _ hlt zs ys hZ hyt hz rfl
          let e : Edge V := ⟨u,v,b⟩
          refine ⟨e :: es, ?_, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hb
            · exact he f hf
          · intro j
            change edgeDegree e j + degree es j = load ((u,a)::xs) j + load ((v,b)::ys) j
            rw [hd]
            simp only [edgeDegree,e,zs,load,List.map_cons,List.sum_cons]
            split_ifs <;> omega
          · simp only [List.length_cons, zs] at *
            have hyne : ys ≠ [] := by
              intro h
              rw [h] at hz
              simp [demand,zs] at hz
              omega
            have hp := List.length_pos.mpr hyne
            omega

def restrict (b : V → ℕ) (S : Finset V) (v : V) : ℕ := if v ∈ S then b v else 0

theorem restrict_union (b : V → ℕ) {A B : Finset V}
    (hd : Disjoint A B) (v : V) :
    restrict b (A ∪ B) v = restrict b A v + restrict b B v := by
  by_cases ha : v ∈ A
  · have hn : v ∉ B := Finset.disjoint_left.mp hd ha
    simp [restrict, ha, hn]
  · simp [restrict, ha]

private def stubs (b : V → ℕ) (A : Finset V) : List (V × ℕ) :=
  A.toList.map (fun v => (v,b v))

private theorem stubs_positive (b : V → ℕ) (A : Finset V) (hb : ∀ v ∈ A, 0 < b v) :
    PositiveLoads (stubs b A) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact hb v (Finset.mem_toList.mp hv)

private theorem demand_stubs (b : V → ℕ) (A : Finset V) :
    demand (stubs b A) = ∑ v ∈ A, b v := by
  simpa [demand, stubs, List.map_map, Function.comp_def] using Finset.sum_map_toList A b

private theorem load_stubs (b : V → ℕ) (A : Finset V) (v : V) :
    load (stubs b A) v = restrict b A v := by
  unfold load stubs restrict
  rw [List.map_map, Finset.sum_map_toList]
  exact Finset.sum_ite_eq' _ _ _

theorem realize_pair (b : V → ℕ) (hb : ∀ v, 0 < b v) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (hm : (∑ v ∈ A, b v) = ∑ v ∈ B, b v) :
    ∃ es : List (Edge V), Positive es ∧ degree es = restrict b (A ∪ B) ∧
      es.length + 1 ≤ (A ∪ B).card := by
  have hD : demand (stubs b A) = demand (stubs b B) := by simpa [demand_stubs] using hm
  obtain ⟨es,he,hf,hc⟩ := transport _ _
    (stubs_positive b A (fun v _ => hb v)) (stubs_positive b B (fun v _ => hb v)) hD
  refine ⟨es,he,?_ , ?_⟩
  · funext v
    rw [hf v, load_stubs, load_stubs, restrict_union b hd v]
  · rw [Finset.card_union_of_disjoint hd]
    have ha := Finset.card_pos.mpr hA
    have hb' := Finset.card_pos.mpr hB
    simp [stubs] at hc
    omega

def cover (F : Finset (Part V)) : Finset V := F.biUnion vertices

theorem realize_packing (b : V → ℕ) (hb : ∀ v, 0 < b v) (F : Finset (Part V))
    (hF : Packed F) (hB : Balanced b F) :
    ∃ es : List (Edge V), Positive es ∧ degree es = restrict b (cover F) ∧
      es.length + F.card ≤ (cover F).card := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨[], by simp [Positive], by funext v; simp [degree,restrict,cover], by simp [cover]⟩
  | @insert p F hn ih =>
    have hP := hF.1 p (Finset.mem_insert_self _ _)
    have hbal := hB p (Finset.mem_insert_self _ _)
    have hF' := packed_subset hF (Finset.subset_insert _ _)
    have hB' : Balanced b F := fun q hq => hB q (Finset.mem_insert_of_mem hq)
    obtain ⟨es,he,hd,hc⟩ := ih hF' hB'
    obtain ⟨fs,hf,hfd,hl⟩ := realize_pair b hb hbal.1 hbal.2.1 hP.1 hbal.2.2
    have hsep : Disjoint (vertices p) (cover F) := by
      apply (Finset.disjoint_biUnion_right _ _ _).mpr
      intro q hq
      have hpq : p ≠ q := fun h => hn (h ▸ hq)
      exact hF.2 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hq) hpq
    refine ⟨fs ++ es, positive_append hf he, ?_, ?_⟩
    · funext v
      rw [degree_append, hfd, hd]
      change restrict b (vertices p) v + restrict b (cover F) v = restrict b (cover (insert p F)) v
      rw [show cover (insert p F) = vertices p ∪ cover F from Finset.biUnion_insert, restrict_union b hsep]
    · rw [show cover (insert p F) = vertices p ∪ cover F from Finset.biUnion_insert,
        Finset.card_union_of_disjoint hsep, Finset.card_insert_of_notMem hn, List.length_append]
      exact by omega

end MO212623

#print axioms MO212623.total_degree
#print axioms MO212623.insert_edge_certificate
#print axioms MO212623.balanced_certificate
#print axioms MO212623.realize_pair
#print axioms MO212623.realize_packing
