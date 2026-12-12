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

omit [DecidableEq V] in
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

omit [DecidableEq V] in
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
    rcases List.mem_cons.mp hf with hfe | hf
    · subst f
      exact respects_outside e q (hout q hq).1 (hout q hq).2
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
    · rcases List.mem_cons.mp hf with hfe | hf
      · subst f
        have hu : e.left ∈ w.1 := Finset.mem_union_left _ hl
        have hv : e.right ∈ w.2 := Finset.mem_union_right _ hr
        have hu' : e.left ∉ w.2 := fun h => Finset.disjoint_left.mp hwSides hu h
        have hv' : e.right ∉ w.1 := fun h => Finset.disjoint_left.mp hwSides h hv
        simp [Respects, hu, hv, hu', hv']
      · have H1 := hL f (hE p hp f hf)
        have H2 := hR f (hE q hq f hf)
        simp only [Respects, w, Finset.mem_union] at *
        tauto
    · rcases List.mem_cons.mp hf with hfe | hf
      · subst f
        have hm := hre z hz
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

/-- Process one more urn while losing at most one of the disjoint certificates. -/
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
      rcases List.mem_cons.mp hf with hfe | hf
      · subst f
        exact respects_outside e p (fun hx => hL ⟨p,hp,hx⟩) (fun hx => hR ⟨p,hp,hx⟩)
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
    rw [hr]
    simp only [he.1, he.2, add_comm]

/-- Positive degrees make both sides of every surviving certificate nonempty. -/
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

omit [DecidableEq V] in
private theorem loads_tail {p : V × ℕ} {xs : List (V × ℕ)} (h : PositiveLoads (p :: xs)) :
    PositiveLoads xs := fun x hx => h x (List.mem_cons_of_mem _ hx)

omit [DecidableEq V] in
private theorem loads_cons {v : V} {a : ℕ} {xs : List (V × ℕ)}
    (ha : 0 < a) (hx : PositiveLoads xs) : PositiveLoads ((v,a) :: xs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ha
  · exact hx q hq

omit [DecidableEq V] in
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
              simp [demand] at hz
              omega
            have hp := List.length_pos_of_ne_nil hxne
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
              simp [demand] at hz
              omega
            have hp := List.length_pos_of_ne_nil hyne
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

omit [DecidableEq V] in
private theorem stubs_positive (b : V → ℕ) (A : Finset V) (hb : ∀ v ∈ A, 0 < b v) :
    PositiveLoads (stubs b A) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact hb v (Finset.mem_toList.mp hv)

omit [DecidableEq V] in
private theorem demand_stubs (b : V → ℕ) (A : Finset V) :
    demand (stubs b A) = ∑ v ∈ A, b v := by
  simp [demand, stubs, List.map_map, Function.comp_def, Finset.sum_map_toList]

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
      change fs.length + 1 ≤ (vertices p).card at hl
      omega

omit [DecidableEq V] in
private theorem positive_cons {e : Edge V} {es : List (Edge V)}
    (hw : 0 < e.weight) (he : Positive es) : Positive (e :: es) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hw
  · exact he f hf

private theorem restrict_erase_add (b : V → ℕ) {S : Finset V} {u : V}
    (hu : u ∈ S) (v : V) :
    restrict b (S.erase u) v + (if u = v then b u else 0) = restrict b S v := by
  by_cases h : u = v
  · subst v
    simp [restrict,hu]
  · have hn : v ≠ u := fun he => h he.symm
    simp [restrict,Finset.mem_erase,h,hn]

private theorem sum_even (b : V → ℕ) (S : Finset V) (hb : ∀ x ∈ S, b x % 2 = 0) :
    (∑ x ∈ S, b x) % 2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hnot ih =>
    rw [Finset.sum_insert hnot]
    have hh := hb x (Finset.mem_insert_self _ _)
    have hh' := ih (fun y hy => hb y (Finset.mem_insert_of_mem hy))
    omega

private theorem realizes_two_ordered (u v : V) (x y : ℕ) (hx : 0 < x)
    (hxy : x ≤ y) (hparity : x % 2 = y % 2) :
    ∃ es : List (Edge V), Positive es ∧
      (∀ k, degree es k = (if u = k then x else 0) + (if v = k then y else 0)) ∧
      es.length ≤ 2 := by
  let e : Edge V := ⟨u,v,x⟩
  by_cases heq : x = y
  · refine ⟨[e], positive_cons hx (by simp [Positive]), ?_, by simp⟩
    intro k
    simp [degree, edgeDegree, e, heq]
  · let f : Edge V := ⟨v,v,(y-x)/2⟩
    have hf : 0 < f.weight := by change 0 < (y-x)/2; omega
    refine ⟨[e,f], positive_cons hx (positive_cons hf (by simp [Positive])), ?_, by simp⟩
    intro k
    simp only [degree, edgeDegree, e, f, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

private theorem realizes_two (u v : V) (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hparity : x % 2 = y % 2) :
    ∃ es : List (Edge V), Positive es ∧
      (∀ k, degree es k = (if u = k then x else 0) + (if v = k then y else 0)) ∧
      es.length ≤ 2 := by
  rcases le_total x y with h | h
  · exact realizes_two_ordered u v x y hx h hparity
  · obtain ⟨es,he,hd,hc⟩ := realizes_two_ordered v u y x hy h hparity.symm
    exact ⟨es, he, fun k => (hd k).trans (Nat.add_comm _ _), hc⟩

/-- An even total of positive integer degrees can be realized with at most one
edge per vertex. Even vertices use loops and odd vertices are paired. -/
theorem realize_even_subset (b : V → ℕ) (hb : ∀ v, 0 < b v) (S : Finset V)
    (hS : (∑ v ∈ S, b v) % 2 = 0) :
    ∃ es : List (Edge V), Positive es ∧ degree es = restrict b S ∧ es.length ≤ S.card := by
  classical
  generalize hk : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hc := Finset.card_erase_of_mem hu
      have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨u,hu⟩)
      have hlt : (S.erase u).card < k := by omega
      have hsum := Finset.sum_erase_add S b hu
      by_cases heven : b u % 2 = 0
      · have hrem : (∑ v ∈ S.erase u, b v) % 2 = 0 := by omega
        obtain ⟨es, he, hd, hn⟩ := ih _ hlt (S.erase u) hrem rfl
        let e : Edge V := ⟨u,u,b u/2⟩
        have hw : 0 < e.weight := by
          have h := hb u
          change 0 < b u / 2
          omega
        refine ⟨e :: es, positive_cons hw he, ?_, ?_⟩
        · funext v
          change edgeDegree e v + degree es v = restrict b S v
          rw [hd, ← restrict_erase_add b hu v]
          simp only [edgeDegree, e]
          split_ifs <;> omega
        · simp only [List.length_cons]
          omega
      · have hodd : ∃ v ∈ S.erase u, b v % 2 ≠ 0 := by
          by_contra! hh
          have hf := sum_even b (S.erase u) hh
          exact heven (by omega)
        obtain ⟨v, hv, hvOdd⟩ := hodd
        let R := (S.erase u).erase v
        have hsum' := Finset.sum_erase_add (S.erase u) b hv
        have hrem : (∑ z ∈ R, b z) % 2 = 0 := by
          dsimp [R]
          omega
        have hRest : R.card = (S.erase u).card - 1 := Finset.card_erase_of_mem hv
        have hRlt : R.card < k := by omega
        have hRpos := Finset.card_pos.mpr (show (S.erase u).Nonempty from ⟨v,hv⟩)
        obtain ⟨es,he,hd,hn⟩ := ih _ hRlt R hrem rfl
        obtain ⟨fs,hf,hdf,hc'⟩ := realizes_two u v (b u) (b v) (hb u) (hb v) (by omega)
        refine ⟨fs ++ es, positive_append hf he, ?_, ?_⟩
        · funext w
          rw [degree_append, hd, hdf w, ← restrict_erase_add b hu w,
            ← restrict_erase_add b hv w]
          ac_rfl
        · rw [List.length_append]
          omega
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      exact ⟨[], by simp [Positive], by funext v; simp [degree,restrict], by simp⟩

private theorem split_edge {es : List (Edge V)} (he : Positive es) (h : es.length < mass es) :
    ∃ fs : List (Edge V), Positive fs ∧ degree fs = degree es ∧ mass fs = mass es ∧
      fs.length = es.length + 1 := by
  induction es with
  | nil => simp [mass] at h
  | cons e es ih =>
    have hp := he e (by simp)
    have ht : Positive es := fun w hw => he w (List.mem_cons_of_mem _ hw)
    by_cases hw : 1 < e.weight
    · let f : Edge V := ⟨e.left,e.right,1⟩
      let g : Edge V := ⟨e.left,e.right,e.weight-1⟩
      have hg : 0 < g.weight := by change 0 < e.weight-1; omega
      refine ⟨f :: g :: es, positive_cons (by change 0 < (1 : ℕ); decide) (positive_cons hg ht), ?_, ?_, by simp⟩
      · funext v
        change edgeDegree f v + (edgeDegree g v + degree es v) =
            edgeDegree e v + degree es v
        simp only [edgeDegree, f, g]
        split_ifs <;> omega
      · change 1 + (e.weight - 1 + mass es) = e.weight + mass es
        omega
    · have htail : es.length < mass es := by
        change es.length + 1 < e.weight + mass es at h
        omega
      obtain ⟨fs,hf,hd,hm,hl⟩ := ih ht htail
      refine ⟨e :: fs, positive_cons hp hf, ?_, ?_, by simp [hl]⟩
      · funext v
        change edgeDegree e v + degree fs v = edgeDegree e v + degree es v
        rw [hd]
      · change e.weight + mass fs = e.weight + mass es
        rw [hm]

theorem extend_allocation {es : List (Edge V)} (he : Positive es) (k : ℕ)
    (hk : es.length + k ≤ mass es) :
    ∃ fs : List (Edge V), Positive fs ∧ degree fs = degree es ∧ fs.length = es.length + k := by
  induction k generalizing es with
  | zero => exact ⟨es, he, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨fs,hf,hd,hm,hl⟩ := split_edge he (by omega)
    have hbound : fs.length + k ≤ mass fs := by omega
    obtain ⟨gs,hg,hgd,hgl⟩ := ih hf hbound
    exact ⟨gs, hg, hgd.trans hd, by omega⟩

variable [Fintype V]

def total (b : V → ℕ) : ℕ := ∑ v, b v

theorem total_restrict (b : V → ℕ) (S : Finset V) :
    total (restrict b S) = ∑ v ∈ S, b v := by
  unfold total restrict
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

def EqualUrns (b : V → ℕ) (n : ℕ) : Prop :=
  ∃ es : List (Edge V), Positive es ∧ degree es = b ∧ es.length = n

theorem equal_urns_iff (b : V → ℕ) (hb : ∀ v, 0 < b v) (n : ℕ) :
    EqualUrns b n ↔ total b % 2 = 0 ∧ 2 * n ≤ total b ∧
      ∃ F : Finset (Part V), Packed F ∧ Balanced b F ∧ Fintype.card V ≤ n + F.card := by
  classical
  constructor
  · rintro ⟨es,he,hd,hl⟩
    have h := total_degree es
    rw [hd] at h
    change total b = 2 * mass es at h
    have hp := length_le_mass he
    obtain ⟨F,hF,hB,hc⟩ := balanced_certificate hb hd
    exact ⟨by omega, by omega, F,hF,hB,by omega⟩
  · rintro ⟨hEven, hBound, F, hF, hB, hLower⟩
    obtain ⟨es,he,hed,heLen⟩ := realize_packing b hb F hF hB
    let A := cover F
    let B := (Finset.univ : Finset V) \ A
    have hAB : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb' => (Finset.mem_sdiff.mp hb').2 ha)
    have hUn : A ∪ B = Finset.univ := by
      ext v
      by_cases h : v ∈ A <;> simp [B, h]
    have hTot := total_degree es
    change total (degree es) = 2 * mass es at hTot
    rw [hed, total_restrict] at hTot
    have hSplit : (∑ v ∈ A, b v) + (∑ v ∈ B, b v) = total b := by
      rw [← Finset.sum_union hAB, hUn]
      rfl
    have hEvenB : (∑ v ∈ B, b v) % 2 = 0 := by
      change (∑ v ∈ A, b v) = 2 * mass es at hTot
      omega
    obtain ⟨fs,hf,hfd,hfLen⟩ := realize_even_subset b hb B hEvenB
    let gs := es ++ fs
    have hg : Positive gs := positive_append he hf
    have hgd : degree gs = b := by
      funext v
      change degree (es ++ fs) v = b v
      rw [degree_append, hed, hfd]
      change restrict b A v + restrict b B v = b v
      rw [← restrict_union b hAB, hUn]
      simp [restrict]
    have hCard : A.card + B.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hAB, hUn]
      simp
    have hl : gs.length ≤ n := by
      change (es ++ fs).length ≤ n
      rw [List.length_append]
      change es.length + F.card ≤ A.card at heLen
      omega
    have hgm := total_degree gs
    rw [hgd] at hgm
    change total b = 2 * mass gs at hgm
    obtain ⟨zs,hz,hzd,hzLen⟩ := extend_allocation (es := gs) hg (n - gs.length) (by omega)
    exact ⟨zs,hz,hzd.trans hgd,by omega⟩

/-- Existence and sharpness of the maximum packing of disjoint balanced pairs. -/
theorem balanced_pack_optimum (b : V → ℕ) (hb : ∀ v, 0 < b v) :
    ∃ beta : ℕ, (∃ F : Finset (Part V), Packed F ∧ Balanced b F ∧ F.card = beta) ∧
      (∀ F : Finset (Part V), Packed F → Balanced b F → F.card ≤ beta) ∧
      ∀ n, EqualUrns b n ↔
        total b % 2 = 0 ∧ Fintype.card V - beta ≤ n ∧ n ≤ total b / 2 := by
  classical
  let valid := (Finset.univ : Finset (Finset (Part V))).filter (fun F => Packed F ∧ Balanced b F)
  have hn : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Packed,Balanced]⟩⟩
  obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image valid Finset.card hn
  have hp := (Finset.mem_filter.mp hF).2
  refine ⟨F.card, ⟨F,hp.1,hp.2,rfl⟩, fun G hg1 hg2 =>
    hmax G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1,hg2⟩), ?_⟩
  intro n
  rw [equal_urns_iff b hb n]
  constructor
  · rintro ⟨he,hu,G,hg1,hg2,hl⟩
    have hh := hmax G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1,hg2⟩)
    exact ⟨he, by omega, by omega⟩
  · rintro ⟨he,hl,hu⟩
    exact ⟨he, by omega, F,hp.1,hp.2,by omega⟩

structure Urn (V : Type*) where
  left : V
  right : V
  leftSize : ℕ
  rightSize : ℕ

def urnAt (u : Urn V) (v : V) : ℕ :=
  (if u.left = v then u.leftSize else 0) + (if u.right = v then u.rightSize else 0)

def urnDegree (us : List (Urn V)) (v : V) : ℕ := (us.map (fun u => urnAt u v)).sum

def urnMass (us : List (Urn V)) : ℕ := (us.map (fun u => u.leftSize + u.rightSize)).sum

def urnCost (us : List (Urn V)) : ℕ := (us.map (fun u => max u.leftSize u.rightSize)).sum

theorem urn_total_degree (us : List (Urn V)) : total (urnDegree us) = urnMass us := by
  induction us with
  | nil => simp [total,urnDegree,urnMass]
  | cons u us ih =>
    change (∑ v : V, (urnAt u v + urnDegree us v)) = u.leftSize + u.rightSize + urnMass us
    rw [Finset.sum_add_distrib, show (∑ v : V, urnDegree us v) = urnMass us from ih]
    simp [urnAt,Finset.sum_add_distrib,Finset.sum_ite_eq]

private theorem one_urn_bound (a b : ℕ) :
    a + b ≤ 2 * max a b ∧ (2 * max a b = a + b ↔ a = b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

omit [DecidableEq V] [Fintype V] in
theorem urn_mass_le_twice_cost (us : List (Urn V)) : urnMass us ≤ 2 * urnCost us := by
  induction us with
  | nil => simp [urnMass,urnCost]
  | cons u us ih =>
    have h := (one_urn_bound u.leftSize u.rightSize).1
    change u.leftSize + u.rightSize + urnMass us ≤
      2 * (max u.leftSize u.rightSize + urnCost us)
    omega

omit [DecidableEq V] [Fintype V] in
theorem average_cost_iff_equal_sizes (us : List (Urn V)) :
    2 * urnCost us = urnMass us ↔ ∀ u ∈ us, u.leftSize = u.rightSize := by
  induction us with
  | nil => simp [urnCost, urnMass]
  | cons u us ih =>
    have hHead := one_urn_bound u.leftSize u.rightSize
    have hTail := urn_mass_le_twice_cost us
    change 2 * (max u.leftSize u.rightSize + urnCost us) =
        u.leftSize + u.rightSize + urnMass us ↔ _
    constructor
    · intro h v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hHead.2.mp (by omega)
      · exact ih.mp (by omega) v hv
    · intro h
      have hu := hHead.2.mpr (h u (by simp))
      have ht := ih.mpr (fun v hv => h v (List.mem_cons_of_mem _ hv))
      omega

private def toEdge (u : Urn V) : Edge V := ⟨u.left,u.right,u.leftSize⟩

private def ofEdge (e : Edge V) : Urn V := ⟨e.left,e.right,e.weight,e.weight⟩

omit [Fintype V] in
private theorem edges_of_equal {us : List (Urn V)}
    (h : ∀ u ∈ us, u.leftSize = u.rightSize) : degree (us.map toEdge) = urnDegree us := by
  funext v
  induction us with
  | nil => rfl
  | cons u us ih =>
    have hu := h u (by simp)
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change edgeDegree (toEdge u) v + degree (us.map toEdge) v = urnAt u v + urnDegree us v
    rw [ht]
    simp [toEdge,edgeDegree,urnAt,hu]

def AverageAttainable (b : V → ℕ) (n : ℕ) : Prop :=
  ∃ us : List (Urn V), (∀ u ∈ us, 0 < u.leftSize ∧ 0 < u.rightSize) ∧
    urnDegree us = b ∧ us.length = n ∧ 2 * urnCost us = total b

theorem average_iff_edges (b : V → ℕ) (n : ℕ) : AverageAttainable b n ↔ EqualUrns b n := by
  constructor
  · rintro ⟨us, hpositive, hd, hl, hcost⟩
    have hmass := urn_total_degree us
    rw [hd] at hmass
    have he := (average_cost_iff_equal_sizes us).mp (hcost.trans hmass)
    refine ⟨us.map toEdge, ?_, (edges_of_equal he).trans hd, by simpa using hl⟩
    intro e heE
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp heE
    exact (hpositive u hu).1
  · rintro ⟨es,hp,hd,hl⟩
    let us := es.map ofEdge
    have hpositive (u : Urn V) (hu : u ∈ us) : 0 < u.leftSize ∧ 0 < u.rightSize := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact ⟨hp e he,hp e he⟩
    have heq (u : Urn V) (hu : u ∈ us) : u.leftSize = u.rightSize := by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hu
      rfl
    have hmap : us.map toEdge = es := by
      simp [us, List.map_map, Function.comp_def, toEdge, ofEdge]
    have hdegree := edges_of_equal heq
    rw [hmap,hd] at hdegree
    have hmass := urn_total_degree us
    rw [← hdegree] at hmass
    exact ⟨us,hpositive,hdegree.symm,by simpa [us] using hl,
      ((average_cost_iff_equal_sizes us).mpr heq).trans hmass.symm⟩

theorem average_attainable_iff (b : V → ℕ) (hb : ∀ v, 0 < b v) (n : ℕ) :
    AverageAttainable b n ↔ total b % 2 = 0 ∧ 2 * n ≤ total b ∧
      ∃ F : Finset (Part V), Packed F ∧ Balanced b F ∧ Fintype.card V ≤ n + F.card :=
  (average_iff_edges b n).trans (equal_urns_iff b hb n)

/-- For positive even inputs and one fewer urn than inputs, the decision problem
is exactly equal subset sum on two disjoint nonempty sets. -/
theorem one_fewer_urn_iff (b : V → ℕ) (hb : ∀ v, 0 < b v) (heven : ∀ v, b v % 2 = 0)
    (hcard : 0 < Fintype.card V) :
    AverageAttainable b (Fintype.card V - 1) ↔
      ∃ A B : Finset V, Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
        (∑ v ∈ A, b v) = ∑ v ∈ B, b v := by
  rw [average_attainable_iff b hb]
  constructor
  · rintro ⟨_, _, F, hF, hB, hLower⟩
    have hn : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p,hp⟩ := hn
    exact ⟨p.1,p.2,(hF.1 p hp).1,(hB p hp).1,(hB p hp).2.1,(hB p hp).2.2⟩
  · rintro ⟨A,B,hd,hA,hB,hs⟩
    have hev : total b % 2 = 0 := sum_even b Finset.univ (fun x _ => heven x)
    have hTwo : 2 * Fintype.card V ≤ total b := by
      have hpoint (x : V) : 2 ≤ b x := by have := hb x; have := heven x; omega
      have hh := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hpoint x)
      simpa [total, Finset.sum_const, Nat.mul_comm] using hh
    let p : Part V := (A,B)
    refine ⟨hev,by omega,{p},?_,?_,by simp; omega⟩
    · constructor
      · intro q hq
        have hh := Finset.mem_singleton.mp hq
        subst q
        exact ⟨hd,⟨hA.choose,Finset.mem_union_left _ hA.choose_spec⟩⟩
      · intro q hq r hr hn
        exact (hn ((Finset.mem_singleton.mp hq).trans (Finset.mem_singleton.mp hr).symm)).elim
    · intro q hq
      have hh := Finset.mem_singleton.mp hq
      subst q
      exact ⟨hA,hB,hs⟩

end MO212623

#print axioms MO212623.total_degree
#print axioms MO212623.insert_edge_certificate
#print axioms MO212623.balanced_certificate
#print axioms MO212623.realize_pair
#print axioms MO212623.realize_packing
#print axioms MO212623.realize_even_subset
#print axioms MO212623.extend_allocation
#print axioms MO212623.equal_urns_iff
#print axioms MO212623.balanced_pack_optimum
#print axioms MO212623.average_attainable_iff
#print axioms MO212623.one_fewer_urn_iff
