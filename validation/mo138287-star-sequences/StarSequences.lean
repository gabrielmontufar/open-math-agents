import Mathlib

/-!
The weighted vertex-sequence problem from MathOverflow 138287.
An available vertex may be selected, after which it becomes unavailable
and all of its neighbors become available.
-/

noncomputable section

open scoped BigOperators

namespace MO138287

variable {V : Type*} [Fintype V] [DecidableEq V]

def near (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj v)

@[simp] theorem mem_near {G : SimpleGraph V} {u v : V} :
    u ∈ near G v ↔ G.Adj v u := by
  classical
  simp [near]

def move (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  (A.erase v) ∪ near G v

def Valid (G : SimpleGraph V) (A : Finset V) : List V → Prop
  | [] => True
  | v :: w => v ∈ A ∧ Valid G (move G A v) w

def endAt (G : SimpleGraph V) (A : Finset V) : List V → Finset V
  | [] => A
  | v :: w => endAt G (move G A v) w

def score (e : V → ℝ) (w : List V) : ℝ := (w.map e).sum

theorem valid_append (G : SimpleGraph V) (A : Finset V) (u v : List V) :
    Valid G A (u ++ v) ↔ Valid G A u ∧ Valid G (endAt G A u) v := by
  induction u generalizing A with
  | nil => simp [Valid, endAt]
  | cons a u ih => simp [Valid, endAt, ih, and_assoc]

theorem end_append (G : SimpleGraph V) (A : Finset V) (u v : List V) :
    endAt G A (u ++ v) = endAt G (endAt G A u) v := by
  induction u generalizing A with
  | nil => rfl
  | cons a u ih => exact ih (move G A a)

@[simp] theorem score_append (e : V → ℝ) (u v : List V) :
    score e (u ++ v) = score e u + score e v := by
  simp [score]

theorem survives (G : SimpleGraph V) {A : Finset V} {x : V} {w : List V}
    (hx : x ∈ A) (hw : x ∉ w) : x ∈ endAt G A w := by
  induction w generalizing A with
  | nil => exact hx
  | cons v w ih =>
    have hxv : x ≠ v := by
      rintro rfl
      exact hw (by simp)
    exact ih (by simp [move, hx, hxv]) (fun h => hw (List.mem_cons_of_mem _ h))

theorem valid_nodup (G : SimpleGraph V) {A : Finset V} {w : List V}
    (hn : w.Nodup) (hA : ∀ x ∈ w, x ∈ A) : Valid G A w := by
  induction w generalizing A with
  | nil => trivial
  | cons v w ih =>
    rw [List.nodup_cons] at hn
    refine ⟨hA v (by simp), ih hn.2 ?_⟩
    intro x hx
    have hxv : x ≠ v := by
      rintro rfl
      exact hn.1 hx
    have hxA := hA x (List.mem_cons_of_mem _ hx)
    simp [move, hxv, hxA]

theorem valid_mono (G : SimpleGraph V) {A B : Finset V} {w : List V}
    (h : A ⊆ B) (hw : Valid G A w) : Valid G B w := by
  induction w generalizing A B with
  | nil => trivial
  | cons v w ih =>
    refine ⟨h hw.1, ih ?_ hw.2⟩
    intro x hx
    simp only [move, Finset.mem_union, Finset.mem_erase] at hx ⊢
    exact hx.imp (fun hx => ⟨hx.1, h hx.2⟩) id

theorem score_nonneg (e : V → ℝ) {w : List V} (he : ∀ v ∈ w, 0 ≤ e v) :
    0 ≤ score e w := by
  induction w with
  | nil => simp [score]
  | cons v w ih =>
    have hv := he v (by simp)
    have htail := ih (fun u hu => he u (List.mem_cons_of_mem _ hu))
    change 0 ≤ e v + score e w
    exact add_nonneg hv htail

structure IsStar (G : SimpleGraph V) (c : V) (L : Finset V) : Prop where
  nonempty : L.Nonempty
  adj : ∀ v ∈ L, G.Adj c v

def starScore (e : V → ℝ) (c : V) (L : Finset V) : ℝ :=
  e c + ∑ v ∈ L, e v

def starMean (w : V → ℝ) (c : V) (L : Finset V) : ℝ :=
  starScore w c L / ((L.card : ℝ) + 1)

def FeasibleExcess (G : SimpleGraph V) (e : V → ℝ) : Prop :=
  ∀ (c : V) (L : Finset V), IsStar G c L → starScore e c L ≤ 0

theorem pair_le_zero {G : SimpleGraph V} {e : V → ℝ}
    (he : FeasibleExcess G e) {v u : V} (hvu : G.Adj v u) : e v + e u ≤ 0 := by
  have hs : IsStar G v {u} := ⟨by simp, by simpa using hvu⟩
  simpa [starScore] using he v {u} hs

def potential (e : V → ℝ) (A : Finset V) : ℝ := ∑ v ∈ A, max (e v) 0

theorem potential_nonneg (e : V → ℝ) (A : Finset V) : 0 ≤ potential e A :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem potential_union_le (e : V → ℝ) (A B : Finset V) :
    potential e (A ∪ B) ≤ potential e A + potential e B := by
  classical
  have hsum : potential e (A ∪ B) + potential e (A ∩ B) =
      potential e A + potential e B := by
    unfold potential
    exact Finset.sum_union_inter
  linarith [potential_nonneg e (A ∩ B)]

theorem neighbor_potential {G : SimpleGraph V} {e : V → ℝ}
    (he : FeasibleExcess G e) (v : V) :
    e v + potential e (near G v) ≤ max (e v) 0 := by
  classical
  let P := (near G v).filter (fun u => 0 < e u)
  have hsum : potential e (near G v) = ∑ u ∈ P, e u := by
    unfold potential
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : 0 < e u
    · simp [hu, max_eq_left hu.le]
    · simp [hu, max_eq_right (le_of_not_gt hu)]
  rw [hsum]
  by_cases hP : P.Nonempty
  · obtain ⟨u, hu⟩ := hP
    have hm := Finset.mem_filter.mp hu
    have hv := pair_le_zero he (mem_near.mp hm.1)
    have hnonpos : e v ≤ 0 := by linarith [hm.2]
    rw [max_eq_right hnonpos]
    exact he v P ⟨hP, fun x hx => mem_near.mp (Finset.mem_filter.mp hx).1⟩
  · have hnil : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    simp [hnil, le_max_left]

def loss (G : SimpleGraph V) (e : V → ℝ) (A : Finset V) (v : V) : ℝ :=
  potential e A - potential e (move G A v) - e v

theorem loss_nonneg {G : SimpleGraph V} {e : V → ℝ}
    (he : FeasibleExcess G e) {A : Finset V} {v : V} (hv : v ∈ A) :
    0 ≤ loss G e A v := by
  have heq : potential e (A.erase v) + max (e v) 0 = potential e A :=
    Finset.sum_erase_add _ _ hv
  have hu := potential_union_le e (A.erase v) (near G v)
  have hn := neighbor_potential he v
  unfold loss move
  linarith

def spent (G : SimpleGraph V) (e : V → ℝ) (A : Finset V) : List V → ℝ
  | [] => 0
  | v :: w => loss G e A v + spent G e (move G A v) w

theorem spent_append (G : SimpleGraph V) (e : V → ℝ) (A : Finset V) (u v : List V) :
    spent G e A (u ++ v) = spent G e A u + spent G e (endAt G A u) v := by
  induction u generalizing A with
  | nil => simp [spent, endAt]
  | cons x u ih => simp [spent, endAt, ih, add_assoc]

theorem accounting (G : SimpleGraph V) (e : V → ℝ) (A : Finset V) (w : List V) :
    spent G e A w + potential e (endAt G A w) + score e w = potential e A := by
  induction w generalizing A with
  | nil => simp [spent, endAt, score]
  | cons v w ih =>
    simp only [spent, endAt, score, List.map_cons, List.sum_cons] at *
    unfold loss
    linarith [ih (move G A v)]

theorem spent_nonneg {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e)
    {A : Finset V} {w : List V} (hw : Valid G A w) : 0 ≤ spent G e A w := by
  induction w generalizing A with
  | nil => simp [spent]
  | cons v w ih => exact add_nonneg (loss_nonneg he hw.1) (ih hw.2)

theorem upper_bound {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e)
    {A : Finset V} {w : List V} (hw : Valid G A w) : score e w ≤ potential e A := by
  linarith [accounting G e A w, spent_nonneg he hw, potential_nonneg e (endAt G A w)]

theorem starScore_excess (w : V → ℝ) (m : ℝ) (c : V) (L : Finset V) :
    starScore (fun v => w v - m) c L =
      starScore w c L - m * ((L.card : ℝ) + 1) := by
  simp only [starScore, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem exists_best_star (G : SimpleGraph V) (w : V → ℝ)
    (hG : ∃ a b, G.Adj a b) :
    ∃ m c L, IsStar G c L ∧ m = starMean w c L ∧
      FeasibleExcess G (fun v => w v - m) ∧ starScore (fun v => w v - m) c L = 0 := by
  classical
  let stars := (Finset.univ : Finset (V × Finset V)).filter
    (fun q => IsStar G q.1 q.2)
  have hn : stars.Nonempty := by
    obtain ⟨a, b, hab⟩ := hG
    refine ⟨(a, {b}), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨by simp, by simpa using hab⟩
  obtain ⟨⟨c, L⟩, hc, hm⟩ :=
    Finset.exists_max_image stars (fun q => starMean w q.1 q.2) hn
  let m := starMean w c L
  refine ⟨m, c, L, (Finset.mem_filter.mp hc).2, rfl, ?_, ?_⟩
  · intro v U hU
    have hle : starMean w v U ≤ m := hm (v, U)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
    have hpos : 0 < (U.card : ℝ) + 1 := by positivity
    change starScore w v U / ((U.card : ℝ) + 1) ≤ m at hle
    have hmul := (div_le_iff₀ hpos).mp hle
    rw [starScore_excess]
    linarith
  · have hpos : 0 < (L.card : ℝ) + 1 := by positivity
    have hmul : m * ((L.card : ℝ) + 1) = starScore w c L :=
      (div_eq_iff hpos.ne').mp rfl
    rw [starScore_excess, hmul, sub_self]

theorem normalize_star {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e)
    {c : V} {L : Finset V} (hL : IsStar G c L) (hz : starScore e c L = 0) :
    ∃ a U, IsStar G a U ∧ starScore e a U = 0 ∧ e a ≤ 0 ∧ ∀ u ∈ U, 0 ≤ e u := by
  classical
  by_cases hc : e c ≤ 0
  · refine ⟨c, L, hL, hz, hc, ?_⟩
    intro u hu
    have hsum := Finset.sum_erase_add L e hu
    unfold starScore at hz
    by_cases hE : (L.erase u).Nonempty
    · have hstar : IsStar G c (L.erase u) :=
        ⟨hE, fun v hv => hL.adj v (Finset.mem_of_mem_erase hv)⟩
      have hle := he c (L.erase u) hstar
      unfold starScore at hle
      linarith
    · have hn : L.erase u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
      simp [hn] at hsum
      linarith
  · obtain ⟨u, hu⟩ := hL.nonempty
    have hpair := pair_le_zero he (hL.adj u hu)
    have hsum := Finset.sum_erase_add L e hu
    have hrest : ∑ v ∈ L.erase u, e v ≤ 0 := by
      apply Finset.sum_nonpos
      intro v hv
      have hp := pair_le_zero he (hL.adj v (Finset.mem_of_mem_erase hv))
      linarith [lt_of_not_ge hc]
    unfold starScore at hz
    have heq : e u + e c = 0 := by linarith
    have hu0 : e u ≤ 0 := by linarith [lt_of_not_ge hc]
    exact ⟨u, {c}, ⟨by simp, by simpa using G.adj_symm (hL.adj u hu)⟩,
      by simpa [starScore] using heq, hu0, by simpa using (lt_of_not_ge hc).le⟩

theorem score_toList (e : V → ℝ) (L : Finset V) :
    score e L.toList = ∑ u ∈ L, e u := by
  exact Finset.sum_map_toList L e

theorem star_center_not_mem {G : SimpleGraph V} {c : V} {L : Finset V}
    (hL : IsStar G c L) : c ∉ L.toList := by
  intro h
  exact G.irrefl (hL.adj c (Finset.mem_toList.mp h))

theorem leaves_first {G : SimpleGraph V} {c : V} {L A : Finset V}
    (hL : IsStar G c L) (hA : L ⊆ A) :
    Valid G A (L.toList ++ [c]) ∧ L ⊆ endAt G A (L.toList ++ [c]) := by
  have hleaves := valid_nodup G L.nodup_toList (fun u hu => hA (Finset.mem_toList.mp hu))
  have hc : c ∈ endAt G A L.toList := by
    cases hlist : L.toList with
    | nil =>
      obtain ⟨u, hu⟩ := hL.nonempty
      have hm : u ∈ L.toList := Finset.mem_toList.mpr hu
      simp [hlist] at hm
    | cons u us =>
      have hm : u ∈ L := Finset.mem_toList.mp (by simp [hlist])
      have hca : c ∈ move G A u :=
        Finset.mem_union_right _ (mem_near.mpr (G.adj_symm (hL.adj u hm)))
      have htail : c ∉ us := by
        intro h
        exact (star_center_not_mem hL) (by rw [hlist]; exact List.mem_cons_of_mem _ h)
      simpa [hlist, endAt] using survives G hca htail
  constructor
  · exact (valid_append G A _ _).mpr ⟨hleaves, hc, trivial⟩
  · intro v hv
    rw [end_append]
    exact Finset.mem_union_right _ (mem_near.mpr (hL.adj v hv))

theorem center_first {G : SimpleGraph V} {c : V} {L A : Finset V}
    (hL : IsStar G c L) (hA : c ∈ A) :
    Valid G A (c :: L.toList) ∧ c ∈ endAt G A (c :: L.toList) := by
  let B := move G A c
  have hB : L ⊆ B := fun v hv =>
    Finset.mem_union_right _ (mem_near.mpr (hL.adj v hv))
  have hleaves := leaves_first (A := B) hL hB
  exact ⟨⟨hA, ((valid_append G B _ _).mp hleaves.1).1⟩,
    ((valid_append G B _ _).mp hleaves.1).2.1⟩

def repeatWord (u : List V) : ℕ → List V
  | 0 => []
  | n + 1 => u ++ repeatWord u n

@[simp] theorem length_repeatWord (u : List V) (n : ℕ) :
    (repeatWord u n).length = n * u.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

theorem score_repeat_zero (e : V → ℝ) (u : List V) (hz : score e u = 0) (n : ℕ) :
    score e (repeatWord u n) = 0 := by
  induction n with
  | zero => simp [repeatWord, score]
  | succ n ih => simp [repeatWord, hz, ih]

theorem repeat_state (G : SimpleGraph V) (u : List V) (P : Finset V → Prop)
    (h : ∀ A, P A → Valid G A u ∧ P (endAt G A u)) (n : ℕ) (A : Finset V)
    (hA : P A) : Valid G A (repeatWord u n) ∧ P (endAt G A (repeatWord u n)) := by
  induction n generalizing A with
  | zero => exact ⟨trivial, hA⟩
  | succ n ih =>
    obtain ⟨hv, hs⟩ := h A hA
    obtain ⟨hvr, hsr⟩ := ih (endAt G A u) hs
    refine ⟨(valid_append G A _ _).mpr ⟨hv, hvr⟩, ?_⟩
    rw [repeatWord, end_append]
    exact hsr

theorem arbitrary_length {G : SimpleGraph V} {e : V → ℝ} {c : V} {L : Finset V}
    (hL : IsStar G c L) (hz : starScore e c L = 0) (hpos : ∀ u ∈ L, 0 ≤ e u)
    (k : ℕ) :
    ∃ w : List V, w.length = k ∧ Valid G Finset.univ w ∧ 0 ≤ score e w := by
  let u := L.toList ++ [c]
  let p := L.card + 1
  let pref := L.toList.take (k % p)
  let blocks := repeatWord u (k / p)
  have hp : 0 < p := Nat.succ_pos _
  have hrem : k % p ≤ L.card := by
    have hh := Nat.mod_lt k hp
    unfold p at hh
    omega
  have hlen : u.length = p := by simp [u, p]
  have hprefix : pref.length = k % p := by
    simpa [pref, List.length_take] using Nat.min_eq_left hrem
  have hzero : score e u = 0 := by
    rw [show u = L.toList ++ [c] from rfl, score_append, score_toList]
    change (∑ v ∈ L, e v) + (e c + 0) = 0
    unfold starScore at hz
    linarith
  obtain ⟨hb, hs⟩ := repeat_state G u (fun A => L ⊆ A)
    (fun A hA => leaves_first hL hA) (k / p) Finset.univ (Finset.subset_univ _)
  have hm : ∀ v ∈ pref, v ∈ L := fun v hv =>
    Finset.mem_toList.mp (List.mem_of_mem_take hv)
  have hv : Valid G (endAt G Finset.univ blocks) pref :=
    valid_nodup G ((List.take_sublist _ _).nodup L.nodup_toList) (fun v hv => hs (hm v hv))
  refine ⟨blocks ++ pref, ?_, (valid_append G _ _ _).mpr ⟨hb, hv⟩, ?_⟩
  · rw [List.length_append, show blocks.length = k / p * p by simp [blocks, hlen], hprefix]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div k p
  · rw [score_append, show score e blocks = 0 from score_repeat_zero e u hzero _, zero_add]
    exact score_nonneg e (fun v hv => hpos v (hm v hv))

def positiveVertices (e : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => 0 < e v)

@[simp] theorem mem_positiveVertices {e : V → ℝ} {v : V} :
    v ∈ positiveVertices e ↔ 0 < e v := by
  classical
  simp [positiveVertices]

theorem optimal_prefix (e : V → ℝ) :
    score e (positiveVertices e).toList = potential e (Finset.univ : Finset V) := by
  classical
  rw [score_toList]
  unfold positiveVertices potential
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : 0 < e u
  · simp [hu, max_eq_left hu.le]
  · simp [hu, max_eq_right (le_of_not_gt hu)]

theorem attained_bound {G : SimpleGraph V} {e : V → ℝ} {c : V} {L : Finset V}
    (hL : IsStar G c L) (hz : starScore e c L = 0) (hc : e c ≤ 0) (q : ℕ) :
    ∃ w : List V, w.length = (positiveVertices e).card + q * (L.card + 1) ∧
      Valid G Finset.univ w ∧ score e w = potential e (Finset.univ : Finset V) := by
  let pref := (positiveVertices e).toList
  let u := c :: L.toList
  have hpref : Valid G Finset.univ pref :=
    valid_nodup G (positiveVertices e).nodup_toList (fun _ _ => Finset.mem_univ _)
  have hnc : c ∉ pref := by
    intro h
    exact (not_lt_of_ge hc) (mem_positiveVertices.mp (Finset.mem_toList.mp h))
  have hcenter := survives G (Finset.mem_univ c) hnc
  have hzero : score e u = 0 := by
    change e c + score e L.toList = 0
    rwa [score_toList]
  obtain ⟨hr, _⟩ := repeat_state G u (fun A => c ∈ A)
    (fun A hA => center_first (L := L) hL hA) q (endAt G Finset.univ pref) hcenter
  refine ⟨pref ++ repeatWord u q, ?_, (valid_append G _ _ _).mpr ⟨hpref, hr⟩, ?_⟩
  · simp [pref, u, Nat.add_comm]
  · rw [score_append, score_repeat_zero e u hzero q, add_zero]
    exact optimal_prefix e

/-- The greatest possible excess of a valid word from the initial availability. -/
def cap (e : V → ℝ) : ℝ := potential e (Finset.univ : Finset V)

def next (G : SimpleGraph V) (e : V → ℝ) (R : Finset (Finset V × ℝ)) :
    Finset (Finset V × ℝ) := by
  classical
  exact R.biUnion fun a =>
    ((Finset.univ : Finset V).filter fun v => v ∈ a.1 ∧ a.2 + loss G e a.1 v ≤ cap e).image
      fun v => (move G a.1 v, a.2 + loss G e a.1 v)

theorem mem_next (G : SimpleGraph V) (e : V → ℝ) {R : Finset (Finset V × ℝ)}
    {q : Finset V × ℝ} :
    q ∈ next G e R ↔ ∃ a ∈ R, ∃ v ∈ a.1,
      a.2 + loss G e a.1 v ≤ cap e ∧ q = (move G a.1 v, a.2 + loss G e a.1 v) := by
  classical
  simp only [next, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, v, ⟨hv, hc⟩, hq⟩
    exact ⟨a, ha, v, hv, hc, hq.symm⟩
  · rintro ⟨a, ha, v, hv, hc, hq⟩
    exact ⟨a, ha, v, ⟨hv, hc⟩, hq.symm⟩

def reached (G : SimpleGraph V) (e : V → ℝ) : ℕ → Finset (Finset V × ℝ)
  | 0 => {(Finset.univ, 0)}
  | n + 1 => next G e (reached G e n)

theorem mem_reached {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e)
    (k : ℕ) (q : Finset V × ℝ) :
    q ∈ reached G e k ↔ ∃ w : List V, w.length = k ∧ Valid G Finset.univ w ∧
      q = (endAt G Finset.univ w, spent G e Finset.univ w) ∧ spent G e Finset.univ w ≤ cap e := by
  induction k generalizing q with
  | zero =>
    simp only [reached, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], rfl, trivial, rfl, potential_nonneg e _⟩
    · rintro ⟨w, hlen, _, rfl, _⟩
      have hw : w = [] := List.length_eq_zero_iff.mp hlen
      subst w
      rfl
  | succ k ih =>
    rw [reached, mem_next]
    constructor
    · rintro ⟨a, ha, v, hv, hcap, hq⟩
      obtain ⟨u, hlen, hu, rfl, _⟩ := (ih _).mp ha
      refine ⟨u ++ [v], by simp [hlen], (valid_append G _ _ _).mpr ⟨hu, hv, trivial⟩,
        ?_, ?_⟩
      · simpa [end_append, spent_append, spent, endAt] using hq
      · simpa [spent_append, spent] using hcap
    · rintro ⟨w, hlen, hw, hq, hcap⟩
      have hn : w ≠ [] := by
        rintro rfl
        simp at hlen
      let u := w.dropLast
      let v := w.getLast hn
      have hsplit : u ++ [v] = w := List.dropLast_append_getLast hn
      rw [← hsplit] at hlen hw hq hcap
      have hk : u.length = k := by simpa using hlen
      obtain ⟨hu, hv⟩ := (valid_append G _ _ _).mp hw
      have hvm : v ∈ endAt G Finset.univ u := hv.1
      have hcap' : spent G e Finset.univ u + loss G e (endAt G Finset.univ u) v ≤ cap e := by
        simpa [spent_append, spent] using hcap
      have hprefix : spent G e Finset.univ u ≤ cap e := by
        linarith [loss_nonneg he hvm]
      refine ⟨(endAt G Finset.univ u, spent G e Finset.univ u),
        (ih _).mpr ⟨u, hk, hu, rfl, hprefix⟩, v, hvm, hcap', ?_⟩
      simpa [end_append, spent_append, endAt, spent] using hq

def positiveLosses (G : SimpleGraph V) (e : V → ℝ) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Finset V × V)).image
    (fun p => loss G e p.1 p.2)).filter (fun d => 0 < d)

theorem positive_loss_mem (G : SimpleGraph V) (e : V → ℝ) (A : Finset V) (v : V)
    (h : 0 < loss G e A v) : loss G e A v ∈ positiveLosses G e := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(A, v), Finset.mem_univ _, rfl⟩, h⟩

theorem finite_positive_lower (D : Finset ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ D, 0 < d → t ≤ d := by
  classical
  let S := D.filter (fun d => 0 < d)
  by_cases hS : S.Nonempty
  · have hm := Finset.min'_mem S hS
    exact ⟨S.min' hS, (Finset.mem_filter.mp hm).2,
      fun d hd hp => Finset.min'_le S d (Finset.mem_filter.mpr ⟨hd, hp⟩)⟩
  · refine ⟨1, zero_lt_one, fun d hd hp => False.elim (hS ?_)⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hp⟩⟩

theorem spent_as_sum {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e)
    {A : Finset V} {w : List V} (hw : Valid G A w) :
    ∃ ds : List ℝ, (∀ d ∈ ds, d ∈ positiveLosses G e) ∧ ds.sum = spent G e A w := by
  induction w generalizing A with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons v w ih =>
    obtain ⟨ds, hd, hs⟩ := ih hw.2
    by_cases hz : loss G e A v = 0
    · exact ⟨ds, hd, by simpa [spent, hz] using hs⟩
    · have hp : 0 < loss G e A v := lt_of_le_of_ne (loss_nonneg he hw.1) hz.symm
      refine ⟨loss G e A v :: ds, ?_, by simp [spent, hs]⟩
      intro d hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact positive_loss_mem G e A v hp
      · exact hd d hm

theorem lower_sum_by_length (t : ℝ) {ds : List ℝ} (hds : ∀ d ∈ ds, t ≤ d) :
    (ds.length : ℝ) * t ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := hds d (by simp)
    have htail := ih (fun x hx => hds x (List.mem_cons_of_mem _ hx))
    simpa [add_mul, add_comm] using add_le_add hd htail

def sumsUpTo (D : Finset ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | n + 1 => by
    classical
    exact insert 0 (D.biUnion fun d => (sumsUpTo D n).image (fun x => d + x))

theorem sum_mem_sumsUpTo (D : Finset ℝ) (n : ℕ) {ds : List ℝ}
    (hd : ∀ d ∈ ds, d ∈ D) (hlen : ds.length ≤ n) : ds.sum ∈ sumsUpTo D n := by
  classical
  induction n generalizing ds with
  | zero =>
    have hz : ds = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst ds
    simp [sumsUpTo]
  | succ n ih =>
    cases ds with
    | nil => simp [sumsUpTo]
    | cons d ds =>
      have htail : ds.length ≤ n := by simpa using hlen
      have hs := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) htail
      rw [sumsUpTo]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨d, hd d (by simp), Finset.mem_image.mpr ⟨ds.sum, hs, rfl⟩⟩)

theorem fixed_finite_cover {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e) :
    ∃ U : Finset (Finset V × ℝ), ∀ k, reached G e k ⊆ U := by
  classical
  let D := positiveLosses G e
  obtain ⟨t, ht, hmin⟩ := finite_positive_lower D
  obtain ⟨N, hN⟩ := exists_nat_gt (cap e / t)
  have hN' : cap e < (N : ℝ) * t := (div_lt_iff₀ ht).mp hN
  refine ⟨(Finset.univ : Finset (Finset V)).product (sumsUpTo D N), fun k q hq => ?_⟩
  obtain ⟨w, _, hw, rfl, hcap⟩ := (mem_reached he k q).mp hq
  obtain ⟨ds, hd, hs⟩ := spent_as_sum he hw
  have hsum : (ds.length : ℝ) * t ≤ ds.sum := lower_sum_by_length t (fun d hm => by
    have hD := hd d hm
    exact hmin d hD (Finset.mem_filter.mp hD).2)
  have hlen : ds.length ≤ N := by
    by_contra! h
    have hcast : (N : ℝ) ≤ (ds.length : ℝ) := by exact_mod_cast h.le
    have hmul := mul_le_mul_of_nonneg_right hcast ht.le
    linarith
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
  change spent G e Finset.univ w ∈ sumsUpTo D N
  rw [← hs]
  exact sum_mem_sumsUpTo D N hd hlen

theorem reached_eventually_periodic {G : SimpleGraph V} {e : V → ℝ}
    (he : FeasibleExcess G e) :
    ∃ i p : ℕ, 0 < p ∧ ∀ k ≥ i, reached G e (k + p) = reached G e k := by
  classical
  obtain ⟨U, hU⟩ := fixed_finite_cover he
  let f : ℕ → ↥(U.powerset) := fun k => ⟨reached G e k, Finset.mem_powerset.mpr (hU k)⟩
  have hf : ¬ Function.Injective f := not_injective_infinite_finite f
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    by_contra! h
    exact hf (fun {_ _} hab => h _ _ hab)
  have hv : reached G e a = reached G e b := congrArg Subtype.val hab
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ reached G e i = reached G e j := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, hv⟩
    · exact ⟨b, a, hgt, hv.symm⟩
  have htail (t : ℕ) : reached G e (i + t) = reached G e (j + t) := by
    induction t with
    | zero => exact heq
    | succ t ih =>
      rw [Nat.add_succ, Nat.add_succ, reached, reached, ih]
  refine ⟨i, j - i, by omega, fun k hk => ?_⟩
  have hm := htail (k - i)
  rw [show i + (k - i) = k by omega, show j + (k - i) = k + (j - i) by omega] at hm
  exact hm.symm

def stateValue (e : V → ℝ) (q : Finset V × ℝ) : ℝ := cap e - potential e q.1 - q.2

def maxExcess (G : SimpleGraph V) (e : V → ℝ) (k : ℕ) : ℝ := by
  classical
  exact (insert 0 ((reached G e k).image (stateValue e))).max' (Finset.insert_nonempty _ _)

theorem maxExcess_nonneg (G : SimpleGraph V) (e : V → ℝ) (k : ℕ) :
    0 ≤ maxExcess G e k := by
  classical
  unfold maxExcess
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem score_le_maxExcess {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e)
    {w : List V} (hw : Valid G Finset.univ w) : score e w ≤ maxExcess G e w.length := by
  classical
  by_cases hcap : spent G e Finset.univ w ≤ cap e
  · let q := (endAt G Finset.univ w, spent G e Finset.univ w)
    have hq : q ∈ reached G e w.length := (mem_reached he _ _).mpr ⟨w, rfl, hw, rfl, hcap⟩
    have hs : stateValue e q = score e w := by
      dsimp [stateValue, q, cap]
      linarith [accounting G e Finset.univ w]
    unfold maxExcess
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, hs⟩))
  · linarith [maxExcess_nonneg G e w.length, potential_nonneg e (endAt G Finset.univ w),
      show spent G e Finset.univ w + potential e (endAt G Finset.univ w) + score e w = cap e
        from accounting G e Finset.univ w]

theorem maxExcess_attained {G : SimpleGraph V} {e : V → ℝ} (he : FeasibleExcess G e)
    (k : ℕ) (h0 : ∃ w : List V, w.length = k ∧ Valid G Finset.univ w ∧ 0 ≤ score e w) :
    ∃ w : List V, w.length = k ∧ Valid G Finset.univ w ∧ score e w = maxExcess G e k := by
  classical
  have hm : maxExcess G e k ∈ insert 0 ((reached G e k).image (stateValue e)) :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with hz | hm
  · obtain ⟨w, hk, hw, hs⟩ := h0
    have hu := score_le_maxExcess he hw
    rw [hk] at hu
    refine ⟨w, hk, hw, le_antisymm hu ?_⟩
    rwa [hz]
  · obtain ⟨q, hq, hmax⟩ := Finset.mem_image.mp hm
    obtain ⟨w, hk, hw, rfl, _⟩ := (mem_reached he k q).mp hq
    refine ⟨w, hk, hw, ?_⟩
    dsimp [stateValue, cap] at hmax
    linarith [accounting G e Finset.univ w]

theorem score_excess (w : V → ℝ) (m : ℝ) (u : List V) :
    score (fun v => w v - m) u = score w u - (u.length : ℝ) * m := by
  induction u with
  | nil => simp [score]
  | cons v u ih =>
    simp only [score, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at *
    rw [ih]
    ring

structure IsMaximumScore (G : SimpleGraph V) (w : V → ℝ) (k : ℕ) (m : ℝ) : Prop where
  attained : ∃ u : List V, u.length = k ∧ Valid G Finset.univ u ∧ score w u = m
  upper : ∀ u : List V, u.length = k → Valid G Finset.univ u → score w u ≤ m

/-- For real vertex weights, the maximum has a star-mean slope and an eventually
periodic excess. The universal upper bound on that excess is attained on an
arithmetic progression. -/
theorem weighted_sequences (G : SimpleGraph V) (w : V → ℝ) (hG : ∃ a b, G.Adj a b) :
    ∃ m c L (M : ℕ → ℝ), IsStar G c L ∧ m = starMean w c L ∧
      (∀ a U, IsStar G a U → starMean w a U ≤ m) ∧
      (∀ k, IsMaximumScore G w k (M k)) ∧
      (∀ k, 0 ≤ M k - (k : ℝ) * m ∧ M k - (k : ℝ) * m ≤ cap (fun v => w v - m)) ∧
      (∀ q k, k = (positiveVertices (fun v => w v - m)).card + q * (L.card + 1) →
        M k - (k : ℝ) * m = cap (fun v => w v - m)) ∧
      (∃ i p : ℕ, 0 < p ∧ ∀ k ≥ i,
        M (k + p) - ((k + p : ℕ) : ℝ) * m = M k - (k : ℝ) * m) := by
  obtain ⟨m, c, L, hL, _, he, hz⟩ := exists_best_star G w hG
  let e : V → ℝ := fun v => w v - m
  obtain ⟨a, U, hU, hzU, ha, hpos⟩ := normalize_star he hL hz
  let M : ℕ → ℝ := fun k => maxExcess G e k + (k : ℝ) * m
  have hM k : M k - (k : ℝ) * m = maxExcess G e k := by simp [M]
  have hopt k := maxExcess_attained he k (arbitrary_length hU hzU hpos k)
  have hmean : m = starMean w a U := by
    have hm := starScore_excess w m a U
    change starScore (fun v => w v - m) a U = 0 at hzU
    have hden : ((U.card : ℝ) + 1) ≠ 0 := by positivity
    unfold starMean
    symm
    exact (div_eq_iff hden).mpr (by linarith)
  refine ⟨m, a, U, M, hU, hmean, ?_, ?_, ?_, ?_, ?_⟩
  · intro b L' hL'
    have hh := he b L' hL'
    rw [starScore_excess] at hh
    unfold starMean
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · intro k
    constructor
    · obtain ⟨u, hlen, hu, hscore⟩ := hopt k
      refine ⟨u, hlen, hu, ?_⟩
      have hs := score_excess w m u
      rw [hlen] at hs
      change score e u = maxExcess G e k at hscore
      dsimp [M]
      linarith
    · intro u hlen hu
      have hs := score_excess w m u
      have hle := score_le_maxExcess he hu
      change score e u ≤ maxExcess G e u.length at hle
      rw [hlen] at hs hle
      dsimp [M]
      linarith
  · intro k
    rw [hM]
    obtain ⟨u, _, hu, hs⟩ := hopt k
    exact ⟨maxExcess_nonneg G e k, hs ▸ upper_bound he hu⟩
  · intro q k hk
    obtain ⟨u, hlen, hu, hs⟩ := attained_bound hU hzU ha q
    have hh : u.length = k := hlen.trans hk.symm
    have hle := score_le_maxExcess he hu
    rw [hh] at hle
    change score e u = cap e at hs
    rw [hs] at hle
    rw [hM]
    obtain ⟨v, _, hv, hm⟩ := hopt k
    exact le_antisymm (hm ▸ upper_bound he hv) hle
  · obtain ⟨i, p, hp, hp'⟩ := reached_eventually_periodic he
    refine ⟨i, p, hp, fun k hk => ?_⟩
    rw [hM, hM]
    exact congrArg (fun R => (insert (0 : ℝ) (R.image (stateValue e))).max'
      (Finset.insert_nonempty _ _)) (hp' k hk)

end MO138287

#print axioms MO138287.upper_bound
#print axioms MO138287.exists_best_star
#print axioms MO138287.normalize_star
#print axioms MO138287.arbitrary_length
#print axioms MO138287.attained_bound
#print axioms MO138287.mem_reached
#print axioms MO138287.fixed_finite_cover
#print axioms MO138287.reached_eventually_periodic
#print axioms MO138287.maxExcess_attained
#print axioms MO138287.weighted_sequences
