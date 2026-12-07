module

@[expose] public section

namespace RichHyperbola

structure Edge where
  src : Nat
  dst : Nat
  strict : Bool
  deriving DecidableEq, Repr

structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def fiveSets : List Five := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 3, 5⟩, ⟨0, 1, 2, 3, 6⟩, ⟨0, 1, 2, 4, 5⟩,
  ⟨0, 1, 2, 4, 6⟩, ⟨0, 1, 2, 5, 6⟩, ⟨0, 1, 3, 4, 5⟩, ⟨0, 1, 3, 4, 6⟩,
  ⟨0, 1, 3, 5, 6⟩, ⟨0, 1, 4, 5, 6⟩, ⟨0, 2, 3, 4, 5⟩, ⟨0, 2, 3, 4, 6⟩,
  ⟨0, 2, 3, 5, 6⟩, ⟨0, 2, 4, 5, 6⟩, ⟨0, 3, 4, 5, 6⟩, ⟨1, 2, 3, 4, 5⟩,
  ⟨1, 2, 3, 4, 6⟩, ⟨1, 2, 3, 5, 6⟩, ⟨1, 2, 4, 5, 6⟩, ⟨1, 3, 4, 5, 6⟩,
  ⟨2, 3, 4, 5, 6⟩]

def code (a b c : Nat) : Nat := 49 * a + 7 * b + c

def sortCode (a b c : Nat) : Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  code lo (a + b + c - lo - hi) hi

def dominates (a b : Nat) : Bool :=
  decide (a / 49 < a / 7 % 7 ∧ a / 7 % 7 < a % 7 ∧
    b / 49 < b / 7 % 7 ∧ b / 7 % 7 < b % 7 ∧
    a / 49 ≤ b / 49 ∧ a / 7 % 7 ≤ b / 7 % 7 ∧ a % 7 ≤ b % 7 ∧ a ≠ b)

def tie (apex a b c d : Nat) : List Edge :=
  let extreme i := sortCode i a d
  let middle i := sortCode i b c
  [⟨extreme apex, middle apex, false⟩, ⟨middle apex, extreme apex, false⟩] ++
  (List.range 7).filterMap fun i =>
    if i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = apex then none
    else if i < apex then some ⟨middle i, extreme i, true⟩
    else some ⟨extreme i, middle i, true⟩

def alternatives (s : Five) : List Edge × List Edge × List Edge × List Edge × List Edge :=
  (tie s.a s.b s.c s.d s.e, tie s.b s.a s.c s.d s.e, tie s.c s.a s.b s.d s.e,
   tie s.d s.a s.b s.c s.e, tie s.e s.a s.b s.c s.d)

inductive Certificate where
  | clash (start : Nat) (path : List Edge)
  | fork (index : Nat) (a b c d e : Certificate)

def allowed (dominance : Nat → Nat → Bool) (extra : List Edge) (e : Edge) : Bool :=
  (e.strict && dominance e.src e.dst) || extra.any (fun other => decide (other = e))

def trace (dominance : Nat → Nat → Bool) (extra : List Edge) (start : Nat) :
    List Edge → Option (Nat × Bool)
  | [] => some (start, false)
  | e :: rest =>
      if e.src = start then
        if allowed dominance extra e then
          (trace dominance extra e.dst rest).map fun (dst, strict) => (dst, e.strict || strict)
        else none
      else none

def validate (dominance : Nat → Nat → Bool) (cert : Certificate) (extra : List Edge := []) : Bool :=
  match cert with
  | .clash start path => trace dominance extra start path == some (start, true)
  | .fork index a b c d e =>
    match fiveSets[index]? with
    | none => false
    | some s =>
      let (as, bs, cs, ds, es) := alternatives s
      validate dominance a (as ++ extra) && validate dominance b (bs ++ extra) &&
      validate dominance c (cs ++ extra) && validate dominance d (ds ++ extra) &&
      validate dominance e (es ++ extra)

def link {α : Type} (lt : α → α → Prop) (strict : Bool) (x y : α) : Prop :=
  if strict then lt x y else x = y

def holds {α : Type} (lt : α → α → Prop) (v : Nat → α) (e : Edge) : Prop :=
  link lt e.strict (v e.src) (v e.dst)

def follows {α : Type} (lt : α → α → Prop) (v : Nat → α) (es : List Edge) : Prop :=
  ∀ e ∈ es, holds lt v e

def someTie {α : Type} (lt : α → α → Prop) (v : Nat → α) (s : Five) : Prop :=
  let (as, bs, cs, ds, es) := alternatives s
  follows lt v as ∨ follows lt v bs ∨ follows lt v cs ∨ follows lt v ds ∨ follows lt v es

def obeys {α : Type} (lt : α → α → Prop) (v : Nat → α) (dominance : Nat → Nat → Bool) : Prop :=
  ∀ a b, dominance a b = true → lt (v a) (v b)

theorem link_trans {α : Type} {lt : α → α → Prop}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) {x y z : α} {a b : Bool}
    (ha : link lt a x y) (hb : link lt b y z) : link lt (a || b) x z := by
  cases a <;> cases b <;> simp [link] at ha hb ⊢
  · exact ha.trans hb
  · exact ha.symm ▸ hb
  · exact hb ▸ ha
  · exact trans ha hb

theorem allowed_sound {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {dominance : Nat → Nat → Bool} {extra : List Edge} {e : Edge}
    (hdom : obeys lt v dominance) (hfacts : follows lt v extra)
    (he : allowed dominance extra e = true) : holds lt v e := by
  simp only [allowed, Bool.or_eq_true, Bool.and_eq_true] at he
  rcases he with ⟨hstrict, hcomp⟩ | hmem
  · simpa [holds, link, hstrict] using hdom e.src e.dst hcomp
  · obtain ⟨other, hother, heq⟩ := List.any_eq_true.mp hmem
    have heq' : other = e := of_decide_eq_true heq
    exact heq' ▸ hfacts other hother

theorem trace_sound {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {dominance : Nat → Nat → Bool} {extra : List Edge}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hdom : obeys lt v dominance) (hfacts : follows lt v extra)
    {path : List Edge} {start dst : Nat} {strict : Bool}
    (ht : trace dominance extra start path = some (dst, strict)) : link lt strict (v start) (v dst) := by
  induction path generalizing start dst strict with
  | nil =>
    simp [trace] at ht
    rcases ht with ⟨rfl, rfl⟩
    rfl
  | cons e es ih =>
    by_cases hsrc : e.src = start
    · by_cases he : allowed dominance extra e = true
      · cases htail : trace dominance extra e.dst es with
        | none => simp [trace, hsrc, he, htail] at ht
        | some pair =>
          rcases pair with ⟨last, flag⟩
          have hfirst : link lt e.strict (v start) (v e.dst) := by
            rw [← hsrc]
            exact allowed_sound hdom hfacts he
          have hrest := ih htail
          simp [trace, hsrc, he, htail] at ht
          rcases ht with ⟨rfl, rfl⟩
          exact link_trans (lt := lt) trans hfirst hrest
      · simp [trace, hsrc, he] at ht
    · simp [trace, hsrc] at ht

theorem follows_append {α : Type} {lt : α → α → Prop} {v : Nat → α} {a b : List Edge}
    (ha : follows lt v a) (hb : follows lt v b) : follows lt v (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem validate_sound {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {dominance : Nat → Nat → Bool}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominance) (hgroups : ∀ s ∈ fiveSets, someTie lt v s)
    {cert : Certificate} {extra : List Edge} (h : validate dominance cert extra = true)
    (hfact : follows lt v extra) : False := by
  induction cert generalizing extra with
  | clash start path =>
    have hclash : trace dominance extra start path = some (start, true) := by
      simpa [validate] using h
    exact irrefl _ (trace_sound (lt := lt) (v := v) trans hdom hfact hclash)
  | fork index a b c d e iha ihb ihc ihd ihe =>
    cases hs : fiveSets[index]? with
    | none => simp [validate, hs] at h
    | some s =>
      have ht := hgroups s (List.mem_of_getElem? hs)
      simp [validate, hs, alternatives, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩
      rcases ht with ha' | hb' | hc' | hd' | he'
      · exact iha ha (follows_append ha' hfact)
      · exact ihb hb (follows_append hb' hfact)
      · exact ihc hc (follows_append hc' hfact)
      · exact ihd hd (follows_append hd' hfact)
      · exact ihe he (follows_append he' hfact)

def triplesOf (s : Five) : List Nat :=
  [code s.a s.b s.c, code s.a s.b s.d, code s.a s.b s.e, code s.a s.c s.d, code s.a s.c s.e,
   code s.a s.d s.e, code s.b s.c s.d, code s.b s.c s.e, code s.b s.d s.e, code s.c s.d s.e]

def matchesTie (a b p q r s t : Nat) : Bool :=
  let x := sortCode p q t
  let y := sortCode p r s
  decide ((a = x ∧ b = y) ∨ (a = y ∧ b = x))

def pairCovered (s : Five) (a b : Nat) : Bool :=
  decide (a = b) || (dominates a b || (dominates b a ||
    (matchesTie a b s.a s.b s.c s.d s.e || (matchesTie a b s.b s.a s.c s.d s.e ||
     (matchesTie a b s.c s.a s.b s.d s.e || (matchesTie a b s.d s.a s.b s.c s.e ||
      matchesTie a b s.e s.a s.b s.c s.d))))))

theorem pairs_covered :
    (fiveSets.all fun s => (triplesOf s).all fun a => (triplesOf s).all (pairCovered s a)) = true := by
  simp only [fiveSets, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- A tie at an apex implies the comparisons listed by `tie` at the other apexes. -/
def crossing {α : Type} (lt : α → α → Prop) (v : Nat → α) : Prop :=
  ∀ s ∈ fiveSets,
    let H := fun p a b c d => v (sortCode p a d) = v (sortCode p b c) → follows lt v (tie p a b c d)
    H s.a s.b s.c s.d s.e ∧ H s.b s.a s.c s.d s.e ∧ H s.c s.a s.b s.d s.e ∧
      H s.d s.a s.b s.c s.e ∧ H s.e s.a s.b s.c s.d

theorem matched_values {α : Type} {v : Nat → α} {u w p a b c d : Nat}
    (h : matchesTie u w p a b c d = true) (heq : v u = v w) :
    v (sortCode p a d) = v (sortCode p b c) := by
  simp [matchesTie] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact heq
  · exact heq.symm

def Rainbow {α : Type} (v : Nat → α) (s : Five) : Prop :=
  ∀ u ∈ triplesOf s, ∀ w ∈ triplesOf s, v u = v w → u = w

theorem non_rainbow_has_tie {α : Type} {lt : α → α → Prop} {v : Nat → α} {s : Five}
    (irrefl : ∀ x, ¬lt x x) (hdom : obeys lt v dominates) (hcross : crossing lt v)
    (hs : s ∈ fiveSets) (hnot : ¬ Rainbow v s) : someTie lt v s := by
  classical
  obtain ⟨u, hU⟩ := Classical.not_forall.mp hnot
  have hu : u ∈ triplesOf s := Classical.byContradiction fun h => hU fun hu => False.elim (h hu)
  obtain ⟨w, hW⟩ := Classical.not_forall.mp (fun h => hU fun _ => h)
  have hw : w ∈ triplesOf s := Classical.byContradiction fun h => hW fun hw => False.elim (h hw)
  have heq : v u = v w := Classical.byContradiction fun h => hW fun _ huw => False.elim (h huw)
  have hne : u ≠ w := fun h => hW fun _ _ => h
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pairs_covered s hs) u hu) w hw
  simp only [pairCovered, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hcross s hs
  rcases hp with h | h | h | h | h | h | h | h
  · exact (hne h).elim
  · have hu_lt_w := hdom u w h
    rw [heq] at hu_lt_w
    exact (irrefl _ hu_lt_w).elim
  · have hw_lt_u := hdom w u h
    rw [heq] at hw_lt_u
    exact (irrefl _ hw_lt_u).elim
  · exact Or.inl (h₀ (matched_values h heq))
  · exact Or.inr (Or.inl (h₁ (matched_values h heq)))
  · exact Or.inr (Or.inr (Or.inl (h₂ (matched_values h heq))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h₃ (matched_values h heq)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h₄ (matched_values h heq)))))

theorem seven_points {α : Type} {lt : α → α → Prop} {v : Nat → α} {cert : Certificate}
    (checked : validate dominates cert = true)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominates) (hcross : crossing lt v) : ∃ s ∈ fiveSets, Rainbow v s := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hgroups : ∀ s ∈ fiveSets, someTie lt v s := by
    intro s hs
    exact non_rainbow_has_tie irrefl hdom hcross hs fun hr => hnot ⟨s, hs, hr⟩
  have hnil : follows lt v [] := by
    intro e he
    exact (List.not_mem_nil he).elim
  exact validate_sound (lt := lt) (v := v) trans irrefl hdom hgroups checked hnil

end RichHyperbola
