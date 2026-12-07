module

public import HyperbolaCertificate

@[expose] public section

namespace RichHyperbola

/-- The five-subsets of the first six indices, in lexicographic order. -/
def sixFives : List Five := [0, 1, 3, 6, 10, 15].filterMap fun i => fiveSets[i]?

def candidateEdges (apices : List Nat) : List Edge :=
  (sixFives.zip apices).foldl (fun previous (s, apex) =>
    let (a, b, c, d, e) := alternatives s
    (if apex = s.a then a else if apex = s.b then b else if apex = s.c then c
      else if apex = s.d then d else e) ++ previous) []

inductive SixPointSearch where
  | cycle (start : Nat) (path : List Edge)
  | candidate (index : Nat)
  | split (a b c d e : SixPointSearch)

/-- At each five-subset, either the selected tie leads to a strict cycle or the
complete sequence of apices belongs to the supplied list. -/
def checkSixPointSearch (candidates : List (List Nat)) :
    SixPointSearch → List Nat → List Edge → Bool
  | .cycle start path, _, extra => trace dominates extra start path == some (start, true)
  | .candidate index, chosen, extra =>
    decide (candidates[index]? = some chosen.reverse ∧
      chosen.length = sixFives.length ∧ candidateEdges chosen.reverse = extra)
  | .split a b c d e, chosen, extra =>
    match sixFives[chosen.length]? with
    | none => false
    | some s =>
      let (as, bs, cs, ds, es) := alternatives s
      checkSixPointSearch candidates a (s.a :: chosen) (as ++ extra) &&
        checkSixPointSearch candidates b (s.b :: chosen) (bs ++ extra) &&
        checkSixPointSearch candidates c (s.c :: chosen) (cs ++ extra) &&
        checkSixPointSearch candidates d (s.d :: chosen) (ds ++ extra) &&
        checkSixPointSearch candidates e (s.e :: chosen) (es ++ extra)

/-- Checking the five root alternatives separately bounds the size of each kernel reduction. -/
theorem checkSixPointSearch_root {candidates : List (List Nat)} {a b c d e : SixPointSearch}
    (ha : checkSixPointSearch candidates a [0] (tie 0 1 2 3 4) = true)
    (hb : checkSixPointSearch candidates b [1] (tie 1 0 2 3 4) = true)
    (hc : checkSixPointSearch candidates c [2] (tie 2 0 1 3 4) = true)
    (hd : checkSixPointSearch candidates d [3] (tie 3 0 1 2 4) = true)
    (he : checkSixPointSearch candidates e [4] (tie 4 0 1 2 3) = true) :
    checkSixPointSearch candidates (.split a b c d e) [] [] = true := by
  have hfirst : sixFives[([] : List Nat).length]? = some ⟨0, 1, 2, 3, 4⟩ := by decide +kernel
  simp only [checkSixPointSearch, hfirst, alternatives, List.append_nil, Bool.and_eq_true]
  exact ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩

private theorem checkSixPointSearch_sound {α : Type} {lt : α → α → Prop} {v : Nat → α}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominates) (hties : ∀ s ∈ sixFives, someTie lt v s)
    {candidates : List (List Nat)} {search : SixPointSearch} {chosen : List Nat} {extra : List Edge}
    (h : checkSixPointSearch candidates search chosen extra = true) (hfact : follows lt v extra) :
    ∃ apices ∈ candidates, follows lt v (candidateEdges apices) := by
  induction search generalizing chosen extra with
  | cycle start path =>
    have hclash : trace dominates extra start path = some (start, true) := by
      simpa [checkSixPointSearch] using h
    exact (irrefl _ (trace_sound (lt := lt) (v := v) trans hdom hfact hclash)).elim
  | candidate index =>
    simp only [checkSixPointSearch, decide_eq_true_eq] at h
    refine ⟨chosen.reverse, List.mem_of_getElem? h.1, ?_⟩
    rw [h.2.2]
    exact hfact
  | split a b c d e iha ihb ihc ihd ihe =>
    cases hs : sixFives[chosen.length]? with
    | none => simp [checkSixPointSearch, hs] at h
    | some s =>
      have ht := hties s (List.mem_of_getElem? hs)
      simp only [checkSixPointSearch, hs, alternatives, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩
      rcases ht with ha' | hb' | hc' | hd' | he'
      · exact iha ha (follows_append ha' hfact)
      · exact ihb hb (follows_append hb' hfact)
      · exact ihc hc (follows_append hc' hfact)
      · exact ihd hd (follows_append hd' hfact)
      · exact ihe he (follows_append he' hfact)

/-- If none of the six five-subsets has distinct scores, one of the retained
tie patterns must occur. -/
theorem six_point_search_exhaustive {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {candidates : List (List Nat)} {search : SixPointSearch}
    (checked : checkSixPointSearch candidates search [] [] = true)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominates) (hcross : crossing lt v)
    (hnot : ∀ s ∈ sixFives, ¬ Rainbow v s) :
    ∃ apices ∈ candidates, follows lt v (candidateEdges apices) := by
  have hties : ∀ s ∈ sixFives, someTie lt v s := by
    intro s hs
    have hmem : s ∈ fiveSets := by
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hs
      exact List.mem_of_getElem? hi
    exact non_rainbow_has_tie irrefl hdom hcross hmem (hnot s hs)
  have hnil : follows lt v [] := by
    intro e he
    exact (List.not_mem_nil he).elim
  exact checkSixPointSearch_sound (lt := lt) (v := v) trans irrefl hdom hties checked hnil

end RichHyperbola
