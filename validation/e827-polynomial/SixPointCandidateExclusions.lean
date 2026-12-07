import SixPointApex
import SixPointCandidates

namespace RichHyperbola

private theorem candidate_edge_equal {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {apices : List Nat} {a b c d apex : Nat} (facts : follows lt v (candidateEdges apices))
    (h : ⟨sortCode apex a d, sortCode apex b c, false⟩ ∈ candidateEdges apices) :
    EqualAt v a b c d apex :=
  facts _ h

def RepeatedIndexCandidate (apices : List Nat) : Prop :=
  apices = [0, 5, 0, 3, 4, 1] ∨ apices = [0, 5, 1, 3, 4, 1] ∨
    apices = [4, 1, 2, 4, 0, 5] ∨ apices = [4, 1, 2, 5, 0, 5]

/-- The four retained patterns numbered 6, 9, 55 and 57 contain a strict cycle
once radius scores with repeated indices are included. -/
theorem crossing_rejects_apex_patterns {α : Type} {lt : α → α → Prop} {v : Nat → α}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (cross : CrossingAtAllApexes lt v) {apices : List Nat} (facts : follows lt v (candidateEdges apices))
    (h : RepeatedIndexCandidate apices) : False := by
  unfold RepeatedIndexCandidate at h
  rcases h with rfl | rfl | rfl | rfl
  · apply crossing_cycle_at_three (lt := lt) (v := v) trans irrefl cross <;>
      exact candidate_edge_equal facts (by decide +kernel)
  · apply crossing_cycle_at_three (lt := lt) (v := v) trans irrefl cross <;>
      exact candidate_edge_equal facts (by decide +kernel)
  · apply crossing_cycle_at_one (lt := lt) (v := v) trans irrefl cross <;>
      exact candidate_edge_equal facts (by decide +kernel)
  · apply crossing_cycle_at_one (lt := lt) (v := v) trans irrefl cross <;>
      exact candidate_edge_equal facts (by decide +kernel)

#print axioms crossing_rejects_apex_patterns

end RichHyperbola
