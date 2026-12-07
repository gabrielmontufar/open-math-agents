import SixPointAllWeightCases
import SixPointRainbowTransfer
import SixPointRadiusCrossing
import SixPointResidualPolynomialCases

namespace RichHyperbola

private def repeatedCandidates : List (List ℕ) :=
  [[0, 5, 0, 3, 4, 1], [0, 5, 1, 3, 4, 1], [4, 1, 2, 4, 0, 5], [4, 1, 2, 5, 0, 5]]

private inductive CandidateIndex where
  | weighted (index : Nat)
  | repeated (index : Nat)
  | scaleBounded (index : Nat)

/-- Positions in the three lists of exclusions, in the order of the exhaustive tie table. -/
private def candidatePositions : List CandidateIndex :=
  [.weighted 0, .weighted 1, .scaleBounded 0, .weighted 2, .scaleBounded 1,
   .repeated 0, .weighted 3, .weighted 4, .repeated 1, .weighted 5,
   .weighted 6, .weighted 7, .weighted 8, .weighted 9, .weighted 10,
   .scaleBounded 2, .weighted 11, .scaleBounded 3, .scaleBounded 4, .weighted 12,
   .weighted 13, .weighted 14, .weighted 15, .weighted 16, .weighted 17,
   .weighted 18, .weighted 19, .weighted 20, .weighted 21, .weighted 22,
   .weighted 23, .weighted 24, .weighted 25, .weighted 26, .weighted 27,
   .scaleBounded 5, .weighted 28, .scaleBounded 6, .weighted 29, .weighted 30,
   .scaleBounded 7, .weighted 31, .weighted 32, .weighted 33, .weighted 34,
   .scaleBounded 8, .scaleBounded 9, .weighted 35, .weighted 36, .weighted 37,
   .weighted 38, .weighted 39, .scaleBounded 10, .weighted 40, .repeated 2,
   .scaleBounded 11, .repeated 3]

private def candidateAt : CandidateIndex → Option (List Nat)
  | .weighted i => weightedCandidates[i]?
  | .repeated i => repeatedCandidates[i]?
  | .scaleBounded i => scaleBoundedCandidates[i]?

private theorem candidate_groups_checked :
    candidatePositions.filterMap candidateAt = sixPointTiePatterns := by
  decide +kernel

private theorem candidate_group {p : List Nat} (hp : p ∈ sixPointTiePatterns) :
    p ∈ weightedCandidates ∨ p ∈ repeatedCandidates ∨ p ∈ scaleBoundedCandidates := by
  rw [← candidate_groups_checked] at hp
  obtain ⟨entry, _, selected⟩ := List.mem_filterMap.mp hp
  cases entry with
  | weighted i => exact Or.inl (List.mem_of_getElem? selected)
  | repeated i => exact Or.inr (Or.inl (List.mem_of_getElem? selected))
  | scaleBounded i => exact Or.inr (Or.inr (List.mem_of_getElem? selected))

private theorem rejects_six_point_patterns : RejectsSixPointPatterns := by
  intro _ increasing hone p hp facts
  rcases candidate_group hp with h | h | h
  · exact weight_patterns_exhausted increasing hone facts h
  · exact radiusScores_reject_apex_patterns increasing hone facts (by
      simpa [repeatedCandidates, RepeatedIndexCandidate] using h)
  · exact residual_polynomial_cases_impossible increasing hone facts h

theorem six_normalized_scores_rainbow {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i) :
    ∃ s ∈ sixFives, Rainbow (codedScore x) s :=
  six_normalized_scores_rainbow_of_exclusions rejects_six_point_patterns increasing hone

theorem six_score_selector : NormalizedScoreSelector 6 :=
  six_score_selector_of_exclusions rejects_six_point_patterns

#print axioms six_normalized_scores_rainbow

end RichHyperbola
