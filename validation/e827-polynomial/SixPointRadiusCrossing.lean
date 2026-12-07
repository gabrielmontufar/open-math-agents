import RectangularHyperbolaCertificateBridge
import SixPointCandidateExclusions

namespace RichHyperbola

/-- The algebraic radius-score formula has the required crossing property at
all six apex indices, including those repeated in a coded triple. -/
theorem codedScore_crossing_at_six {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i) :
    CrossingAtAllApexes (· < ·) (codedScore x) := by
  intro a b c d apex hab hbc hcd hd hp tie i hi
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have below_seven {j : ℕ} (h : j < 6) : j < 7 := h.trans (by decide)
  have tie' : radiusScore (x a) (x d) (x apex) = radiusScore (x b) (x c) (x apex) := by
    simpa only [EqualAt, codedScore_at_apex x (below_seven ha) (below_seven hd) (below_seven hp),
      codedScore_at_apex x (below_seven hb) (below_seven hc) (below_seven hp)] using tie
  have signs := shared_vertex_crossing (hone a ha) (increasing hab hb) (increasing hbc hc)
    (increasing hcd hd) (hone apex hp) (hone i hi) tie'
  constructor
  · intro h
    simpa only [codedScore_at_apex x (below_seven hb) (below_seven hc) (below_seven hi),
      codedScore_at_apex x (below_seven ha) (below_seven hd) (below_seven hi)] using
      signs.1 (increasing h hp)
  · intro h
    simpa only [codedScore_at_apex x (below_seven ha) (below_seven hd) (below_seven hi),
      codedScore_at_apex x (below_seven hb) (below_seven hc) (below_seven hi)] using
      signs.2 (increasing h hi)

theorem radiusScores_reject_apex_patterns {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {apices : List Nat} (facts : follows (· < ·) (codedScore x) (candidateEdges apices))
    (h : RepeatedIndexCandidate apices) : False :=
  crossing_rejects_apex_patterns (lt := (· < ·)) (v := codedScore x)
    (fun h₁ h₂ => h₁.trans h₂) lt_irrefl (codedScore_crossing_at_six increasing hone) facts h

end RichHyperbola
