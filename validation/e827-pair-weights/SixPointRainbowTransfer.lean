import RectangularConicSelection
import SixPointCandidateData
import Mathlib.Tactic.ByContra

namespace RichHyperbola

def RejectsSixPointPatterns : Prop :=
  ∀ x : ℕ → ℝ, (∀ {i j}, i < j → j < 6 → x i < x j) → (∀ i < 6, 1 ≤ x i) →
    ∀ p ∈ sixPointTiePatterns, ¬ follows (· < ·) (codedScore x) (candidateEdges p)

private noncomputable def extendSix (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < 6 then x i else x 5 + 1

private theorem extendSix_one_le {x : ℕ → ℝ} (hone : ∀ i < 6, 1 ≤ x i) (i : ℕ) :
    1 ≤ extendSix x i := by
  by_cases hi : i < 6
  · simpa only [extendSix, if_pos hi] using hone i hi
  · rw [extendSix, if_neg hi]
    exact (hone 5 (by decide)).trans (le_add_of_nonneg_right zero_le_one)

private theorem extendSix_increasing {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j)
    {i j : ℕ} (hij : i < j) (hj : j < 7) : extendSix x i < extendSix x j := by
  by_cases hj6 : j < 6
  · simpa only [extendSix, if_pos hj6, if_pos (hij.trans hj6)] using increasing hij hj6
  · have hi6 : i < 6 := by omega
    have hi5 : x i ≤ x 5 := by
      rcases lt_or_eq_of_le (show i ≤ 5 by omega) with hi | rfl
      · exact (increasing hi (by decide)).le
      · exact le_rfl
    simpa only [extendSix, if_pos hi6, if_neg hj6] using
      hi5.trans_lt (lt_add_of_pos_right (x 5) zero_lt_one)

private theorem triple_indices_below_six {s : Five} {n : ℕ} (hs : s ∈ sixFives) (hn : n ∈ triplesOf s) :
    n/49 < 6 ∧ n/7%7 < 6 ∧ n%7 < 6 := by
  have checked : (sixFives.all fun s => (triplesOf s).all fun n =>
      decide (n/49 < 6 ∧ n/7%7 < 6 ∧ n%7 < 6)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked s hs) n hn)

/-- Six ordered squared coordinates at least one contain five whose ten
triangle scores are pairwise distinct. -/
theorem six_normalized_scores_rainbow_of_exclusions (exclude : RejectsSixPointPatterns) {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i) :
    ∃ s ∈ sixFives, Rainbow (codedScore x) s := by
  let extended := extendSix x
  have ext_inc : ∀ {i j}, i < j → j < 7 → extended i < extended j :=
    fun h h₇ => extendSix_increasing increasing h h₇
  have ext_one : ∀ i < 7, 1 ≤ extended i := fun i _ => extendSix_one_le hone i
  have six_inc : ∀ {i j}, i < j → j < 6 → extended i < extended j :=
    fun h h₆ => ext_inc h (h₆.trans (by decide))
  have six_one : ∀ i < 6, 1 ≤ extended i := fun i _ => extendSix_one_le hone i
  have exists_rainbow : ∃ s ∈ sixFives, Rainbow (codedScore extended) s := by
    classical
    by_contra bad
    have no_rainbow : ∀ s ∈ sixFives, ¬ Rainbow (codedScore extended) s :=
      fun s hs h => bad ⟨s, hs, h⟩
    obtain ⟨p, hp, facts⟩ := sixPointTiePatterns_exhaustive (lt := (· < ·)) (v := codedScore extended)
      (fun h₁ h₂ => h₁.trans h₂) lt_irrefl (codedScore_obeys ext_inc ext_one)
      (codedScore_crossing ext_inc ext_one) no_rainbow
    exact exclude extended six_inc six_one p hp facts
  obtain ⟨s, hs, rainbow⟩ := exists_rainbow
  refine ⟨s, hs, ?_⟩
  have same_score (n : ℕ) (hn : n ∈ triplesOf s) : codedScore extended n = codedScore x n := by
    obtain ⟨ha, hb, hc⟩ := triple_indices_below_six hs hn
    simp only [codedScore, extended, extendSix, if_pos ha, if_pos hb, if_pos hc]
  intro u hu w hw tie
  apply rainbow u hu w hw
  rwa [same_score u hu, same_score w hw]

private theorem six_fives_indices_checked :
    (sixFives.all fun s => decide (s ∈ fiveSets ∧ ∀ i ∈ fiveIndices s, i < 6)) = true := by
  decide +kernel

theorem six_score_selector_of_exclusions (exclude : RejectsSixPointPatterns) : NormalizedScoreSelector 6 := by
  intro x increasing hone
  obtain ⟨s, hs, hRainbow⟩ := six_normalized_scores_rainbow_of_exclusions exclude increasing hone
  obtain ⟨hFive, hIndices⟩ := of_decide_eq_true (List.all_eq_true.mp six_fives_indices_checked s hs)
  exact ⟨s, hFive, hIndices, hRainbow⟩

end RichHyperbola
