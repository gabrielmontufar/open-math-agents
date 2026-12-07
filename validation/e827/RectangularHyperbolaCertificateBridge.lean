module

public import HyperbolaCertificateData
public import RectangularHyperbolaOrdering
import Mathlib.Tactic.Ring

@[expose] public section

namespace RichHyperbola

noncomputable def codedScore (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  radiusScore (x (n/49)) (x (n/7%7)) (x (n%7))

private theorem codedScore_of_code (x : ℕ → ℝ) {a b c : ℕ} (hb : b < 7) (hc : c < 7) :
    codedScore x (code a b c) = radiusScore (x a) (x b) (x c) := by
  have ha' : code a b c / 49 = a := by unfold code; omega
  have hb' : code a b c / 7 % 7 = b := by unfold code; omega
  have hc' : code a b c % 7 = c := by unfold code; omega
  simp only [codedScore, ha', hb', hc']

private theorem sortCode_of_ordered {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sortCode a b c = code a b c := by
  simp only [sortCode, min_eq_left hbc, min_eq_left hab, max_eq_right hbc,
    max_eq_right (hab.trans hbc)]
  have hm : a+b+c-a-c = b := by omega
  rw [hm]

private theorem sortCode_swap_left (a b c : ℕ) : sortCode a b c = sortCode b a c := by
  simp only [sortCode, min_left_comm a b c, max_left_comm a b c, Nat.add_comm a b]

private theorem sortCode_swap_right (a b c : ℕ) : sortCode a b c = sortCode a c b := by
  simp only [sortCode, min_comm b c, max_comm b c, Nat.add_right_comm a b c]

private theorem radiusScore_swap_left (a b c : ℝ) : radiusScore a b c = radiusScore b a c := by
  unfold radiusScore
  congr 1 <;> ring

private theorem radiusScore_swap_right (a b c : ℝ) : radiusScore a b c = radiusScore a c b := by
  unfold radiusScore
  congr 1 <;> ring

private theorem radiusScore_cycle (a b c : ℝ) : radiusScore a b c = radiusScore b c a :=
  (radiusScore_swap_left a b c).trans (radiusScore_swap_right b a c)

private theorem codedScore_of_sortCode (x : ℕ → ℝ) {a b c : ℕ}
    (ha : a < 7) (hb : b < 7) (hc : c < 7) :
    codedScore x (sortCode a b c) = radiusScore (x a) (x b) (x c) := by
  let Q := fun i j k => codedScore x (sortCode i j k) = radiusScore (x i) (x j) (x k)
  have hlo {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hj : j < 7) (hk : k < 7) : Q i j k := by
    dsimp only [Q]
    rw [sortCode_of_ordered hij hjk]
    exact codedScore_of_code x hj hk
  have h12 (i j k : ℕ) : Q i j k ↔ Q j i k := by
    simp only [Q, sortCode_swap_left i j k, radiusScore_swap_left (x i) (x j) (x k)]
  have h23 (i j k : ℕ) : Q i j k ↔ Q i k j := by
    simp only [Q, sortCode_swap_right i j k, radiusScore_swap_right (x i) (x j) (x k)]
  show Q a b c
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hlo hab hbc hb hc
    · rcases le_total a c with hac | hca
      · exact (h23 a b c).2 (hlo hac hcb hc hb)
      · exact (h23 a b c).2 ((h12 a c b).2 (hlo hca hab ha hb))
  · rcases le_total a c with hac | hca
    · exact (h12 a b c).2 (hlo hba hac ha hc)
    · rcases le_total b c with hbc | hcb
      · exact (h12 a b c).2 ((h23 b a c).2 (hlo hbc hca hc ha))
      · exact (h12 a b c).2 ((h23 b a c).2 ((h12 b c a).2 (hlo hcb hba hb ha)))

private theorem decoded_code (n : ℕ) : code (n/49) (n/7%7) (n%7) = n := by
  unfold code
  omega

/-- Decode the algebraic radius score with the chosen apex as its third argument. -/
theorem codedScore_at_apex (x : ℕ → ℝ) {a b p : ℕ} (ha : a < 7) (hb : b < 7) (hp : p < 7) :
    codedScore x (sortCode p a b) = radiusScore (x a) (x b) (x p) :=
  (codedScore_of_sortCode x hp ha hb).trans (radiusScore_cycle (x p) (x a) (x b))

theorem codedScore_obeys {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i) :
    obeys (· < ·) (codedScore x) dominates := by
  intro u w hw
  simp only [dominates, decide_eq_true_eq] at hw
  obtain ⟨hu₁, hu₂, hw₁, hw₂, h₁, h₂, h₃, hne⟩ := hw
  have hu₃ : u%7 < 7 := Nat.mod_lt _ (by decide)
  have hw₃ : w%7 < 7 := Nat.mod_lt _ (by decide)
  have hmono {i j} (h : i ≤ j) (hj : j < 7) : x i ≤ x j := by
    rcases lt_or_eq_of_le h with h' | rfl
    · exact (hincreases h' hj).le
    · exact le_rfl
  have hstrict : x (u/49) < x (w/49) ∨ x (u/7%7) < x (w/7%7) ∨ x (u%7) < x (w%7) := by
    rcases lt_or_eq_of_le h₁ with h | eq₁
    · exact Or.inl (hincreases h (hw₁.trans (hw₂.trans hw₃)))
    rcases lt_or_eq_of_le h₂ with h | eq₂
    · exact Or.inr (Or.inl (hincreases h (hw₂.trans hw₃)))
    rcases lt_or_eq_of_le h₃ with h | eq₃
    · exact Or.inr (Or.inr (hincreases h hw₃))
    exfalso
    apply hne
    rw [← decoded_code u, ← decoded_code w, eq₁, eq₂, eq₃]
  exact radiusScore_lt_of_domination
    (hone _ (hu₁.trans (hu₂.trans hu₃))) (hone _ (hu₂.trans hu₃)) (hone _ hu₃)
    (hmono h₁ (hw₁.trans (hw₂.trans hw₃))) (hmono h₂ (hw₂.trans hw₃))
    (hmono h₃ hw₃) hstrict

private theorem codedScore_follows_tie {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i)
    {p a b c d : ℕ} (hp : p < 7)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 7)
    (htie : codedScore x (sortCode p a d) = codedScore x (sortCode p b c)) :
    follows (· < ·) (codedScore x) (tie p a b c d) := by
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have valueOuter (i : ℕ) (hi : i < 7) :
      codedScore x (sortCode i a d) = radiusScore (x a) (x d) (x i) :=
    (codedScore_of_sortCode x hi ha hd).trans (radiusScore_cycle _ _ _)
  have valueInner (i : ℕ) (hi : i < 7) :
      codedScore x (sortCode i b c) = radiusScore (x b) (x c) (x i) :=
    (codedScore_of_sortCode x hi hb hc).trans (radiusScore_cycle _ _ _)
  have hv := htie
  rw [valueOuter p hp, valueInner p hp] at hv
  intro edge he
  unfold tie at he
  rcases List.mem_append.mp he with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact htie
    · exact htie.symm
  · obtain ⟨i, hi, hi_edge⟩ := List.mem_filterMap.mp h
    have hi' := List.mem_range.mp hi
    have hr := shared_vertex_crossing (hone a ha) (hincreases hab hb) (hincreases hbc hc)
      (hincreases hcd hd) (hone p hp) (hone i hi') hv
    by_cases heq : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = p
    · simp [heq] at hi_edge
    · by_cases hlt : i < p
      · have hh : ({src := sortCode i b c, dst := sortCode i a d, strict := true} : Edge) = edge := by
          simpa [heq, hlt] using hi_edge
        subst edge
        change codedScore x (sortCode i b c) < codedScore x (sortCode i a d)
        rw [valueOuter i hi', valueInner i hi']
        exact hr.1 (hincreases hlt hp)
      · have hh : ({src := sortCode i a d, dst := sortCode i b c, strict := true} : Edge) = edge := by
          simpa [heq, hlt] using hi_edge
        subst edge
        change codedScore x (sortCode i a d) < codedScore x (sortCode i b c)
        have hpi : p < i := by omega
        rw [valueOuter i hi', valueInner i hi']
        exact hr.2 (hincreases hpi hi')

private theorem fiveSets_increasing {s : Five} (hs : s ∈ fiveSets) :
    s.a < s.b ∧ s.b < s.c ∧ s.c < s.d ∧ s.d < s.e ∧ s.e < 7 := by
  have h : (fiveSets.all fun t =>
      decide (t.a < t.b ∧ t.b < t.c ∧ t.c < t.d ∧ t.d < t.e ∧ t.e < 7)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

theorem codedScore_crossing {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i) :
    crossing (· < ·) (codedScore x) := by
  intro s hs
  obtain ⟨hab, hbc, hcd, hde, he⟩ := fiveSets_increasing hs
  have hd := hde.trans he
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  exact ⟨codedScore_follows_tie hincreases hone ha hbc hcd hde he,
    codedScore_follows_tie hincreases hone hb (hab.trans hbc) hcd hde he,
    codedScore_follows_tie hincreases hone hc hab (hbc.trans hcd) hde he,
    codedScore_follows_tie hincreases hone hd hab hbc (hcd.trans hde) he,
    codedScore_follows_tie hincreases hone he hab hbc hcd hd⟩

/-- Among seven strictly increasing squared parameters at least one, five have ten distinct scores. -/
theorem seven_normalized_scores_rainbow {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i) :
    ∃ s ∈ fiveSets, Rainbow (codedScore x) s :=
  seven_points_rainbow (lt := fun a b : ℝ => a < b) (v := codedScore x)
    (fun {a b c} (hab : a < b) (hbc : b < c) => hab.trans hbc) (fun z => lt_irrefl z)
    (codedScore_obeys hincreases hone) (codedScore_crossing hincreases hone)

/-- A circle of radius `r` through the three normalized points encoded by `n`. -/
def codedCircle (t : ℕ → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∃ c : Plane, dist (normalizedPoint (t (n/49))) c = r ∧
    dist (normalizedPoint (t (n/7%7))) c = r ∧
    dist (normalizedPoint (t (n%7))) c = r

private theorem triples_increasing {s : Five} {n : ℕ}
    (hs : s ∈ fiveSets) (hn : n ∈ triplesOf s) :
    n/49 < n/7%7 ∧ n/7%7 < n%7 := by
  have h : (fiveSets.all fun z => (triplesOf z).all fun m =>
      decide (m/49 < m/7%7 ∧ m/7%7 < m%7)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s hs) n hn)

private theorem score_of_codedCircle {t : ℕ → ℝ} {k n : ℕ} {r : ℝ}
    (hincreases : ∀ {i j}, i < j → j < k → (t i)^2 < (t j)^2)
    (hone : ∀ i < k, 1 ≤ (t i)^2)
    (hij : n/49 < n/7%7) (hjk : n/7%7 < n%7) (hk : n%7 < k) (hc : codedCircle t n r) :
    4*r^2 = codedScore (fun i => (t i)^2) n := by
  have hj := hjk.trans hk
  have hi := hij.trans hj
  have nz {i : ℕ} (h : i < k) : t i ≠ 0 := by
    intro hz
    have himpossible : (1 : ℝ) ≤ 0 := by simpa [hz] using hone i h
    exact (not_le_of_gt zero_lt_one) himpossible
  have different {i j : ℕ} (hij' : i < j) (hj' : j < k) : t i ≠ t j := by
    intro hsame
    exact (ne_of_lt (hincreases hij' hj')) (congrArg (fun u : ℝ => u^2) hsame)
  obtain ⟨c, hI, hJ, hK⟩ := hc
  exact radiusScore_of_plane_circle (nz hi) (nz hj) (nz hk)
    (different hij hj) (different (hij.trans hjk) hk) (different hjk hk) hI hJ hK

/-- For sorted squared coordinates, pairwise distinct scores give pairwise
distinct circle radii through the encoded triples. -/
theorem normalized_radii_of_scores {t : ℕ → ℝ} {k : ℕ} {s : Five}
    (hincreases : ∀ {i j}, i < j → j < k → (t i)^2 < (t j)^2)
    (hone : ∀ i < k, 1 ≤ (t i)^2) (hs : s ∈ fiveSets)
    (bounded : ∀ n ∈ triplesOf s, n%7 < k)
    (rainbow : Rainbow (codedScore (fun i => (t i)^2)) s) :
    ∀ u ∈ triplesOf s, ∀ w ∈ triplesOf s, ∀ r : ℝ,
      codedCircle t u r → codedCircle t w r → u = w := by
  intro u hu w hw r hU hW
  obtain ⟨hu₁, hu₂⟩ := triples_increasing hs hu
  obtain ⟨hw₁, hw₂⟩ := triples_increasing hs hw
  have hsu := score_of_codedCircle hincreases hone hu₁ hu₂ (bounded u hu) hU
  have hsw := score_of_codedCircle hincreases hone hw₁ hw₂ (bounded w hw) hW
  exact rainbow u hu w hw (hsu.symm.trans hsw)

/-- Five of the seven normalized points have pairwise distinct triangle circumradii. -/
theorem seven_normalized_radii_rainbow {t : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → (t i)^2 < (t j)^2)
    (hone : ∀ i < 7, 1 ≤ (t i)^2) :
    ∃ s ∈ fiveSets, ∀ u ∈ triplesOf s, ∀ w ∈ triplesOf s, ∀ r : ℝ,
      codedCircle t u r → codedCircle t w r → u = w := by
  obtain ⟨s, hs, hRainbow⟩ := seven_normalized_scores_rainbow hincreases hone
  exact ⟨s, hs, normalized_radii_of_scores hincreases hone hs (fun n _ => Nat.mod_lt n (by decide)) hRainbow⟩


end RichHyperbola

#print axioms RichHyperbola.seven_normalized_scores_rainbow

#print axioms RichHyperbola.seven_normalized_radii_rainbow
