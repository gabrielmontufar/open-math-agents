import Mathlib

/-! Segment summaries and their quadratic reuse in a maximum-weight rectangle search. -/

open Finset
open scoped BigOperators

namespace MO136421.Bands

def score (f : ℕ → ℝ) (l u : ℕ) : ℝ :=
  ∑ c ∈ Ico l u, f c

private theorem score_split (f : ℕ → ℝ) {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) :
    score f l m + score f m u = score f l u :=
  sum_Ico_consecutive f hl hu

@[simp] theorem score_empty (f : ℕ → ℝ) (l : ℕ) : score f l l = 0 := by
  simp [score]

@[simp] private theorem score_one (f : ℕ → ℝ) (l : ℕ) : score f l (l + 1) = f l := by
  have singleton : Ico l (l + 1) = {l} := by
    ext x
    simp only [mem_Ico, mem_singleton]
    omega
  simp [score, singleton]

structure Summary where
  total : ℝ
  bestPrefix : ℝ
  bestSuffix : ℝ
  best : ℝ

noncomputable def Summary.one (w : ℝ) : Summary := ⟨w, max 0 w, max 0 w, max 0 w⟩

noncomputable def Summary.merge (left right : Summary) : Summary where
  total := left.total + right.total
  bestPrefix := max left.bestPrefix (left.total + right.bestPrefix)
  bestSuffix := max right.bestSuffix (left.bestSuffix + right.total)
  best := max (max left.best right.best) (left.bestSuffix + right.bestPrefix)

structure Correct (f : ℕ → ℝ) (l u : ℕ) (s : Summary) : Prop where
  total : s.total = score f l u
  prefix_bound : ∀ x, l ≤ x → x ≤ u → score f l x ≤ s.bestPrefix
  prefix_witness : ∃ x, l ≤ x ∧ x ≤ u ∧ score f l x = s.bestPrefix
  suffix_bound : ∀ x, l ≤ x → x ≤ u → score f x u ≤ s.bestSuffix
  suffix_witness : ∃ x, l ≤ x ∧ x ≤ u ∧ score f x u = s.bestSuffix
  best_bound : ∀ x y, l ≤ x → x ≤ y → y ≤ u → score f x y ≤ s.best
  best_witness : ∃ x y, l ≤ x ∧ x ≤ y ∧ y ≤ u ∧ score f x y = s.best

private theorem one_correct (f : ℕ → ℝ) (l : ℕ) :
    Correct f l (l + 1) (Summary.one (f l)) := by
  have bound (x y : ℕ) (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ l + 1) :
      score f x y ≤ max 0 (f l) := by
    by_cases equal : x = y
    · subst y
      rw [score_empty]
      exact le_max_left _ _
    · have same_x : x = l := by omega
      have same_y : y = l + 1 := by omega
      rw [same_x, same_y, score_one]
      exact le_max_right _ _
  refine ⟨(score_one f l).symm, fun x h1 h2 => bound l x le_rfl h1 h2, ?_,
    fun x h1 h2 => bound x (l + 1) h1 h2 le_rfl, ?_, bound, ?_⟩
  · by_cases positive : 0 ≤ f l
    · exact ⟨l + 1, by omega, le_rfl, by simp [Summary.one, max_eq_right positive]⟩
    · exact ⟨l, le_rfl, by omega, by simp [Summary.one, max_eq_left (le_of_not_ge positive)]⟩
  · by_cases positive : 0 ≤ f l
    · exact ⟨l, le_rfl, by omega, by simp [Summary.one, max_eq_right positive]⟩
    · exact ⟨l + 1, by omega, le_rfl, by simp [Summary.one, max_eq_left (le_of_not_ge positive)]⟩
  · by_cases positive : 0 ≤ f l
    · exact ⟨l, l + 1, le_rfl, by omega, le_rfl, by simp [Summary.one, max_eq_right positive]⟩
    · exact ⟨l, l, le_rfl, le_rfl, by omega,
        by simp [Summary.one, max_eq_left (le_of_not_ge positive)]⟩

/-- A split summary carries both upper bounds and witnesses for its three extrema. -/
theorem merge_correct {f : ℕ → ℝ} {l m u : ℕ} {a b : Summary} (hl : l ≤ m) (hu : m ≤ u)
    (left : Correct f l m a) (right : Correct f m u b) : Correct f l u (a.merge b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a.total + b.total = score f l u
    rw [left.total, right.total, score_split f hl hu]
  · intro x hx hxu
    change score f l x ≤ max a.bestPrefix (a.total + b.bestPrefix)
    by_cases inside : x ≤ m
    · exact (left.prefix_bound x hx inside).trans (le_max_left _ _)
    · have across : m ≤ x := by omega
      rw [← score_split f hl across, ← left.total]
      exact (add_le_add_left (right.prefix_bound x across hxu) _).trans (le_max_right _ _)
  · change ∃ x, l ≤ x ∧ x ≤ u ∧ score f l x = max a.bestPrefix (a.total + b.bestPrefix)
    by_cases use_left : a.total + b.bestPrefix ≤ a.bestPrefix
    · obtain ⟨x, hx, hxm, attained⟩ := left.prefix_witness
      exact ⟨x, hx, hxm.trans hu, by rwa [max_eq_left use_left]⟩
    · obtain ⟨x, hmx, hxu, attained⟩ := right.prefix_witness
      refine ⟨x, hl.trans hmx, hxu, ?_⟩
      rw [max_eq_right (le_of_not_ge use_left), ← score_split f hl hmx, left.total, attained]
  · intro x hx hxu
    change score f x u ≤ max b.bestSuffix (a.bestSuffix + b.total)
    by_cases inside : m ≤ x
    · exact (right.suffix_bound x inside hxu).trans (le_max_left _ _)
    · have across : x ≤ m := by omega
      rw [← score_split f across hu, ← right.total]
      exact (add_le_add_right (left.suffix_bound x hx across) _).trans (le_max_right _ _)
  · change ∃ x, l ≤ x ∧ x ≤ u ∧ score f x u = max b.bestSuffix (a.bestSuffix + b.total)
    by_cases use_right : a.bestSuffix + b.total ≤ b.bestSuffix
    · obtain ⟨x, hmx, hxu, attained⟩ := right.suffix_witness
      exact ⟨x, hl.trans hmx, hxu, by rwa [max_eq_left use_right]⟩
    · obtain ⟨x, hx, hxm, attained⟩ := left.suffix_witness
      refine ⟨x, hx, hxm.trans hu, ?_⟩
      rw [max_eq_right (le_of_not_ge use_right), ← score_split f hxm hu, right.total, attained]
  · intro x y hx hxy hy
    change score f x y ≤ max (max a.best b.best) (a.bestSuffix + b.bestPrefix)
    by_cases in_left : y ≤ m
    · exact (left.best_bound x y hx hxy in_left).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · by_cases in_right : m ≤ x
      · exact (right.best_bound x y in_right hxy hy).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · have hxm : x ≤ m := by omega
        have hmy : m ≤ y := by omega
        rw [← score_split f hxm hmy]
        exact (add_le_add (left.suffix_bound x hx hxm) (right.prefix_bound y hmy hy)).trans
          (le_max_right _ _)
  · change ∃ x y, l ≤ x ∧ x ≤ y ∧ y ≤ u ∧
      score f x y = max (max a.best b.best) (a.bestSuffix + b.bestPrefix)
    by_cases use_cross : max a.best b.best ≤ a.bestSuffix + b.bestPrefix
    · obtain ⟨x, hx, hxm, suffix⟩ := left.suffix_witness
      obtain ⟨y, hmy, hy, pref⟩ := right.prefix_witness
      refine ⟨x, y, hx, hxm.trans hmy, hy, ?_⟩
      rw [max_eq_right use_cross, ← score_split f hxm hmy, suffix, pref]
    · have internal := le_of_not_ge use_cross
      rw [max_eq_left internal]
      by_cases use_left : b.best ≤ a.best
      · obtain ⟨x, y, hx, hxy, hy, attained⟩ := left.best_witness
        exact ⟨x, y, hx, hxy, hy.trans hu, by rwa [max_eq_left use_left]⟩
      · obtain ⟨x, y, hx, hxy, hy, attained⟩ := right.best_witness
        exact ⟨x, y, hl.trans hx, hxy, hy, by rwa [max_eq_right (le_of_not_ge use_left)]⟩

inductive Band : ℕ → ℕ → Type
  | leaf (l : ℕ) : Band l (l + 1)
  | join {l m u : ℕ} : Band l m → Band m u → Band l u

theorem Band.nonempty {l u : ℕ} (tree : Band l u) : l < u := by
  induction tree with
  | leaf k => omega
  | join _ _ left right => exact left.trans right

noncomputable def Band.evaluate (f : ℕ → ℝ) : {l u : ℕ} → Band l u → Summary
  | _, _, .leaf l => Summary.one (f l)
  | _, _, .join left right => (left.evaluate f).merge (right.evaluate f)

theorem Band.correct (f : ℕ → ℝ) {l u : ℕ} (tree : Band l u) :
    Correct f l u (tree.evaluate f) := by
  induction tree with
  | leaf k => exact one_correct f k
  | join left right lSpec rSpec => exact merge_correct left.nonempty.le right.nonempty.le lSpec rSpec

end MO136421.Bands

#print axioms MO136421.Bands.merge_correct
#print axioms MO136421.Bands.Band.correct
