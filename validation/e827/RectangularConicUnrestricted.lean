import RectangularConicRichCase
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RichHyperbola

private def positiveSide (cx cy : ℝ) (p : Plane) : Prop :=
  cx < p 0 ∨ (p 0 = cx ∧ cy ≤ p 1)

private theorem no_opposite_on_same_side {cx cy : ℝ} {p q : Plane}
    (same : positiveSide cx cy p ↔ positiveSide cx cy q)
    (distinct : p ≠ q) (hx : p 0 + q 0 = 2*cx) (hy : p 1 + q 1 = 2*cy) : False := by
  by_cases hp : positiveSide cx cy p
  · have hq := same.mp hp
    have first_le {r : Plane} (hr : positiveSide cx cy r) : cx ≤ r 0 :=
      hr.elim le_of_lt (fun h => h.1.ge)
    have hp0 : p 0 = cx := by linarith only [hx, first_le hp, first_le hq]
    have hq0 : q 0 = cx := by linarith only [hx, hp0]
    rw [positiveSide, hp0] at hp
    rw [positiveSide, hq0] at hq
    have hp1 : cy ≤ p 1 := by simpa using hp
    have hq1 : cy ≤ q 1 := by simpa using hq
    have h0 : p 0 = q 0 := hp0.trans hq0.symm
    have h1 : p 1 = q 1 := by linarith only [hy, hp1, hq1]
    apply distinct
    apply WithLp.ofLp_injective _
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · have hq := mt same.mpr hp
    have first_le {r : Plane} (hr : ¬ positiveSide cx cy r) : r 0 ≤ cx :=
      le_of_not_gt (fun h => hr (Or.inl h))
    have hp0 : p 0 = cx := by linarith only [hx, first_le hp, first_le hq]
    have hq0 : q 0 = cx := by linarith only [hx, hp0]
    have hp1 : p 1 < cy := lt_of_not_ge (fun h => hp (Or.inr ⟨hp0, h⟩))
    have hq1 : q 1 < cy := lt_of_not_ge (fun h => hq (Or.inr ⟨hq0, h⟩))
    linarith only [hy, hp1, hq1]

/-- A large rectangular-conic intersection gives a five-point witness without
an assumption about pairs reflected through the center. -/
theorem unrestricted_rectangular_conic_with_selector {X Z : Finset Plane} {n : ℕ}
    (hn : 3 ≤ n) (solve : NormalizedScoreSelector n) (hZX : Z ⊆ X)
    (hnocol : ∀ ⦃p q r : Plane⦄, p ∈ X → q ∈ X → r ∈ X →
      p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p,q,r} : Set Plane))
    (hsize : 4*n-3 ≤ Z.card) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0) :
    ∃ Y ⊆ X, Y.card = 5 ∧ hasDistinctCircumradii Y := by
  classical
  let cx := conicCenterX A B D E
  let cy := conicCenterY A B D E
  let side := positiveSide cx cy
  let R := Z.filter side
  let L := Z.filter (fun p => ¬ side p)
  have split : R.card + L.card = Z.card := Finset.card_filter_add_card_filter_not side
  have large : 2*n-1 ≤ R.card ∨ 2*n-1 ≤ L.card := by omega
  obtain ⟨S, hSZ, hS, same⟩ : ∃ S ⊆ Z, 2*n-1 ≤ S.card ∧
      ∀ p ∈ S, ∀ q ∈ S, (side p ↔ side q) := by
    rcases large with h | h
    · refine ⟨R, Finset.filter_subset _ _, h, fun p hp q hq => ?_⟩
      exact iff_of_true (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    · refine ⟨L, Finset.filter_subset _ _, h, fun p hp q hq => ?_⟩
      exact iff_of_false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  refine rich_rectangular_conic_case_with_selector hn solve (hSZ.trans hZX) hnocol hS hAB
    (fun p hp => hcurve p (hSZ hp)) ?_
  intro p hp q hq distinct
  by_contra! opposite
  have hAB2 := (conic_discriminant_pos hAB).ne'
  have centerX : (A^2+B^2)*(2*cx) = -(A*D+B*E) := by
    dsimp only [cx, conicCenterX]
    field_simp [hAB2] <;> ring
  have centerY : (A^2+B^2)*(2*cy) = A*E-B*D := by
    dsimp only [cy, conicCenterY]
    field_simp [hAB2] <;> ring
  have hx := (mul_right_inj' hAB2).mp
    (show (A^2+B^2)*(p 0+q 0) = (A^2+B^2)*(2*cx) by linarith only [opposite.1, centerX])
  have hy := (mul_right_inj' hAB2).mp
    (show (A^2+B^2)*(p 1+q 1) = (A^2+B^2)*(2*cy) by linarith only [opposite.2, centerY])
  exact no_opposite_on_same_side (same p hp q hq) distinct hx hy

end RichHyperbola
