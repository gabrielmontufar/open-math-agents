import RectangularConicUnrestricted
import SixPointNormalizedRainbow

namespace RichHyperbola

/-- Eleven points on the conic without opposite pairs contain five with ten
distinct circumradii, provided each line contains at most two points. -/
theorem eleven_on_rectangular_conic {Z : Finset Plane}
    (hsize : 11 ≤ Z.card)
    (hline : ∀ c v : Plane, ∀ S ⊆ Z,
      (∀ p ∈ S, ∃ t : ℝ, p = c + t • v) → S.card ≤ 2)
    {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0)
    (hcenter : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A^2+B^2)*(p 0+q 0)+(A*D+B*E) ≠ 0 ∨
      (A^2+B^2)*(p 1+q 1)-(A*E-B*D) ≠ 0) :
    ∃ Y ⊆ Z, Y.card = 5 ∧ hasDistinctCircumradii Y :=
  on_rectangular_conic_with_selector (by decide : 3 ≤ 6) six_score_selector hsize hline hAB hcurve hcenter

theorem rich_rectangular_conic_case_of_eleven {X Z : Finset Plane} (hZX : Z ⊆ X)
    (hnocol : ∀ ⦃p q r : Plane⦄, p ∈ X → q ∈ X → r ∈ X →
      p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p,q,r} : Set Plane))
    (hsize : 11 ≤ Z.card) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0)
    (hcenter : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A^2+B^2)*(p 0+q 0)+(A*D+B*E) ≠ 0 ∨
      (A^2+B^2)*(p 1+q 1)-(A*E-B*D) ≠ 0) :
    ∃ Y ⊆ X, Y.card = 5 ∧ hasDistinctCircumradii Y :=
  rich_rectangular_conic_case_with_selector (by decide : 3 ≤ 6) six_score_selector hZX hnocol
    hsize hAB hcurve hcenter

/-- Twenty-one points on the conic suffice, including reflected pairs. -/
theorem rectangular_conic_case_of_twenty_one {X Z : Finset Plane} (hZX : Z ⊆ X)
    (hnocol : ∀ ⦃p q r : Plane⦄, p ∈ X → q ∈ X → r ∈ X →
      p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p,q,r} : Set Plane))
    (hsize : 21 ≤ Z.card) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0) :
    ∃ Y ⊆ X, Y.card = 5 ∧ hasDistinctCircumradii Y :=
  unrestricted_rectangular_conic_with_selector (by decide : 3 ≤ 6) six_score_selector
    hZX hnocol hsize hAB hcurve

#print axioms rich_rectangular_conic_case_of_eleven
#print axioms rectangular_conic_case_of_twenty_one

end RichHyperbola
