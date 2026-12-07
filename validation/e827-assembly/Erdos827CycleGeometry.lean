import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos827Cycles

private theorem middle_center_of_five (point center : Fin 5 → ℝ)
    (midpoint : ∀ i : Fin 5,
      center i + center (i + 1) = point (i + 1) + point (i + 2)) :
    center 0 = point 1 := by
  have h0 := midpoint 0
  have h1 := midpoint 1
  have h2 := midpoint 2
  have h3 := midpoint 3
  have h4 := midpoint 4
  change center 0 + center 1 = point 1 + point 2 at h0
  change center 1 + center 2 = point 2 + point 3 at h1
  change center 2 + center 3 = point 3 + point 4 at h2
  change center 3 + center 4 = point 4 + point 0 at h3
  change center 4 + center 0 = point 0 + point 1 at h4
  linarith only [h0, h1, h2, h3, h4]

/-- Consecutive triples cannot form a positive-radius five-cycle with reflected centers. -/
theorem no_five_cycle (px py cx cy : Fin 5 → ℝ) {radiusSquared : ℝ}
    (hx : ∀ i : Fin 5, cx i + cx (i + 1) = px (i + 1) + px (i + 2))
    (hy : ∀ i : Fin 5, cy i + cy (i + 1) = py (i + 1) + py (i + 2))
    (hpoint : (cx 0 - px 1)^2 + (cy 0 - py 1)^2 = radiusSquared)
    (hpositive : 0 < radiusSquared) : False := by
  rw [middle_center_of_five px cx hx, middle_center_of_five py cy hy] at hpoint
  simp at hpoint
  linarith only [hpoint, hpositive]

/-- Four reflected-center identities around an apex force the opposite vertex sums to agree. -/
theorem four_cycle_parallelogram (point center : Fin 4 → ℝ) (apex : ℝ)
    (midpoint : ∀ i : Fin 4, center i + center (i + 1) = apex + point (i + 1)) :
    point 0 + point 2 = point 1 + point 3 := by
  have h0 := midpoint 0
  have h1 := midpoint 1
  have h2 := midpoint 2
  have h3 := midpoint 3
  change center 0 + center 1 = apex + point 1 at h0
  change center 1 + center 2 = apex + point 2 at h1
  change center 2 + center 3 = apex + point 3 at h2
  change center 3 + center 0 = apex + point 0 at h3
  linarith only [h0, h1, h2, h3]

private theorem determinant_norm (ux uy vx vy mx my : ℝ)
    (orthogonal : ux * mx + uy * my = 0) :
    (ux * vy - uy * vx)^2 * (mx^2 + my^2) =
      (ux^2 + uy^2) * (vx * mx + vy * my)^2 := by
  linear_combination
    ((vx^2 + vy^2) * (ux * mx + uy * my) -
      2 * (ux * vx + uy * vy) * (vx * mx + vy * my)) * orthogonal

/-- The midpoints of opposite center pairs in a four-cycle put its apex on a conic. -/
theorem four_cycle_apex_conic (ux uy vx vy mx my nx ny : ℝ)
    (hmu : ux * mx + uy * my = 0) (hnv : vx * nx + vy * ny = 0)
    (hr : 4 * (mx^2 + my^2) + (ux^2 + uy^2) =
      4 * (nx^2 + ny^2) + (vx^2 + vy^2)) :
    4 * ((ux^2 + uy^2) * (vx * (mx + nx) + vy * (my + ny))^2 -
      (vx^2 + vy^2) * (ux * (mx + nx) + uy * (my + ny))^2) +
      (ux^2 + uy^2 - (vx^2 + vy^2)) * (ux * vy - uy * vx)^2 = 0 := by
  have hm := determinant_norm ux uy vx vy mx my hmu
  have hn := determinant_norm vx vy ux uy nx ny hnv
  rw [show vx * (mx + nx) + vy * (my + ny) = vx * mx + vy * my by
        linear_combination hnv,
      show ux * (mx + nx) + uy * (my + ny) = ux * nx + uy * ny by
        linear_combination hmu, ← hm, ← hn]
  linear_combination (ux * vy - uy * vx)^2 * hr

private def cycleConic (ux uy vx vy x y : ℝ) : ℝ :=
  4 * ((ux^2 + uy^2) * (vx * x + vy * y)^2 -
    (vx^2 + vy^2) * (ux * x + uy * y)^2) +
    (ux^2 + uy^2 - (vx^2 + vy^2)) * (ux * vy - uy * vx)^2

/-- The two square coefficients are opposites, as required for a rectangular conic. -/
theorem cycle_conic_square_coefficients (ux uy vx vy : ℝ) :
    (ux^2 + uy^2) * vx^2 - (vx^2 + vy^2) * ux^2 +
    ((ux^2 + uy^2) * vy^2 - (vx^2 + vy^2) * uy^2) = 0 := by
  ring

/-- The alternating directions specify all four vertices on the same conic. -/
theorem four_cycle_vertices_on_conic (ux uy vx vy s t : ℝ)
    (hs : s^2 = 1) (ht : t^2 = 1) :
    cycleConic ux uy vx vy ((s * ux + t * vx) / 2) ((s * uy + t * vy) / 2) = 0 := by
  unfold cycleConic
  linear_combination
    (vx^2 + vy^2) * ((ux * vx + uy * vy)^2 - (ux^2 + uy^2)^2) * hs +
    (ux^2 + uy^2) * ((vx^2 + vy^2)^2 - (ux * vx + uy * vy)^2) * ht

/-- Nonparallel sides make the homogeneous quadratic part nonzero. -/
theorem cycle_conic_nonzero (ux uy vx vy : ℝ) (hdet : ux * vy - uy * vx ≠ 0) :
    cycleConic ux uy vx vy (-uy) ux ≠ cycleConic ux uy vx vy 0 0 := by
  have alt : cycleConic ux uy vx vy (-uy) ux - cycleConic ux uy vx vy 0 0 =
      4 * (ux^2 + uy^2) * (ux * vy - uy * vx)^2 := by
    unfold cycleConic
    ring
  have hn : 0 < ux^2 + uy^2 := by
    by_cases hx : ux = 0
    · have hy : uy ≠ 0 := by
        intro h
        exact hdet (by simp [hx, h])
      have hpos : 0 < uy^2 := sq_pos_of_ne_zero hy
      simpa [hx] using hpos
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg uy)
  have positive : 0 < 4 * (ux^2 + uy^2) * (ux * vy - uy * vx)^2 :=
    mul_pos (mul_pos (by norm_num) hn) (sq_pos_of_ne_zero hdet)
  exact (sub_pos.mp (alt.symm ▸ positive)).ne'

/-- If the local bound has coefficient one, its global shadow consequence is exact. -/
theorem clean_count (pairs badFour parallelograms orthocentric deficit paths overlap clean : Nat)
    (hMultiplicity : badFour + parallelograms + 5 * orthocentric = pairs)
    (hDeficit : 2 * pairs + deficit = 22644)
    (hPaths : 21978 ≤ paths + 2 * deficit + 12 * orthocentric)
    (hOverlap : paths ≤ overlap)
    (hClean : clean + 33 * badFour = 435897 + overlap) :
    168498 + 29 * deficit + 66 * parallelograms + 306 * orthocentric ≤ 2 * clean := by
  omega

/-- The corresponding fan bound is an alternative to the shadow-budget bound. -/
theorem excess_count (pairs parallelograms orthocentric deficit clean excess : Nat)
    (hDeficit : 2 * pairs + deficit = 22644)
    (hClean : 168498 + 29 * deficit + 66 * parallelograms + 306 * orthocentric ≤ 2 * clean)
    (hFans : 2 * clean + 8 * pairs ≤ 279720 + excess + 16 * orthocentric) :
    25 * deficit + 66 * parallelograms + 290 * orthocentric ≤ excess + 20646 := by
  omega

end Erdos827Cycles

#print axioms Erdos827Cycles.no_five_cycle
#print axioms Erdos827Cycles.four_cycle_parallelogram
#print axioms Erdos827Cycles.four_cycle_apex_conic
#print axioms Erdos827Cycles.cycle_conic_square_coefficients
#print axioms Erdos827Cycles.four_cycle_vertices_on_conic
#print axioms Erdos827Cycles.cycle_conic_nonzero
#print axioms Erdos827Cycles.clean_count
#print axioms Erdos827Cycles.excess_count
