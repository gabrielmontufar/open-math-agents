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
    (-(ux^2 + uy^2) * (ux * vy - uy * vx)^2) * hs +
    ((vx^2 + vy^2) * (ux * vy - uy * vx)^2) * ht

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

namespace Erdos827Cycles

private theorem opposite_side_squared_norm
    (ax ay bx bY cx cy wx wy radiusSq : ℝ)
    (ha : (ax-cx)^2 + (ay-cy)^2 = radiusSq)
    (hb : (bx-cx)^2 + (bY-cy)^2 = radiusSq)
    (hb' : (-bx-cx)^2 + (-bY-cy)^2 = radiusSq)
    (hw : (wx-(ax+bx-cx))^2 + (wy-(ay+bY-cy))^2 = radiusSq)
    (hw' : (wx+(ax+bx-cx))^2 + (wy+(ay+bY-cy))^2 = radiusSq) :
    wx^2 + wy^2 = -(bx^2+bY^2) - 2*(ax*bx+ay*bY) := by
  linear_combination (1/2:ℝ)*hw + (1/2:ℝ)*hw' - ha - (1/2:ℝ)*hb + (1/2:ℝ)*hb'

/-- A point cannot lie on the unoccupied circles for both opposite-side pairs
of a parallelogram when the two prescribed radii are its triangle radii. -/
theorem no_two_color_star (ax ay bx bY ux uy vx vy wx wy ra rb : ℝ)
    (hua : (ax-ux)^2 + (ay-uy)^2 = ra)
    (hub : (bx-ux)^2 + (bY-uy)^2 = ra)
    (hub' : (-bx-ux)^2 + (-bY-uy)^2 = ra)
    (hva : (ax-vx)^2 + (ay-vy)^2 = rb)
    (hva' : (-ax-vx)^2 + (-ay-vy)^2 = rb)
    (hvb' : (-bx-vx)^2 + (-bY-vy)^2 = rb)
    (hwa : (wx-(ax+bx-ux))^2 + (wy-(ay+bY-uy))^2 = ra)
    (hwa' : (wx+(ax+bx-ux))^2 + (wy+(ay+bY-uy))^2 = ra)
    (hwb : (wx-(-bx+ax-vx))^2 + (wy-(-bY+ay-vy))^2 = rb)
    (hwb' : (wx+(-bx+ax-vx))^2 + (wy+(-bY+ay-vy))^2 = rb)
    (hIndependent : ax * bY - ay * bx ≠ 0) : False := by
  have hA := opposite_side_squared_norm ax ay bx bY ux uy wx wy ra hua hub hub' hwa hwa'
  have hB := opposite_side_squared_norm (-bx) (-bY) ax ay vx vy wx wy rb hvb' hva hva' hwb hwb'
  have hsum : 2*(wx^2+wy^2)+(ax^2+ay^2)+(bx^2+bY^2) = 0 := by
    linear_combination hA + hB
  have hx2 : ax^2 = 0 := by
    nlinarith only [hsum, sq_nonneg wx, sq_nonneg wy, sq_nonneg ax,
      sq_nonneg ay, sq_nonneg bx, sq_nonneg bY]
  have hy2 : ay^2 = 0 := by
    nlinarith only [hsum, sq_nonneg wx, sq_nonneg wy, sq_nonneg ax,
      sq_nonneg ay, sq_nonneg bx, sq_nonneg bY]
  have hx : ax = 0 := by simpa using hx2
  have hy : ay = 0 := by simpa using hy2
  exact hIndependent (by simp [hx, hy])

private theorem norm_positive_of_determinant (ax ay bx bY : ℝ)
    (hDet : ax*bY-ay*bx ≠ 0) : 0 < ax^2+ay^2 := by
  by_contra! h
  have hx2 : ax^2 = 0 := by nlinarith only [h, sq_nonneg ax, sq_nonneg ay]
  have hy2 : ay^2 = 0 := by nlinarith only [h, sq_nonneg ax, sq_nonneg ay]
  have hx : ax = 0 := by simpa using hx2
  have hy : ay = 0 := by simpa using hy2
  exact hDet (by simp [hx, hy])

/-- Algebraic form of the two-color spanning middle-edge path.
All centers use coordinates with the parallelogram centered at the origin. -/
theorem no_two_color_path (ax ay bx bY wx wy ux uy vx vy : ℝ)
    (hDet : ax*bY-ay*bx ≠ 0) (hNorm : ax^2+ay^2 ≠ bx^2+bY^2)
    (hAb : bx*ux+bY*uy = 0)
    (hAa : 2*(ax*ux+ay*uy) = (ax^2+ay^2)-(bx^2+bY^2))
    (hBa : ax*vx+ay*vy = 0)
    (hBb : 2*(bx*vx+bY*vy) = (bx^2+bY^2)-(ax^2+ay^2))
    (hDa : ax*(wx+bx-ux)+ay*(wy+bY-uy) = 0)
    (hDb : bx*(wx-ax+vx)+bY*(wy-ay+vy) = 0)
    (hRa : (wx+bx-ux)^2+(wy+bY-uy)^2+(ax^2+ay^2) = ux^2+uy^2+(bx^2+bY^2))
    (hRb : (wx-ax+vx)^2+(wy-ay+vy)^2+(bx^2+bY^2) = vx^2+vy^2+(ax^2+ay^2)) :
    False := by
  let p := ax^2+ay^2
  let q := bx^2+bY^2
  let s := ax*bx+ay*bY
  let t := (p-q)/2
  let f := (p+q)/2
  let g := (ax*bY-ay*bx)^2
  have hau : ax*ux+ay*uy = t := by
    dsimp [t,p,q]
    linear_combination (1/2:ℝ)*hAa
  have hbv : bx*vx+bY*vy = -t := by
    dsimp [t,p,q]
    linear_combination (1/2:ℝ)*hBb
  have hda : bx*(wx+bx-ux)+bY*(wy+bY-uy) = f+s := by
    dsimp [f,p,q,s]
    linear_combination hDb - (1/2:ℝ)*hBb - hAb
  have hdb : ax*(wx-ax+vx)+ay*(wy-ay+vy) = -(f+s) := by
    dsimp [f,p,q,s]
    linear_combination hDa + (1/2:ℝ)*hAa + hBa
  have gsym : (bx*ay-bY*ax)^2 = g := by
    dsimp [g]
    ring
  have hdaNorm := determinant_norm ax ay bx bY (wx+bx-ux) (wy+bY-uy) hDa
  have hdbNorm := determinant_norm bx bY ax ay (wx-ax+vx) (wy-ay+vy) hDb
  have huNorm := determinant_norm bx bY ax ay ux uy hAb
  have hvNorm := determinant_norm ax ay bx bY vx vy hBa
  rw [hda] at hdaNorm
  rw [gsym, hdb, neg_sq] at hdbNorm
  rw [gsym, hau] at huNorm
  rw [hbv, neg_sq] at hvNorm
  change g*((wx+bx-ux)^2+(wy+bY-uy)^2) = p*(f+s)^2 at hdaNorm
  change g*((wx-ax+vx)^2+(wy-ay+vy)^2) = q*(f+s)^2 at hdbNorm
  change g*(ux^2+uy^2) = q*t^2 at huNorm
  change g*(vx^2+vy^2) = p*t^2 at hvNorm
  change (wx+bx-ux)^2+(wy+bY-uy)^2+p = ux^2+uy^2+q at hRa
  change (wx-ax+vx)^2+(wy-ay+vy)^2+q = vx^2+vy^2+p at hRb
  have hEqA : p*(f+s)^2-q*t^2+(p-q)*g = 0 := by
    linear_combination g*hRa-hdaNorm+huNorm
  have hEqB : q*(f+s)^2-p*t^2+(q-p)*g = 0 := by
    linear_combination g*hRb-hdbNorm+hvNorm
  have hEq : (p-q)*(p+q)*(t^2+g) = 0 := by
    linear_combination q*hEqA-p*hEqB
  have hp : 0 < p := norm_positive_of_determinant ax ay bx bY hDet
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hg : 0 < g := sq_pos_of_ne_zero hDet
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hNorm) (ne_of_gt (add_pos_of_pos_of_nonneg hp hq)))
    (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) hg))) hEq

/-- Combining pair overlap and monochromatic paths in the five-set shadow. -/
theorem strengthened_clean_count (pairs badFour parallelograms orthocentric deficit paths
    overlap clean repeatedPairs fourCycles : Nat)
    (hMultiplicity : badFour + parallelograms + 5*orthocentric = pairs)
    (hDeficit : 2*pairs+deficit = 22644)
    (hPaths : 21978 ≤ paths+2*deficit+12*orthocentric)
    (hPairOverlap : 20*badFour ≤ repeatedPairs+116550)
    (hJoint : repeatedPairs+2*paths ≤ 4*overlap+2*fourCycles)
    (hClean : clean+33*badFour = 435897+overlap)
    (hCycles : fourCycles ≤ 16*parallelograms) :
    402930+52*deficit+80*parallelograms+536*orthocentric ≤ 4*clean := by
  omega

/-- The supporting line at degree two strengthens the high-parallelogram branch. -/
theorem optimized_deficit_bound (pairs badFour parallelograms orthocentric deficit clean
    energy repeatedPairs overlap : Nat)
    (hMultiplicity : badFour+parallelograms+5*orthocentric = pairs)
    (hDeficit : 2*pairs+deficit = 22644)
    (hPairOverlap : 8*badFour ≤ repeatedPairs+23310)
    (hOverlap : 2*repeatedPairs ≤ 5*overlap)
    (hClean : clean+33*badFour = 435897+overlap)
    (hEnergy : 4*pairs+2*clean ≤ energy)
    (hFan : energy+18*deficit ≤ 803862) :
    2236428+278*deficit+596*parallelograms+2980*orthocentric ≤ 10*energy ∧
    458*deficit+596*parallelograms+2980*orthocentric ≤ 5802192 ∧
    (154 ≤ parallelograms → deficit ≤ 12468) := by
  omega

theorem tight_deficit_boundary (pairs badFour parallelograms orthocentric clean energy
    repeatedPairs overlap : Nat)
    (hMultiplicity : badFour+parallelograms+5*orthocentric = pairs)
    (hDeficit : 2*pairs+12468 = 22644)
    (hLarge : 154 ≤ parallelograms)
    (hPairOverlap : 8*badFour ≤ repeatedPairs+23310)
    (hOverlap : 2*repeatedPairs ≤ 5*overlap)
    (hClean : clean+33*badFour = 435897+overlap)
    (hEnergy : 4*pairs+2*clean ≤ energy)
    (hFan : energy+18*12468 ≤ 803862) :
    parallelograms = 154 ∧ orthocentric = 0 ∧ badFour = 4934 ∧
    16162 ≤ repeatedPairs ∧ repeatedPairs ≤ 16170 ∧
    5*overlap ≤ 2*repeatedPairs+16 ∧ energy ≤ 4*pairs+2*clean+6 := by
  have hb := (optimized_deficit_bound pairs badFour parallelograms orthocentric 12468
    clean energy repeatedPairs overlap hMultiplicity hDeficit hPairOverlap hOverlap
    hClean hEnergy hFan).2.1
  omega

end Erdos827Cycles

#print axioms Erdos827Cycles.no_two_color_star
#print axioms Erdos827Cycles.no_two_color_path
#print axioms Erdos827Cycles.strengthened_clean_count
#print axioms Erdos827Cycles.optimized_deficit_bound
#print axioms Erdos827Cycles.tight_deficit_boundary
