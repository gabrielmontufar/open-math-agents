module

public import RectangularHyperbolaRadius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RichHyperbola

noncomputable def conicQuadratic (A B x y : ℝ) : ℝ :=
  A * (x^2 - y^2) + 2*B*(x*y)

noncomputable def conicValue (A B D E F x y : ℝ) : ℝ :=
  conicQuadratic A B x y + D*x + E*y + F

noncomputable def conicCenterX (A B D E : ℝ) : ℝ :=
  -(A*D + B*E) / (2*(A^2+B^2))

noncomputable def conicCenterY (A B D E : ℝ) : ℝ :=
  (A*E - B*D) / (2*(A^2+B^2))

theorem conic_discriminant_pos {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) : 0 < A^2+B^2 := by
  have hs (t : ℝ) (ht : t ≠ 0) : 0 < t^2 :=
    lt_of_le_of_ne (sq_nonneg t) (pow_ne_zero _ ht).symm
  rcases h with hA | hB
  · exact add_pos_of_pos_of_nonneg (hs A hA) (sq_nonneg B)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg A) (hs B hB)

private theorem translated_conic {A B D E F : ℝ} (h : A^2+B^2 ≠ 0) (x y : ℝ) :
    conicValue A B D E F x y =
      conicQuadratic A B (x - conicCenterX A B D E) (y - conicCenterY A B D E) +
      conicValue A B D E F (conicCenterX A B D E) (conicCenterY A B D E) := by
  let cx := conicCenterX A B D E
  let cy := conicCenterY A B D E
  have hX : 2*A*cx + 2*B*cy + D = 0 := by
    dsimp only [cx, cy, conicCenterX, conicCenterY]
    field_simp [h] <;> ring
  have hY : 2*B*cx - 2*A*cy + E = 0 := by
    dsimp only [cx, cy, conicCenterX, conicCenterY]
    field_simp [h] <;> ring
  change conicValue A B D E F x y =
    conicQuadratic A B (x-cx) (y-cy) + conicValue A B D E F cx cy
  unfold conicValue conicQuadratic
  linear_combination (x-cx)*hX + (y-cy)*hY

/-- Two perpendicular coordinate rows of equal length factor the translated quadratic. -/
private theorem factor_quadratic {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ a b w : ℝ, 0 < a^2+b^2 ∧ w ≠ 0 ∧ ∀ x y : ℝ,
      (a*x-b*y)*(b*x+a*y) = w*conicQuadratic A B x y := by
  let m := Real.sqrt (A^2+B^2)
  have hm2 : m^2 = A^2+B^2 := Real.sq_sqrt (conic_discriminant_pos hAB).le
  by_cases h : m+B = 0
  · have hm : m = -B := by linarith only [h]
    have hB2 : m^2 = B^2 := by rw [hm, neg_sq]
    have hA : A = 0 := sq_eq_zero_iff.mp (by linarith only [hm2, hB2])
    have hB : B ≠ 0 := hAB.resolve_left (fun hA' => hA' hA)
    have h2B : 2*B ≠ 0 := mul_ne_zero (by norm_num) hB
    refine ⟨1, 0, (2*B)⁻¹, by norm_num, inv_ne_zero h2B, ?_⟩
    intro x y
    simp only [one_mul, zero_mul, sub_zero, zero_add, conicQuadratic, hA]
    rw [← mul_assoc, inv_mul_cancel₀ h2B, one_mul]
  · have hp : 0 < (m+B)^2 :=
      lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero _ h).symm
    refine ⟨m+B, A, m+B, add_pos_of_pos_of_nonneg hp (sq_nonneg A), h, ?_⟩
    intro x y
    unfold conicQuadratic
    linear_combination (x*y)*hm2

noncomputable def planePoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

@[simp] theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl
@[simp] theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

noncomputable def centeredFrame (a b cx cy : ℝ) (p : Plane) : Plane :=
  planePoint (a*(p 0-cx)-b*(p 1-cy)) (b*(p 0-cx)+a*(p 1-cy))

/-- Translate by the specified conic center and write the equation as a coordinate product. -/
theorem rectangular_normal_form {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ a b k : ℝ, 0 < a^2+b^2 ∧
      ∀ p : Plane, conicValue A B D E F (p 0) (p 1) = 0 ↔
        let P := centeredFrame a b (conicCenterX A B D E) (conicCenterY A B D E) p
        P 0 * P 1 = k := by
  let cx := conicCenterX A B D E
  let cy := conicCenterY A B D E
  obtain ⟨a, b, w, hs, hw, hfactor⟩ := factor_quadratic hAB
  refine ⟨a, b, -w * conicValue A B D E F cx cy, hs, ?_⟩
  intro p
  simp only [centeredFrame, planePoint_zero, planePoint_one]
  rw [translated_conic (ne_of_gt (conic_discriminant_pos hAB)), hfactor]
  constructor
  · intro h
    linear_combination w*h
  · intro h
    apply mul_left_cancel₀ hw
    linear_combination h

private theorem frame_opposite {a b cx cy : ℝ} (hs : 0 < a^2+b^2) {p q : Plane}
    (hu : centeredFrame a b cx cy p 0 + centeredFrame a b cx cy q 0 = 0)
    (hv : centeredFrame a b cx cy p 1 + centeredFrame a b cx cy q 1 = 0) :
    p 0 + q 0 = 2*cx ∧ p 1 + q 1 = 2*cy := by
  simp only [centeredFrame, planePoint_zero, planePoint_one] at hu hv
  constructor
  · apply mul_left_cancel₀ (ne_of_gt hs)
    linear_combination a*hu + b*hv
  · apply mul_left_cancel₀ (ne_of_gt hs)
    linear_combination a*hv - b*hu

/-- Normalize a nonzero product level by a similarity, preserving opposition about the center. -/
theorem normalize_product_level {a b cx cy k : ℝ} (hs : 0 < a^2+b^2) (hk : k ≠ 0) :
    ∃ (T : Plane → Plane) (scale : ℝ), 0 < scale ∧
      (∀ p q, dist (T p) (T q) = scale * dist p q) ∧
      (∀ p, centeredFrame a b cx cy p 0 * centeredFrame a b cx cy p 1 = k →
        (T p) 0 * (T p) 1 = 1) ∧
      (∀ p q, (T p) 0 + (T q) 0 = 0 → (T p) 1 + (T q) 1 = 0 →
        p 0 + q 0 = 2*cx ∧ p 1 + q 1 = 2*cy) := by
  let δ := Real.sqrt |k|
  have hδ : 0 < δ := Real.sqrt_pos.mpr (abs_pos.mpr hk)
  let t := δ⁻¹
  have ht : 0 < t := inv_pos.mpr hδ
  let e : ℝ := if 0 ≤ k then 1 else -1
  have he2 : e^2 = 1 := by
    by_cases h : 0 ≤ k <;> simp [e, h]
  have hek : e*k = |k| := by
    by_cases h : 0 ≤ k
    · simp [e, h, abs_of_nonneg h]
    · simp [e, h, abs_of_neg (lt_of_not_ge h)]
  have he : e ≠ 0 := by
    intro h
    norm_num [h] at he2
  have htk : t^2 * |k| = 1 := by
    calc
      _ = t^2 * δ^2 := congrArg (fun u : ℝ => t^2*u) (Real.sq_sqrt (abs_nonneg k)).symm
      _ = 1 := by dsimp only [t]; field_simp [ne_of_gt hδ]
  let C := centeredFrame a b cx cy
  let T := fun p : Plane => planePoint (t*C p 0) (e*t*C p 1)
  let scale := t * Real.sqrt (a^2+b^2)
  have hscale : 0 < scale := mul_pos ht (Real.sqrt_pos.mpr hs)
  refine ⟨T, scale, hscale, ?_, ?_, ?_⟩
  · intro p q
    have hsq : dist (T p) (T q)^2 = (scale * dist p q)^2 := by
      rw [dist_sq_coordinates (T p) (T q), mul_pow, dist_sq_coordinates p q]
      have hscale2 : scale^2 = t^2*(a^2+b^2) := by
        dsimp only [scale]
        rw [mul_pow, Real.sq_sqrt hs.le]
      rw [hscale2]
      simp only [T, C, centeredFrame, planePoint_zero, planePoint_one]
      linear_combination (t*(b*(p 0-q 0)+a*(p 1-q 1)))^2 * he2
    have hroots := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_nonneg hscale.le dist_nonneg)]
      using hroots
  · intro p hp
    change C p 0 * C p 1 = k at hp
    simp only [T, planePoint_zero, planePoint_one]
    calc
      _ = t^2*(e*(C p 0*C p 1)) := by ring
      _ = 1 := by rw [hp, hek, htk]
  · intro p q hu hv
    simp only [T, planePoint_zero, planePoint_one, ← mul_add] at hu hv
    exact frame_opposite hs
      ((mul_eq_zero.mp hu).resolve_left (ne_of_gt ht))
      ((mul_eq_zero.mp hv).resolve_left (mul_ne_zero he (ne_of_gt ht)))

/-- A point on the unit product level is the normalized point with its first coordinate. -/
theorem point_on_unit_product {p : Plane} (hp : p 0 * p 1 = 1) :
    p 0 ≠ 0 ∧ p = normalizedPoint (p 0) := by
  have h0 : p 0 ≠ 0 := by
    intro h
    norm_num [h] at hp
  have h1 : p 1 = (p 0)⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [hp, mul_inv_cancel₀ h0]
  refine ⟨h0, PiLp.ext ?_⟩
  intro i
  refine Fin.cases ?_ (fun j : Fin 1 => ?_) i
  · rfl
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact h1

end RichHyperbola

#print axioms RichHyperbola.rectangular_normal_form
#print axioms RichHyperbola.normalize_product_level
#print axioms RichHyperbola.point_on_unit_product

