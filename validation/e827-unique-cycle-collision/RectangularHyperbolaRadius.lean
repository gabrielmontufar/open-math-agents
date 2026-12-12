module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RichHyperbola

/-- Four times the squared circumradius as a function of the squared parameters. -/
noncomputable def radiusScore (x y z : ℝ) : ℝ :=
  (1 + x*y) * (1 + x*z) * (1 + y*z) / (x*y*z)

noncomputable def reciprocalWeight (x : ℝ) : ℝ := x + x⁻¹

theorem radiusScore_sum {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    radiusScore x y z = reciprocalWeight x + reciprocalWeight y + reciprocalWeight z +
      reciprocalWeight (x*y*z) := by
  unfold radiusScore reciprocalWeight
  field_simp [hx, hy, hz]
  ring

private theorem equidistant_det_sq (u₀ u₁ v₀ v₁ c₀ c₁ : ℝ)
    (hu : (u₀-c₀)^2 + (u₁-c₁)^2 = c₀^2+c₁^2)
    (hv : (v₀-c₀)^2 + (v₁-c₁)^2 = c₀^2+c₁^2) :
    4*(c₀^2+c₁^2)*(u₀*v₁-u₁*v₀)^2 =
      (u₀^2+u₁^2)*(v₀^2+v₁^2)*((u₀-v₀)^2+(u₁-v₁)^2) := by
  have h₀ : 2*c₀*(u₀*v₁-u₁*v₀) = (u₀^2+u₁^2)*v₁-(v₀^2+v₁^2)*u₁ := by
    linear_combination -v₁*hu + u₁*hv
  have h₁ : 2*c₁*(u₀*v₁-u₁*v₀) = (v₀^2+v₁^2)*u₀-(u₀^2+u₁^2)*v₀ := by
    linear_combination -u₀*hv + v₀*hu
  calc
    _ = (2*c₀*(u₀*v₁-u₁*v₀))^2 + (2*c₁*(u₀*v₁-u₁*v₀))^2 := by ring
    _ = _ := by rw [h₀, h₁]; ring

private theorem chord_sq (t u : ℝ) (ht : t ≠ 0) (hu : u ≠ 0) :
    (u-t)^2 + (u⁻¹-t⁻¹)^2 = (u-t)^2 * (1+t^2*u^2) / (t^2*u^2) := by
  field_simp [ht, hu]
  ring

private theorem determinant (t u v : ℝ) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    (u-t)*(v⁻¹-t⁻¹)-(u⁻¹-t⁻¹)*(v-t) = (u-t)*(v-t)*(v-u)/(t*u*v) := by
  field_simp [ht, hu, hv]
  ring

/-- Any circle through three distinct points of the normalized rectangular hyperbola
has the radius determined by `radiusScore`. -/
theorem radiusScore_of_equidistant {t u v a b r : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hT : (t-a)^2+(t⁻¹-b)^2 = r^2)
    (hU : (u-a)^2+(u⁻¹-b)^2 = r^2)
    (hV : (v-a)^2+(v⁻¹-b)^2 = r^2) :
    4*r^2 = radiusScore (t^2) (u^2) (v^2) := by
  have hU' : ((u-t)-(a-t))^2 + ((u⁻¹-t⁻¹)-(b-t⁻¹))^2 = (a-t)^2+(b-t⁻¹)^2 := by
    linear_combination hU - hT
  have hV' : ((v-t)-(a-t))^2 + ((v⁻¹-t⁻¹)-(b-t⁻¹))^2 = (a-t)^2+(b-t⁻¹)^2 := by
    linear_combination hV - hT
  have hc : (a-t)^2+(b-t⁻¹)^2 = r^2 := by
    linear_combination hT
  let differences := (u-t)*(v-t)*(v-u)
  let denominator := t^2*u^2*v^2
  let numerator := (1+t^2*u^2)*(1+t^2*v^2)*(1+u^2*v^2)
  have hdiff : differences ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr htu.symm) (sub_ne_zero.mpr htv.symm))
      (sub_ne_zero.mpr huv.symm)
  have hden : denominator ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hu)) (pow_ne_zero _ hv)
  have det_sq : ((u-t)*(v⁻¹-t⁻¹)-(u⁻¹-t⁻¹)*(v-t))^2 = differences^2/denominator := by
    rw [determinant t u v ht hu hv]
    dsimp [differences, denominator]
    field_simp [ht, hu, hv]
  have chord_uv : ((u-t)-(v-t))^2 + ((u⁻¹-t⁻¹)-(v⁻¹-t⁻¹))^2 =
      (v-u)^2 * (1+u^2*v^2) / (u^2*v^2) := by
    calc
      _ = (v-u)^2 + (v⁻¹-u⁻¹)^2 := by ring
      _ = _ := chord_sq u v hu hv
  have sides : ((u-t)^2+(u⁻¹-t⁻¹)^2)*((v-t)^2+(v⁻¹-t⁻¹)^2)*
      (((u-t)-(v-t))^2+((u⁻¹-t⁻¹)-(v⁻¹-t⁻¹))^2) =
      differences^2*numerator/denominator^2 := by
    rw [chord_sq t u ht hu, chord_sq t v ht hv, chord_uv]
    dsimp [differences, numerator, denominator]
    field_simp [ht, hu, hv]
  have h := equidistant_det_sq (u-t) (u⁻¹-t⁻¹) (v-t) (v⁻¹-t⁻¹) (a-t) (b-t⁻¹) hU' hV'
  rw [hc, det_sq, sides] at h
  have scaled : differences^2*(4*r^2*denominator) = differences^2*numerator := by
    calc
      _ = (4*r^2*(differences^2/denominator))*denominator^2 := by
        field_simp [hden]
      _ = _ := by
        rw [h]
        field_simp [hden]
  change 4*r^2 = numerator/denominator
  exact (eq_div_iff_mul_eq hden).2 (mul_left_cancel₀ (pow_ne_zero _ hdiff) scaled)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point with first coordinate `t` on the hyperbola `xy = 1` when `t ≠ 0`. -/
noncomputable def normalizedPoint (t : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then t else t⁻¹)

private theorem normalizedPoint_zero (p : ℝ) : normalizedPoint p 0 = p := rfl

private theorem normalizedPoint_one (p : ℝ) : normalizedPoint p 1 = p⁻¹ := rfl

theorem dist_sq_coordinates (p c : Plane) :
    dist p c ^ 2 = (p 0-c 0)^2+(p 1-c 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- The score determines the radius of any Euclidean circle through these three points. -/
theorem radiusScore_of_plane_circle {t u v r : ℝ} {c : Plane}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hT : dist (normalizedPoint t) c = r)
    (hU : dist (normalizedPoint u) c = r)
    (hV : dist (normalizedPoint v) c = r) :
    4*r^2 = radiusScore (t^2) (u^2) (v^2) := by
  have to_coordinates {p : ℝ} (hp : dist (normalizedPoint p) c = r) :
      (p-c 0)^2+(p⁻¹-c 1)^2 = r^2 := by
    have hsquare : dist (normalizedPoint p) c ^ 2 = r^2 := congrArg (fun z : ℝ => z^2) hp
    rw [dist_sq_coordinates, normalizedPoint_zero, normalizedPoint_one] at hsquare
    exact hsquare
  exact radiusScore_of_equidistant ht hu hv htu htv huv
    (to_coordinates hT) (to_coordinates hU) (to_coordinates hV)

end RichHyperbola

#print axioms RichHyperbola.radiusScore_sum
#print axioms RichHyperbola.radiusScore_of_equidistant
#print axioms RichHyperbola.radiusScore_of_plane_circle
