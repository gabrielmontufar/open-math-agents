import Mathlib

open Complex
open scoped ComplexConjugate

namespace Erdos827.ComplementaryPentagons

private noncomputable def cross (u v : ℂ) : ℝ := ((1 - u) * (1 - v)).re

private theorem conj_eq_inv {u : ℂ} (unit : normSq u = 1) : conj u = u⁻¹ := by
  rw [Complex.inv_def, unit]
  simp

private theorem unit_ne_zero {u : ℂ} (unit : normSq u = 1) : u ≠ 0 := by
  rintro rfl
  norm_num at unit

private theorem cross_zero_of_neg_product {x y : ℂ} (unit : normSq x = 1)
    (product : x * y = -1) : cross x y = 0 := by
  have y_eq : y = -conj x := by
    calc
      y = x⁻¹ * (x*y) := by field_simp [unit_ne_zero unit]
      _ = -conj x := by rw [product, conj_eq_inv unit]; ring
  have algebra : (1-x)*(1-y) = -(x+y) := by linear_combination product
  unfold cross
  rw [algebra, Complex.neg_re, Complex.add_re, y_eq, Complex.neg_re, Complex.conj_re]
  ring

private theorem local_rigidity
    {u v w x y : ℂ} (hu : normSq u = 1) (hv : normSq v = 1)
    (hw : normSq w = 1) (hx : normSq x = 1)
    (v_ne : v ≠ 1) (product : u*v*w*x*y = 1)
    (tie : cross u v = cross v w) (remaining : cross x y ≠ 0) :
    u = w := by
  by_contra uneven
  let z : ℂ := (1-v)*(w-u)
  have z_re : z.re = 0 := by
    have diff : z = (1-u)*(1-v) - (1-v)*(1-w) := by dsimp [z]; ring
    rw [diff, Complex.sub_re]
    exact sub_eq_zero.mpr tie
  have zero : z + conj z = 0 := by
    rw [Complex.add_conj, z_re]
    norm_num
  have factor : (z + conj z)*(u*v*w) = z*(u*v*w+1) := by
    dsimp [z]
    simp only [map_mul, map_sub, map_one, conj_eq_inv hu, conj_eq_inv hv, conj_eq_inv hw]
    field_simp [unit_ne_zero hu, unit_ne_zero hv, unit_ne_zero hw] <;> ring
  have z_ne : z ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr v_ne.symm) (sub_ne_zero.mpr (Ne.symm uneven))
  have sum_zero : u*v*w+1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left z_ne
    rw [← factor, zero, zero_mul]
  have uvw : u*v*w = -1 := by linear_combination sum_zero
  have x_y : x*y = -1 := by
    have p : (u*v*w)*(x*y) = 1 := by simpa only [mul_assoc] using product
    rw [uvw] at p
    linear_combination -p
  exact remaining (cross_zero_of_neg_product hx x_y)

private theorem five_ratios
    (u : Fin 5 → ℂ) (unit : ∀ i, normSq (u i) = 1)
    (nontrivial : ∀ i, u i ≠ 1)
    (prod : u 0*u 1*u 2*u 3*u 4 = 1) {ρ : ℝ}
    (hne : ρ ≠ 0) (common : ∀ i, cross (u i) (u (i+2)) = ρ) :
    ∀ i, u i = u 0 := by
  have step (i : Fin 5) : u i = u (i+4) := by
    have reorder : u i*u (i+2)*u (i+4)*u (i+1)*u (i+3) = 1 := by
      calc
        _ = u 0*u 1*u 2*u 3*u 4 := by
          fin_cases i
          · change u 0*u 2*u 4*u 1*u 3 = _
            ring
          · change u 1*u 3*u 0*u 2*u 4 = _
            ring
          · change u 2*u 4*u 1*u 3*u 0 = _
            ring
          · change u 3*u 0*u 2*u 4*u 1 = _
            ring
          · change u 4*u 1*u 3*u 0*u 2 = _
            ring
        _ = 1 := prod
    have ii : (i+2)+2 = i+4 := by fin_cases i <;> decide
    have ij : (i+1)+2 = i+3 := by fin_cases i <;> decide
    have cross₁ := (common i).trans ((common (i+2)).symm)
    rw [ii] at cross₁
    have cross₂ : cross (u (i+1)) (u (i+3)) ≠ 0 := by
      rw [← ij, common]
      exact hne
    exact local_rigidity (unit i) (unit (i+2)) (unit (i+4)) (unit (i+1))
      (nontrivial (i+2)) reorder cross₁ cross₂
  have e1 : u 1 = u 0 := step 1
  have e2 : u 2 = u 1 := step 2
  have e3 : u 3 = u 2 := step 3
  have e4 : u 4 = u 3 := step 4
  intro i
  fin_cases i
  · rfl
  · exact e1
  · exact e2.trans e1
  · exact e3.trans (e2.trans e1)
  · exact e4.trans (e3.trans (e2.trans e1))

private theorem norm_shift (u v : ℂ) (hu : normSq u = 1) (hv : normSq v = 1) :
    normSq (u⁻¹ + v - 1) = 1 + 2 * cross u v := by
  rw [← conj_eq_inv hu, normSq_sub, normSq_add]
  simp only [map_one, mul_one, normSq_one, normSq_conj, hu, hv, ← map_mul, conj_re, Complex.add_re]
  unfold cross
  rw [show (1-u)*(1-v) = (1:ℂ)-u-v+u*v by ring,
    Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.one_re]
  ring

/-- For complementary pentagons of equal-radius circles through a common origin,
the two center identities force all five leaves onto a circle when the radii differ. -/
theorem complementary_cycle_centers
    (leaf first second : Fin 5 → ℂ) {R S : ℝ}
    (Rpos : 0 < R) (different : R ≠ S)
    (distinct : Function.Injective first)
    (norm_first : ∀ i, normSq (first i) = R)
    (norm_second : ∀ i, normSq (second i) = S)
    (first_sum : ∀ i, first (i-1) + first i = leaf i)
    (second_sum : ∀ i, second (i-2) + second i = leaf i) :
    ∀ i, normSq (leaf i) = normSq (leaf 0) := by
  let model (i : Fin 5) := first i + first (i+1) - first (i-2)
  have model_sum (i : Fin 5) : model (i-2) + model i = leaf i := by
    calc
      _ = first (i-1) + first i := by
        fin_cases i <;> dsimp [model] <;> norm_num <;> ring
      _ = _ := first_sum i
  let error (i : Fin 5) := second i - model i
  have error_sum (i : Fin 5) : error (i-2) + error i = 0 := by
    dsimp [error]
    linear_combination second_sum i - model_sum i
  have a0 : error 3 + error 0 = 0 := error_sum 0
  have a1 : error 4 + error 1 = 0 := error_sum 1
  have a2 : error 0 + error 2 = 0 := error_sum 2
  have a3 : error 1 + error 3 = 0 := error_sum 3
  have a4 : error 2 + error 4 = 0 := error_sum 4
  have z0 : error 0 = 0 := by
    linear_combination (1/2:ℂ) * (a0 - a3 + a1 - a4 + a2)
  have z1 : error 1 = 0 := by linear_combination a3 - a0 + z0
  have z2 : error 2 = 0 := by linear_combination a2 - z0
  have z3 : error 3 = 0 := by linear_combination a0 - z0
  have z4 : error 4 = 0 := by linear_combination a4 - z2
  have fixed (i : Fin 5) : second i = model i := by
    apply sub_eq_zero.mp
    change error i = 0
    fin_cases i <;> assumption
  have first_ne (i : Fin 5) : first i ≠ 0 :=
    normSq_pos.mp (by rw [norm_first]; exact Rpos)
  let ratio (i : Fin 5) := first (i+2) / first i
  have unit (i : Fin 5) : normSq (ratio i) = 1 := by
    rw [show ratio i = first (i+2) / first i from rfl, normSq_div, norm_first, norm_first,
      div_self Rpos.ne']
  have rne (i : Fin 5) : ratio i ≠ 1 := by
    intro eq
    have same := distinct ((div_eq_one_iff_eq (first_ne i)).mp eq)
    exact (show i+2 ≠ i by fin_cases i <;> decide) same
  have advance (i : Fin 5) : first (i+2) = first i * ratio i := by
    dsimp [ratio]
    field_simp [first_ne i]
  have product : ratio 0*ratio 1*ratio 2*ratio 3*ratio 4 = 1 := by
    change (first 2 / first 0) * (first 3 / first 1) * (first 4 / first 2) *
      (first 0 / first 3) * (first 1 / first 4) = 1
    field_simp [first_ne 0, first_ne 1, first_ne 2, first_ne 3, first_ne 4] <;> ring
  let ρ := (S/R-1)/2
  have ρ_ne : ρ ≠ 0 := by
    intro eq
    apply different
    dsimp [ρ] at eq
    have h : S / R = 1 := by linarith only [eq]
    have same := (div_eq_iff Rpos.ne').mp h
    linarith only [same]
  have uniform (i : Fin 5) : cross (ratio i) (ratio (i+2)) = ρ := by
    have inverse : first i = first (i+2) * (ratio i)⁻¹ := by
      rw [advance i, mul_assoc, mul_inv_cancel₀ (unit_ne_zero (unit i)), mul_one]
    have e₁ : (i+4)+1 = i := by fin_cases i <;> decide
    have e₂ : (i+4)-2 = i+2 := by fin_cases i <;> decide
    have e₃ : (i+2)+2 = i+4 := by fin_cases i <;> decide
    have second_expr : second (i+4) = first (i+2) * ((ratio i)⁻¹ + ratio (i+2) - 1) := by
      rw [fixed, show model (i+4) =
        first (i+4) + first ((i+4)+1) - first ((i+4)-2) from rfl, e₁, e₂, ← e₃]
      rw [advance (i+2)]
      nth_rw 1 [inverse]
      ring
    have hnorm := norm_second (i+4)
    rw [second_expr, normSq_mul, norm_first, norm_shift _ _ (unit i) (unit (i+2))] at hnorm
    have divnorm : S/R = 1 + 2 * cross (ratio i) (ratio (i+2)) := by
      apply (div_eq_iff Rpos.ne').mpr
      rw [mul_comm]
      exact hnorm.symm
    dsimp [ρ]
    linarith only [divnorm]
  have all_ratio := five_ratios ratio unit rne product ρ_ne uniform
  have step (i : Fin 5) : first (i+2) = first i * ratio 0 := by
    simpa only [all_ratio i] using advance i
  have bnorm (i : Fin 5) : normSq (leaf i) = R * normSq (1 + ratio 0^3) := by
    have idx₁ : (i-1)+2 = i+1 := by fin_cases i <;> decide
    have idx₂ : (i+1)+2 = i+3 := by fin_cases i <;> decide
    have idx₃ : (i+3)+2 = i := by fin_cases i <;> decide
    have e₁ := step (i-1)
    have e₂ := step (i+1)
    have e₃ := step (i+3)
    rw [idx₁] at e₁
    rw [idx₂] at e₂
    rw [idx₃] at e₃
    have change_i : first i = first (i-1) * ratio 0^3 := by rw [e₃,e₂,e₁]; ring
    have factor : leaf i = first (i-1) * (1 + ratio 0^3) := by
      rw [← first_sum i, change_i]
      ring
    rw [factor, normSq_mul, norm_first]
  exact fun i => (bnorm i).trans (bnorm 0).symm

end Erdos827.ComplementaryPentagons

#print axioms Erdos827.ComplementaryPentagons.complementary_cycle_centers
