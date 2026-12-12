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


private theorem origin_chord_centers {b a z : ℂ} {R : ℝ}
    (nonzero : b ≠ 0) (different : a ≠ z)
    (a_norm : normSq a = R) (z_norm : normSq z = R)
    (a_chord : normSq (b-a) = R) (z_chord : normSq (b-z) = R) :
    a + z = b := by
  have real_half {w : ℂ} (equal : normSq (b-w) = normSq w) : (w/b).re = 1/2 := by
    have shift : w/b-1 = -((b-w)/b) := by field_simp [nonzero] <;> ring
    have square : normSq (w/b-1) = normSq (w/b) := by
      rw [shift, normSq_neg, normSq_div, normSq_div, equal]
    rw [normSq_sub, normSq_one, map_one, mul_one] at square
    linarith only [square]
  have ha := real_half (a_chord.trans a_norm.symm)
  have hz := real_half (z_chord.trans z_norm.symm)
  have imag_sq : (a/b).im^2 = (z/b).im^2 := by
    have equal : normSq (a/b) = normSq (z/b) := by
      rw [normSq_div, normSq_div, a_norm, z_norm]
    rw [normSq_apply, normSq_apply, ha, hz] at equal
    linarith only [equal]
  have im_opposite : (a/b).im = -(z/b).im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp imag_sq with same | opposite
    · exfalso
      apply different
      have eq : a/b = z/b := Complex.ext (ha.trans hz.symm) same
      have scaled := congrArg (fun w : ℂ => w*b) eq
      simpa only [div_mul_cancel₀ _ nonzero] using scaled
    · exact opposite
  have sum : a/b + z/b = 1 := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.one_re, ha, hz]
      norm_num
    · rw [Complex.add_im, Complex.one_im, im_opposite]
      ring
  rw [← add_div] at sum
  exact (div_eq_one_iff_eq nonzero).mp sum

/-- A five-vertex fan in general position cannot have complementary monochromatic
five-cycles of distinct radii. The apex is at the origin and the circle data are
given in squared distances. -/
theorem no_complementary_five_cycles (b : Fin 5 ↪ ℂ) (nonzero : ∀ i, b i ≠ 0)
    (no_four : ∀ Q : Finset ℂ, Q ⊆ insert 0 ((Finset.univ : Finset (Fin 5)).map b) →
      Q.card = 4 → ∀ center r, ¬ ∀ p ∈ Q, normSq (p-center) = r)
    {R S : ℝ} (Rpos : 0 < R) (different : R ≠ S)
    (first_cycle : ∀ i, ∃ center : ℂ,
      normSq center = R ∧ normSq (b i-center) = R ∧ normSq (b (i+1)-center) = R)
    (second_cycle : ∀ i, ∃ center : ℂ,
      normSq center = S ∧ normSq (b i-center) = S ∧ normSq (b (i+2)-center) = S) : False := by
  classical
  choose first hfirst using first_cycle
  choose second hsecond using second_cycle
  have leaves_in (i : Fin 5) : b i ∈ (Finset.univ : Finset (Fin 5)).map b :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have three (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (center : ℂ) (r : ℝ) (origin : normSq center = r)
      (hi : normSq (b i-center) = r) (hj : normSq (b j-center) = r)
      (hk : normSq (b k-center) = r) : False := by
    have subset : ({0, b i, b j, b k} : Finset ℂ) ⊆
        insert 0 ((Finset.univ : Finset (Fin 5)).map b) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp
      · exact Finset.mem_insert_of_mem (leaves_in i)
      · exact Finset.mem_insert_of_mem (leaves_in j)
      · exact Finset.mem_insert_of_mem (leaves_in k)
    have four : ({0, b i, b j, b k} : Finset ℂ).card = 4 := by
      simp [Ne.symm (nonzero i), Ne.symm (nonzero j), Ne.symm (nonzero k),
        b.injective.ne hij, b.injective.ne hik, b.injective.ne hjk]
    apply no_four _ subset four center r
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa only [zero_sub, normSq_neg] using origin
    · exact hi
    · exact hj
    · exact hk
  have first_inj : Function.Injective first := by
    intro i j eq
    by_contra hij
    have next_ne : i ≠ i+1 := by fin_cases i <;> decide
    by_cases hj : j = i+1
    · subst j
      have far : i ≠ (i+1)+1 := by fin_cases i <;> decide
      have next : i+1 ≠ (i+1)+1 := by fin_cases i <;> decide
      exact three i (i+1) ((i+1)+1) next_ne far next (first i) R
        (hfirst i).1 (hfirst i).2.1 (hfirst i).2.2 (eq ▸ (hfirst (i+1)).2.2)
    · exact three i (i+1) j next_ne hij (Ne.symm hj) (first i) R
        (hfirst i).1 (hfirst i).2.1 (hfirst i).2.2 (eq ▸ (hfirst j).2.1)
  have first_rel (i : Fin 5) : first (i-1) + first i = b i := by
    have idx : (i-1)+1 = i := by fin_cases i <;> decide
    have left := (hfirst (i-1)).2.2
    rw [idx] at left
    exact origin_chord_centers (nonzero i) (first_inj.ne (by fin_cases i <;> decide))
      (hfirst (i-1)).1 (hfirst i).1 left (hfirst i).2.1
  have second_rel (i : Fin 5) : second (i-2) + second i = b i := by
    have idx : (i-2)+2 = i := by fin_cases i <;> decide
    have left := (hsecond (i-2)).2.2
    rw [idx] at left
    have separate : second (i-2) ≠ second i := by
      intro equal
      exact three (i-2) i (i+2) (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide) (second (i-2)) S
        (hsecond (i-2)).1 (hsecond (i-2)).2.1 left (equal ▸ (hsecond i).2.2)
    exact origin_chord_centers (nonzero i) separate (hsecond (i-2)).1 (hsecond i).1
      left (hsecond i).2.1
  have same := complementary_cycle_centers b first second Rpos different first_inj
    (fun i => (hfirst i).1) (fun i => (hsecond i).1) first_rel second_rel
  have subset : ({b 0, b 1, b 2, b 3} : Finset ℂ) ⊆
      insert 0 ((Finset.univ : Finset (Fin 5)).map b) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact Finset.mem_insert_of_mem (leaves_in _)
  have four : ({b 0, b 1, b 2, b 3} : Finset ℂ).card = 4 := by
    simp [b.injective.eq_iff]
  apply no_four _ subset four 0 (normSq (b 0))
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp
  · simpa only [sub_zero] using same 1
  · simpa only [sub_zero] using same 2
  · simpa only [sub_zero] using same 3

end Erdos827.ComplementaryPentagons

#print axioms Erdos827.ComplementaryPentagons.complementary_cycle_centers
#print axioms Erdos827.ComplementaryPentagons.no_complementary_five_cycles
