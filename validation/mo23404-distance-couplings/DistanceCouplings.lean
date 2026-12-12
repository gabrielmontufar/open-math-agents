import Mathlib

/-!
# Certified bounds for a missing-coordinate distance

The input d is the known squared contribution to the distance. The finite
transport results apply to any grid, any nonnegative masses, and any potentials.
-/

open scoped BigOperators

noncomputable section

namespace MO23404

variable {I J K : Type*} [Fintype I]

def distance (d : ℝ) (w a u : I → ℝ) : ℝ :=
  Real.sqrt (d + ∑ i, w i * (u i - a i) ^ 2)

private def location (d : ℝ) (w a u : I → ℝ) : EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun
    | none => Real.sqrt d
    | some i => Real.sqrt (w i) * (u i - a i))

private theorem norm_location (d : ℝ) (hd : 0 ≤ d) (w a u : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) : ‖location d w a u‖ = distance d w a u := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_option]
  simp [location, distance, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt, hd, hw]

/-- The distance changes by at most the weighted Euclidean distance
between the two choices of missing coordinates. -/
theorem distance_abs_sub_le (d : ℝ) (hd : 0 ≤ d) (w a u v : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    |distance d w a u - distance d w a v| ≤ distance 0 w 0 (u - v) := by
  have hsub : location d w a u - location d w a v = location 0 w 0 (u - v) := by
    ext i
    cases i <;> simp [location, PiLp.sub_apply, mul_sub] <;> ring
  rw [← norm_location d hd w a u hw, ← norm_location d hd w a v hw,
    ← norm_location 0 (by positivity) w 0 (u - v) hw, ← hsub]
  exact abs_norm_sub_norm_le _ _

/-- A rectangular cell with coordinate radii r has the indicated error
when the expected-distance objective is evaluated at its center. -/
theorem distance_cell_error (d : ℝ) (hd : 0 ≤ d) (w a u v r : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, |u i - v i| ≤ r i) :
    |distance d w a u - distance d w a v| ≤ Real.sqrt (∑ i, w i * (r i) ^ 2) := by
  apply (distance_abs_sub_le d hd w a u v hw).trans
  apply Real.sqrt_le_sqrt
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, zero_add]
  apply Finset.sum_le_sum
  intro i _
  have hnonneg : 0 ≤ r i := (abs_nonneg _).trans (hr i)
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hnonneg).2 (hr i)) (hw i)

variable [Fintype J]

/-- A uniform error persists on taking any finite average of mass one. -/
theorem expected_error (p f g : J → ℝ) (r : ℝ) (hp : ∀ j, 0 ≤ p j)
    (hnorm : ∑ j, p j = 1) (h : ∀ j, |f j - g j| ≤ r) :
    |(∑ j, p j * f j) - ∑ j, p j * g j| ≤ r := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    |∑ j, p j * (f j - g j)| ≤ ∑ j, |p j * (f j - g j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, p j * r := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hp j)]
      exact mul_le_mul_of_nonneg_left (h j) (hp j)
    _ = r := by rw [← Finset.sum_mul, hnorm, one_mul]

section Transport

variable [DecidableEq I] [Fintype K] [DecidableEq K]

def HasMarginals (p : (I → K) → ℝ) (m : I → K → ℝ) : Prop :=
  ∀ i k, (∑ x : I → K, if x i = k then p x else 0) = m i k

theorem expectation_of_potentials (p : (I → K) → ℝ) (m φ : I → K → ℝ)
    (hm : HasMarginals p m) :
    (∑ x : I → K, p x * (∑ i, φ i (x i))) = ∑ i, ∑ k, m i k * φ i k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ x : I → K, p x * φ i (x i)) =
        ∑ x : I → K, ∑ k : K, (if x i = k then p x else 0) * φ i k := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      refine (Finset.sum_eq_single (x i) ?_ ?_).trans ?_
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
      · simp
    _ = ∑ k : K, m i k * φ i k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, hm i k]

/-- Pointwise lower and upper potentials certify bounds on every plan
with the given marginals. -/
theorem transport_dual_bounds (p : (I → K) → ℝ) (m lo hi : I → K → ℝ)
    (cost : (I → K) → ℝ) (hp : ∀ x, 0 ≤ p x) (hm : HasMarginals p m)
    (hlo : ∀ x, (∑ i, lo i (x i)) ≤ cost x) (hhi : ∀ x, cost x ≤ ∑ i, hi i (x i)) :
    (∑ i, ∑ k, m i k * lo i k) ≤ ∑ x, p x * cost x ∧
      (∑ x, p x * cost x) ≤ ∑ i, ∑ k, m i k * hi i k := by
  rw [← expectation_of_potentials p m lo hm, ← expectation_of_potentials p m hi hm]
  exact ⟨Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hlo x) (hp x)),
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hhi x) (hp x))⟩

theorem product_has_marginals (r : I → K → ℝ) (hn : ∀ i, ∑ k, r i k = 1) :
    HasMarginals (fun x => ∏ j, r j (x j)) r := by
  intro i k
  let g (j : I) (l : K) := if j = i then (if l = k then r j l else 0) else r j l
  calc
    (∑ x : I → K, if x i = k then ∏ j, r j (x j) else 0) =
        ∑ x : I → K, ∏ j, g j (x j) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x i = k
      · rw [if_pos hx]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp [g, hx]
        · simp [g, hj]
      · rw [if_neg hx]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [g, hx]
    _ = ∏ j, ∑ l, g j l := (Fintype.prod_sum g).symm
    _ = ∑ l, g i l := by
      apply Finset.prod_eq_single i
      · intro j _ hj
        simpa [g, hj] using hn j
      · simp
    _ = r i k := by simp [g]

/-- Complete a partial plan by distributing the remaining mass according
to the product of the normalized marginal deficits. -/
theorem fill_residual_has_marginals (p : (I → K) → ℝ) (m r : I → K → ℝ) (R : ℝ)
    (hp : HasMarginals p m) (hn : ∀ i, ∑ k, r i k = 1) :
    HasMarginals (fun x => p x + R * ∏ j, r j (x j)) (fun i k => m i k + R * r i k) := by
  intro i k
  have hr := product_has_marginals r hn i k
  calc
    (∑ x : I → K, if x i = k then p x + R * ∏ j, r j (x j) else 0) =
        (∑ x : I → K, if x i = k then p x else 0) +
          R * ∑ x : I → K, if x i = k then ∏ j, r j (x j) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x i = k <;> simp [hx]
    _ = m i k + R * r i k := by rw [hp i k, hr]

end Transport

def lowerEndpoint (a w : ℝ) : ℝ := w * (max (|a| - 1) 0) ^ 2
def upperEndpoint (a w : ℝ) : ℝ := w * (|a| + 1) ^ 2
def coordinateMean (a w : ℝ) : ℝ := w * (a ^ 2 + 1 / 3)

/-- The mean of a squared translated uniform lies below its support midpoint. -/
theorem twiceMean_le_endpoints (a w : ℝ) (hw : 0 ≤ w) :
    2 * coordinateMean a w ≤ lowerEndpoint a w + upperEndpoint a w := by
  unfold coordinateMean lowerEndpoint upperEndpoint
  rw [← mul_add, ← mul_assoc, mul_comm 2 w, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  have ha := abs_nonneg a
  have hs := sq_abs a
  by_cases h : |a| ≤ 1
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
    nlinarith

/-- With all coordinate means at or below their support midpoints,
the upper mean condition follows from the lower mean condition. -/
theorem lower_mean_condition_suffices (l b m : I → ℝ)
    (hm : ∀ i, 2 * m i ≤ l i + b i)
    (hwidth : ∀ i, b i - l i ≤ (∑ j, m j) - ∑ j, l j) (i : I) :
    ∑ j, m j ≤ (∑ j, b j) - (b i - l i) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith [hwidth i]

/-- If the sum is fixed and each coordinate can approach its essential
upper endpoint, that endpoint imposes a lower bound on the fixed sum. -/
theorem support_width_necessary {Ω : Type*} (Y : Ω → I → ℝ) (l b : I → ℝ) (c : ℝ)
    (hfloor : ∀ x i, l i ≤ Y x i) (hsum : ∀ x, (∑ i, Y x i) = c)
    (hnear : ∀ i (ε : ℝ), 0 < ε → ∃ x, b i - ε < Y x i) (i : I) :
    b i - l i ≤ c - ∑ j, l j := by
  apply le_of_not_gt
  intro h
  have hx := hnear i ((b i - l i - (c - ∑ j, l j)) / 2) (by linarith)
  obtain ⟨x, hx⟩ := hx
  have hsingle : Y x i - l i ≤ ∑ j, (Y x j - l j) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hfloor x j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, hsum x] at hsingle
  linarith

/-- A quantitative gap below the tangent line to the square root.
The squared deviation controls the loss whenever the input is bounded. -/
theorem sqrt_tangent_gap (z μ B : ℝ) (hz : 0 ≤ z) (hμ : 0 < μ) (hB : z ≤ B) :
    Real.sqrt z + (z - μ) ^ 2 / (2 * Real.sqrt μ * (Real.sqrt B + Real.sqrt μ) ^ 2) ≤
      Real.sqrt μ + (z - μ) / (2 * Real.sqrt μ) := by
  let t := Real.sqrt z
  let r := Real.sqrt μ
  let q := Real.sqrt B
  change t + (z - μ) ^ 2 / (2 * r * (q + r) ^ 2) ≤ r + (z - μ) / (2 * r)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hr : 0 < r := Real.sqrt_pos.2 hμ
  have htq : t ≤ q := Real.sqrt_le_sqrt hB
  have ht2 : t ^ 2 = z := Real.sq_sqrt hz
  have hr2 : r ^ 2 = μ := Real.sq_sqrt hμ.le
  have hsq : (t + r) ^ 2 ≤ (q + r) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
  have hfactor : z - μ = (t - r) * (t + r) := by nlinarith
  have hden : 0 < 2 * r * (q + r) ^ 2 := by
    have : 0 < q + r := by linarith
    positivity
  have htangent : t + (t - r) ^ 2 / (2 * r) = r + (z - μ) / (2 * r) := by
    field_simp [hr.ne']
    nlinarith
  rw [← htangent]
  apply add_le_add le_rfl
  apply (div_le_iff₀ hden).2
  calc
    (z - μ) ^ 2 = (t - r) ^ 2 * (t + r) ^ 2 := by rw [hfactor, mul_pow]
    _ ≤ (t - r) ^ 2 * (q + r) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (t - r) ^ 2 / (2 * r) * (2 * r * (q + r) ^ 2) := by
      field_simp [hr.ne'] <;> ring

open MeasureTheory in
/-- The continuous error is controlled by the mean squared quantization
error, without any independence hypothesis. -/
theorem integral_distance_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℝ) (hd : 0 ≤ d)
    (w a : I → ℝ) (u v : Ω → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : Integrable (fun x => distance d w a (u x)) P)
    (hv : Integrable (fun x => distance d w a (v x)) P)
    (hq : Integrable (fun x => ∑ i, w i * (u x i - v x i) ^ 2) P)
    (hr : Integrable (fun x => distance 0 w 0 (u x - v x)) P) :
    |(∫ x, distance d w a (u x) ∂P) - ∫ x, distance d w a (v x) ∂P| ≤
      Real.sqrt (∫ x, ∑ i, w i * (u x i - v x i) ^ 2 ∂P) := by
  let q (x : Ω) := ∑ i, w i * (u x i - v x i) ^ 2
  have hqnon (x : Ω) : 0 ≤ q x := Finset.sum_nonneg
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have heq (x : Ω) : distance 0 w 0 (u x - v x) = Real.sqrt (q x) := by
    simp [distance, q]
  have hroot : Integrable (Real.sqrt ∘ q) P :=
    hr.congr (Filter.Eventually.of_forall heq)
  have hpoint (x : Ω) : |distance d w a (u x) - distance d w a (v x)| ≤ Real.sqrt (q x) :=
    (distance_abs_sub_le d hd w a (u x) (v x) hw).trans_eq (heq x)
  calc
    |(∫ x, distance d w a (u x) ∂P) - ∫ x, distance d w a (v x) ∂P| =
        |∫ x, distance d w a (u x) - distance d w a (v x) ∂P| := by rw [integral_sub hu hv]
    _ ≤ ∫ x, |distance d w a (u x) - distance d w a (v x)| ∂P :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, Real.sqrt (q x) ∂P :=
      integral_mono_ae (hu.sub hv).abs hroot (Filter.Eventually.of_forall hpoint)
    _ ≤ Real.sqrt (∫ x, q x ∂P) :=
      Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn
        isClosed_Ici (Filter.Eventually.of_forall hqnon) hq hroot

open MeasureTheory in
/-- A uniform interval of radius r has centered second moment r²/3. -/
theorem centered_interval_second_moment (c r : ℝ) (hr : 0 < r) :
    (∫ x in (c - r)..(c + r), (x - c) ^ 2) / (2 * r) = r ^ 2 / 3 := by
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ => (y - c) ^ 3 / 3) ((x - c) ^ 2) x := by
    convert (((hasDerivAt_id x).sub_const c).pow 3).div_const 3 using 1 <;> ring
  have hint : IntervalIntegrable (fun x : ℝ => (x - c) ^ 2) volume (c - r) (c + r) :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) hint]
  field_simp [hr.ne'] <;> ring

#print axioms distance_abs_sub_le
#print axioms distance_cell_error
#print axioms expected_error
#print axioms expectation_of_potentials
#print axioms transport_dual_bounds
#print axioms product_has_marginals
#print axioms fill_residual_has_marginals
#print axioms twiceMean_le_endpoints
#print axioms lower_mean_condition_suffices
#print axioms support_width_necessary
#print axioms sqrt_tangent_gap
#print axioms integral_distance_error
#print axioms centered_interval_second_moment

end MO23404
