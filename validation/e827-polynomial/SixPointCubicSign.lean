import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos827Shape

noncomputable def cubicAt (a b c d t : ℝ) : ℝ :=
  a + b*t + c*t^2 + d*t^3

private theorem cubic_scaled_drop {a b c d u v : ℝ} (ha : 0 < a)
    (hd : d < 0) (hbc : 0 ≤ c → 0 ≤ b) (hu : 0 < u) (huv : u < v) :
    ∃ k : ℕ, 0 < v^k * cubicAt a b c d u - u^k * cubicAt a b c d v := by
  have hv := hu.trans huv
  have hgap : 0 < v-u := sub_pos.mpr huv
  have h2 : 0 < v^2-u^2 := by
    nlinarith only [mul_pos hgap (add_pos hv hu)]
  have h3 : 0 < v^3-u^3 := by
    have h : 0 < v^2+v*u+u^2 := by positivity
    nlinarith only [mul_pos hgap h]
  have huv0 : 0 ≤ u*v := mul_nonneg hu.le hv.le
  have hsq : 0 ≤ u^2*v^2 := mul_nonneg (sq_nonneg u) (sq_nonneg v)
  by_cases hc : 0 ≤ c
  · have hb := hbc hc
    have hB := mul_nonneg (mul_nonneg hb huv0) h2.le
    have hC := mul_nonneg (mul_nonneg hc hsq) hgap.le
    refine ⟨3, ?_⟩
    calc
      0 < a*(v^3-u^3) + b*(u*v)*(v^2-u^2) + c*(u^2*v^2)*(v-u) := by
        linarith only [mul_pos ha h3, hB, hC]
      _ = _ := by unfold cubicAt; ring
  · by_cases hb : 0 ≤ b
    · have hB := mul_nonneg (mul_nonneg hb huv0) hgap.le
      have hD := mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hd.le hsq) (sub_nonpos.mpr huv.le)
      refine ⟨2, ?_⟩
      calc
        0 < a*(v^2-u^2) + b*(u*v)*(v-u) + d*(u^2*v^2)*(u-v) := by
          linarith only [mul_pos ha h2, hB, hD]
        _ = _ := by unfold cubicAt; ring
    · have hC := mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) huv0) (sub_nonpos.mpr huv.le)
      have hD := mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hd.le huv0) (sub_nonpos.mpr h2.le)
      refine ⟨1, ?_⟩
      calc
        0 < a*(v-u) + c*(u*v)*(u-v) + d*(u*v)*(u^2-v^2) := by
          linarith only [mul_pos ha hgap, hC, hD]
        _ = _ := by unfold cubicAt; ring

/-- The cubic has fixed strict signs on either side of a positive root. -/
theorem cubic_sign_across_positive_root {a b c d r : ℝ} (ha : 0 < a)
    (hd : d < 0) (hbc : 0 ≤ c → 0 ≤ b) (hr : 0 < r)
    (root : cubicAt a b c d r = 0) :
    (∀ t : ℝ, 0 < t → t < r → 0 < cubicAt a b c d t) ∧
      ∀ t : ℝ, r < t → cubicAt a b c d t < 0 := by
  constructor
  · intro t ht htr
    obtain ⟨k, hk⟩ := cubic_scaled_drop ha hd hbc ht htr
    rw [root, mul_zero, sub_zero] at hk
    exact pos_of_mul_pos_right hk (pow_nonneg hr.le _)
  · intro t hrt
    obtain ⟨k, hk⟩ := cubic_scaled_drop ha hd hbc hr hrt
    rw [root, mul_zero, zero_sub] at hk
    by_contra! nonnegative
    exact (not_lt_of_ge (mul_nonneg (pow_nonneg hr.le _) nonnegative)) (neg_pos.mp hk)

end Erdos827Shape
