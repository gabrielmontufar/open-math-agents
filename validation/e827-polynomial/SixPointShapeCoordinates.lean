import SixPointCubicLink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Erdos827Shape

/-- Consecutive differences after dividing all six squared coordinates by the first. -/
noncomputable def normalizedGaps (x : Fin 6 → ℝ) (i : Fin 5) : ℝ :=
  x i.succ / x 0 - x (Fin.castSucc i) / x 0

theorem normalizedGaps_pos {x : Fin 6 → ℝ} (hx : StrictMono x) (h0 : 0 < x 0)
    (i : Fin 5) : 0 < normalizedGaps x i := by
  have hi : Fin.castSucc i < i.succ := by
    change i.val < i.val + 1
    exact Nat.lt_succ_self _
  exact sub_pos.mpr (div_lt_div_of_pos_right (hx hi) h0)

/-- Coordinates obtained by adding successive gaps to the first normalized value, one. -/
noncomputable def coordinatesFromGaps (z : Fin 5 → ℝ) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 1
  | 1 => 1 + z 0
  | 2 => 1 + z 0 + z 1
  | 3 => 1 + z 0 + z 1 + z 2
  | 4 => 1 + z 0 + z 1 + z 2 + z 3
  | _ => 1 + z 0 + z 1 + z 2 + z 3 + z 4

theorem coordinatesFromGaps_normalized {x : Fin 6 → ℝ} (h0 : x 0 ≠ 0) (i : Fin 6) :
    coordinatesFromGaps (normalizedGaps x) i = x i / x 0 := by
  fin_cases i <;>
    norm_num [coordinatesFromGaps, normalizedGaps, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, h0] <;>
    field_simp [h0] <;> ring

theorem first_product_as_shape {x : Fin 6 → ℝ} (h0 : x 0 ≠ 0) :
    x 0 * x 1 = (x 0)^2 * coordinatesFromGaps (normalizedGaps x) 1 := by
  rw [coordinatesFromGaps_normalized h0]
  field_simp [h0]

theorem scale_window_of_first_product {x : Fin 6 → ℝ} {lo hi : ℝ}
    (hx : StrictMono x) (h0 : 0 < x 0) (hlo : lo ≤ x 0 * x 1) (hhi : x 0 * x 1 ≤ hi) :
    let y := coordinatesFromGaps (normalizedGaps x) 1
    lo/y ≤ (x 0)^2 ∧ (x 0)^2 ≤ hi/y := by
  dsimp only
  have hy : 0 < coordinatesFromGaps (normalizedGaps x) 1 := by
    rw [coordinatesFromGaps_normalized h0.ne']
    exact div_pos (h0.trans (hx (by decide))) h0
  rw [first_product_as_shape h0.ne'] at hlo hhi
  exact ⟨(div_le_iff₀ hy).2 hlo, (le_div_iff₀ hy).2 hhi⟩

/-- Multiply a cubic evaluated at a rational scale by the cube of its denominator. -/
theorem cubicAt_clear_scale_denominator {a b c d u v : ℝ} (hv : v ≠ 0) :
    v^3 * cubicAt a b c d (u/v) = a*v^3 + b*u*v^2 + c*u^2*v + d*u^3 := by
  unfold cubicAt
  field_simp [hv]

end Erdos827Shape
