import RectangularHyperbolaCertificateBridge
import SixPointApex
import SixPointCandidates
import SixPointPairWeightFacts
import SixPointWeightSoundness
import Mathlib.Tactic.Positivity

namespace RichHyperbola

def sixIndexPair (i : ℕ) : ℕ × ℕ :=
  ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)][i]?).getD (0, 0)

noncomputable def sixPairWeightValues (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  pairLogWeight (x (sixIndexPair i).1 * x (sixIndexPair i).2)

theorem six_product_one_le {x : ℕ → ℝ} (hone : ∀ i < 6, 1 ≤ x i)
    {a b : ℕ} (ha : a < 6) (hb : b < 6) : 1 ≤ x a * x b :=
  one_le_mul_of_one_le_of_one_le (hone a ha) (hone b hb)

theorem codedScore_pos_at_six {x : ℕ → ℝ} (hone : ∀ i < 6, 1 ≤ x i)
    {a b s : ℕ} (ha : a < 6) (hb : b < 6) (hs : s < 6) :
    0 < codedScore x (sortCode s a b) := by
  have a0 : 0 < x a := zero_lt_one.trans_le (hone a ha)
  have b0 : 0 < x b := zero_lt_one.trans_le (hone b hb)
  have s0 : 0 < x s := zero_lt_one.trans_le (hone s hs)
  rw [codedScore_at_apex x (ha.trans (by decide)) (hb.trans (by decide)) (hs.trans (by decide))]
  unfold radiusScore
  positivity

theorem log_codedScore_at_six {x : ℕ → ℝ} (hone : ∀ i < 6, 1 ≤ x i)
    {a b s : ℕ} (ha : a < 6) (hb : b < 6) (hs : s < 6) :
    Real.log (codedScore x (sortCode s a b)) =
      pairLogWeight (x a*x b) + pairLogWeight (x a*x s) + pairLogWeight (x b*x s) := by
  rw [codedScore_at_apex x (ha.trans (by decide)) (hb.trans (by decide)) (hs.trans (by decide))]
  exact log_radiusScore_pair_sum (zero_lt_one.trans_le (hone a ha))
    (zero_lt_one.trans_le (hone b hb)) (zero_lt_one.trans_le (hone s hs))

theorem log_product_order_of_coded_tie {x : ℕ → ℝ}
    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {a b c d s : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 6) (hs : s < 6)
    (tied : EqualAt (codedScore x) a b c d s) :
    Real.log (x a*x d) < Real.log (x b*x c) := by
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have below_seven {i : ℕ} (h : i < 6) : i < 7 := h.trans (by decide)
  have h : radiusScore (x a) (x d) (x s) = radiusScore (x b) (x c) (x s) := by
    simpa only [EqualAt, codedScore_at_apex x (below_seven ha) (below_seven hd) (below_seven hs),
      codedScore_at_apex x (below_seven hb) (below_seven hc) (below_seven hs)] using tied
  have order := outer_product_lt_of_tie (hone a ha) (increasing hab hb) (increasing hbc hc)
    (increasing hcd hd) (hone s hs) h
  exact Real.log_lt_log (zero_lt_one.trans_le (six_product_one_le hone ha hd)) order

end RichHyperbola
