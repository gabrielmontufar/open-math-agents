module

public import RectangularHyperbolaRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace RichHyperbola

private theorem three_mul_ge_one {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    1 ≤ a*b*c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc

theorem reciprocalWeight_lt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    reciprocalWeight a < reciprocalWeight b := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₁ : 1 < b := ha.trans_lt hab
  have hb₀ : 0 < b := zero_lt_one.trans hb₁
  have hprod : 1 < a*b := hb₁.trans_le
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hb₀.le)
  have hinv : (a*b)⁻¹ < 1 := by
    simpa only [inv_one] using (inv_lt_inv₀ (mul_pos ha₀ hb₀) zero_lt_one).2 hprod
  have hdiff : reciprocalWeight b - reciprocalWeight a = (b-a)*(1-(a*b)⁻¹) := by
    unfold reciprocalWeight
    field_simp [ha₀.ne', hb₀.ne']
    ring
  apply sub_pos.mp
  rw [hdiff]
  exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)

theorem reciprocalWeight_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    reciprocalWeight a ≤ reciprocalWeight b := by
  rcases lt_or_eq_of_le hab with h | rfl
  · exact (reciprocalWeight_lt ha h).le
  · exact le_rfl

/-- Increasing ordered arguments weakly, with at least one strict increase, increases the score. -/
theorem radiusScore_lt_of_domination {a b c d e f : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (had : a ≤ d) (hbe : b ≤ e) (hcf : c ≤ f)
    (hstrict : a < d ∨ b < e ∨ c < f) :
    radiusScore a b c < radiusScore d e f := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hd₀ : 0 < d := ha₀.trans_le had
  have he₀ : 0 < e := hb₀.trans_le hbe
  have hf₀ : 0 < f := hc₀.trans_le hcf
  have hm := mul_le_mul had hbe hb₀.le hd₀.le
  have hp := mul_le_mul hm hcf hc₀.le (mul_nonneg hd₀.le he₀.le)
  have hW := reciprocalWeight_le (three_mul_ge_one ha hb hc) hp
  have h₁ := reciprocalWeight_le ha had
  have h₂ := reciprocalWeight_le hb hbe
  have h₃ := reciprocalWeight_le hc hcf
  rw [radiusScore_sum ha₀.ne' hb₀.ne' hc₀.ne', radiusScore_sum hd₀.ne' he₀.ne' hf₀.ne']
  rcases hstrict with h | h | h
  · linarith only [reciprocalWeight_lt ha h, h₂, h₃, hW]
  · linarith only [h₁, reciprocalWeight_lt hb h, h₃, hW]
  · linarith only [h₁, h₂, reciprocalWeight_lt hc h, hW]

/-- A tied pair of nested edges has smaller product on the outer edge. -/
private theorem outer_product_lt_of_tie {a b c d p : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hp : 1 ≤ p)
    (htie : radiusScore a d p = radiusScore b c p) : a*d < b*c := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₀ : 0 < b := ha₀.trans hab
  have hc₀ : 0 < c := hb₀.trans hbc
  have hd₀ : 0 < d := hc₀.trans hcd
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  apply lt_of_not_ge
  intro h
  let e := b*c/a
  have hce : c < e := (lt_div_iff₀ ha₀).2 (by
    simpa only [mul_comm c a] using mul_lt_mul_of_pos_right hab hc₀)
  have he : 1 ≤ e := hc.trans hce.le
  have hed : e ≤ d := (div_le_iff₀ ha₀).2 (by simpa only [mul_comm d a] using h)
  have hae : a*e = b*c := by
    dsimp only [e]
    field_simp [ha₀.ne'] <;> ring
  have hbalance :
      reciprocalWeight a + reciprocalWeight e - reciprocalWeight b - reciprocalWeight c =
        (b-a)*(c-a)/a*(1+(b*c)⁻¹) := by
    dsimp only [e]
    simp only [reciprocalWeight, inv_div]
    field_simp [ha₀.ne', hb₀.ne', hc₀.ne'] <;> ring
  have hgap : 0 <
      reciprocalWeight a + reciprocalWeight e - reciprocalWeight b - reciprocalWeight c := by
    rw [hbalance]
    exact mul_pos
      (div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))) ha₀)
      (add_pos zero_lt_one (inv_pos.mpr (mul_pos hb₀ hc₀)))
  have hedge := reciprocalWeight_le he hed
  have hprod := reciprocalWeight_le (three_mul_ge_one ha he hp)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hed ha₀.le) hp₀.le)
  rw [hae] at hprod
  rw [radiusScore_sum ha₀.ne' hd₀.ne' hp₀.ne', radiusScore_sum hb₀.ne' hc₀.ne' hp₀.ne'] at htie
  linarith only [hgap, hedge, hprod, htie]

private theorem score_difference {a b c d p : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hp : p ≠ 0) :
    radiusScore a d p - radiusScore b c p =
      reciprocalWeight a + reciprocalWeight d - reciprocalWeight b - reciprocalWeight c +
        (a*d-b*c)*(p-(p*(a*d)*(b*c))⁻¹) := by
  rw [radiusScore_sum ha hd hp, radiusScore_sum hb hc hp]
  unfold reciprocalWeight
  field_simp [ha, hb, hc, hd, hp] <;> ring

private theorem difference_strictly_decreases {a b c d p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hpq : p < q) (hprod : a*d < b*c) :
    radiusScore a d q - radiusScore b c q < radiusScore a d p - radiusScore b c p := by
  have hq := hp.trans hpq
  have had := mul_pos ha hd
  have hbc := mul_pos hb hc
  have hden := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpq had) hbc
  have hinv := (inv_lt_inv₀ (mul_pos (mul_pos hq had) hbc)
    (mul_pos (mul_pos hp had) hbc)).2 hden
  have harg : p-(p*(a*d)*(b*c))⁻¹ < q-(q*(a*d)*(b*c))⁻¹ := by
    linarith only [hpq, hinv]
  rw [score_difference ha.ne' hb.ne' hc.ne' hd.ne' hq.ne',
    score_difference ha.ne' hb.ne' hc.ne' hd.ne' hp.ne']
  have hscaled := mul_lt_mul_of_neg_left harg (sub_neg.mpr hprod)
  simpa only [add_comm] using add_lt_add_left hscaled
    (reciprocalWeight a + reciprocalWeight d - reciprocalWeight b - reciprocalWeight c)

/-- At a shared vertex where the two scores tie, their ordering reverses as the vertex increases. -/
theorem shared_vertex_crossing {a b c d p q : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (htie : radiusScore a d p = radiusScore b c p) :
    (q < p → radiusScore b c q < radiusScore a d q) ∧
    (p < q → radiusScore a d q < radiusScore b c q) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₀ := ha₀.trans hab
  have hc₀ := hb₀.trans hbc
  have hd₀ := hc₀.trans hcd
  have hprod := outer_product_lt_of_tie ha hab hbc hcd hp htie
  have hzero := sub_eq_zero.mpr htie
  constructor
  · intro hqp
    have hx := difference_strictly_decreases ha₀ hb₀ hc₀ hd₀ (zero_lt_one.trans_le hq) hqp hprod
    rw [hzero] at hx
    exact sub_pos.mp hx
  · intro hpq
    have hx := difference_strictly_decreases ha₀ hb₀ hc₀ hd₀ (zero_lt_one.trans_le hp) hpq hprod
    rw [hzero] at hx
    exact sub_neg.mp hx

end RichHyperbola

#print axioms RichHyperbola.radiusScore_lt_of_domination
#print axioms RichHyperbola.shared_vertex_crossing
