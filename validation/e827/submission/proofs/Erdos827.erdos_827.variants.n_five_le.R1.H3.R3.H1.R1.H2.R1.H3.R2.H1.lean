import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The rich rectangular conic case -/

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
    field_simp [ha₀.ne']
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

namespace RichHyperbola

structure Edge where
  src : Nat
  dst : Nat
  strict : Bool
  deriving DecidableEq, Repr

structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def fiveSets : List Five := [
  ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 3, 5⟩, ⟨0, 1, 2, 3, 6⟩, ⟨0, 1, 2, 4, 5⟩,
  ⟨0, 1, 2, 4, 6⟩, ⟨0, 1, 2, 5, 6⟩, ⟨0, 1, 3, 4, 5⟩, ⟨0, 1, 3, 4, 6⟩,
  ⟨0, 1, 3, 5, 6⟩, ⟨0, 1, 4, 5, 6⟩, ⟨0, 2, 3, 4, 5⟩, ⟨0, 2, 3, 4, 6⟩,
  ⟨0, 2, 3, 5, 6⟩, ⟨0, 2, 4, 5, 6⟩, ⟨0, 3, 4, 5, 6⟩, ⟨1, 2, 3, 4, 5⟩,
  ⟨1, 2, 3, 4, 6⟩, ⟨1, 2, 3, 5, 6⟩, ⟨1, 2, 4, 5, 6⟩, ⟨1, 3, 4, 5, 6⟩,
  ⟨2, 3, 4, 5, 6⟩]

def code (a b c : Nat) : Nat := 49 * a + 7 * b + c

def sortCode (a b c : Nat) : Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  code lo (a + b + c - lo - hi) hi

def dominates (a b : Nat) : Bool :=
  decide (a / 49 < a / 7 % 7 ∧ a / 7 % 7 < a % 7 ∧
    b / 49 < b / 7 % 7 ∧ b / 7 % 7 < b % 7 ∧
    a / 49 ≤ b / 49 ∧ a / 7 % 7 ≤ b / 7 % 7 ∧ a % 7 ≤ b % 7 ∧ a ≠ b)

def tie (apex a b c d : Nat) : List Edge :=
  let extreme i := sortCode i a d
  let middle i := sortCode i b c
  [⟨extreme apex, middle apex, false⟩, ⟨middle apex, extreme apex, false⟩] ++
  (List.range 7).filterMap fun i =>
    if i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = apex then none
    else if i < apex then some ⟨middle i, extreme i, true⟩
    else some ⟨extreme i, middle i, true⟩

def alternatives (s : Five) : List Edge × List Edge × List Edge × List Edge × List Edge :=
  (tie s.a s.b s.c s.d s.e, tie s.b s.a s.c s.d s.e, tie s.c s.a s.b s.d s.e,
   tie s.d s.a s.b s.c s.e, tie s.e s.a s.b s.c s.d)

inductive Certificate where
  | clash (start : Nat) (path : List Edge)
  | fork (index : Nat) (a b c d e : Certificate)

def allowed (dominance : Nat → Nat → Bool) (extra : List Edge) (e : Edge) : Bool :=
  (e.strict && dominance e.src e.dst) || extra.any (fun other => decide (other = e))

def trace (dominance : Nat → Nat → Bool) (extra : List Edge) (start : Nat) :
    List Edge → Option (Nat × Bool)
  | [] => some (start, false)
  | e :: rest =>
      if e.src = start then
        if allowed dominance extra e then
          (trace dominance extra e.dst rest).map fun (dst, strict) => (dst, e.strict || strict)
        else none
      else none

def validate (dominance : Nat → Nat → Bool) (cert : Certificate) (extra : List Edge := []) : Bool :=
  match cert with
  | .clash start path => trace dominance extra start path == some (start, true)
  | .fork index a b c d e =>
    match fiveSets[index]? with
    | none => false
    | some s =>
      let (as, bs, cs, ds, es) := alternatives s
      validate dominance a (as ++ extra) && validate dominance b (bs ++ extra) &&
      validate dominance c (cs ++ extra) && validate dominance d (ds ++ extra) &&
      validate dominance e (es ++ extra)

def link {α : Type} (lt : α → α → Prop) (strict : Bool) (x y : α) : Prop :=
  if strict then lt x y else x = y

def holds {α : Type} (lt : α → α → Prop) (v : Nat → α) (e : Edge) : Prop :=
  link lt e.strict (v e.src) (v e.dst)

def follows {α : Type} (lt : α → α → Prop) (v : Nat → α) (es : List Edge) : Prop :=
  ∀ e ∈ es, holds lt v e

def someTie {α : Type} (lt : α → α → Prop) (v : Nat → α) (s : Five) : Prop :=
  let (as, bs, cs, ds, es) := alternatives s
  follows lt v as ∨ follows lt v bs ∨ follows lt v cs ∨ follows lt v ds ∨ follows lt v es

def obeys {α : Type} (lt : α → α → Prop) (v : Nat → α) (dominance : Nat → Nat → Bool) : Prop :=
  ∀ a b, dominance a b = true → lt (v a) (v b)

theorem link_trans {α : Type} {lt : α → α → Prop}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) {x y z : α} {a b : Bool}
    (ha : link lt a x y) (hb : link lt b y z) : link lt (a || b) x z := by
  cases a <;> cases b <;> simp [link] at ha hb ⊢
  · exact ha.trans hb
  · exact ha.symm ▸ hb
  · exact hb ▸ ha
  · exact trans ha hb

theorem allowed_sound {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {dominance : Nat → Nat → Bool} {extra : List Edge} {e : Edge}
    (hdom : obeys lt v dominance) (hfacts : follows lt v extra)
    (he : allowed dominance extra e = true) : holds lt v e := by
  simp only [allowed, Bool.or_eq_true, Bool.and_eq_true] at he
  rcases he with ⟨hstrict, hcomp⟩ | hmem
  · simpa [holds, link, hstrict] using hdom e.src e.dst hcomp
  · obtain ⟨other, hother, heq⟩ := List.any_eq_true.mp hmem
    have heq' : other = e := of_decide_eq_true heq
    exact heq' ▸ hfacts other hother

theorem trace_sound {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {dominance : Nat → Nat → Bool} {extra : List Edge}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hdom : obeys lt v dominance) (hfacts : follows lt v extra)
    {path : List Edge} {start dst : Nat} {strict : Bool}
    (ht : trace dominance extra start path = some (dst, strict)) : link lt strict (v start) (v dst) := by
  induction path generalizing start dst strict with
  | nil =>
    simp [trace] at ht
    rcases ht with ⟨rfl, rfl⟩
    rfl
  | cons e es ih =>
    by_cases hsrc : e.src = start
    · by_cases he : allowed dominance extra e = true
      · cases htail : trace dominance extra e.dst es with
        | none => simp [trace, hsrc, he, htail] at ht
        | some pair =>
          rcases pair with ⟨last, flag⟩
          have hfirst : link lt e.strict (v start) (v e.dst) := by
            rw [← hsrc]
            exact allowed_sound hdom hfacts he
          have hrest := ih htail
          simp [trace, hsrc, he, htail] at ht
          rcases ht with ⟨rfl, rfl⟩
          exact link_trans (lt := lt) trans hfirst hrest
      · simp [trace, hsrc, he] at ht
    · simp [trace, hsrc] at ht

theorem follows_append {α : Type} {lt : α → α → Prop} {v : Nat → α} {a b : List Edge}
    (ha : follows lt v a) (hb : follows lt v b) : follows lt v (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem validate_sound {α : Type} {lt : α → α → Prop} {v : Nat → α}
    {dominance : Nat → Nat → Bool}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominance) (hgroups : ∀ s ∈ fiveSets, someTie lt v s)
    {cert : Certificate} {extra : List Edge} (h : validate dominance cert extra = true)
    (hfact : follows lt v extra) : False := by
  induction cert generalizing extra with
  | clash start path =>
    have hclash : trace dominance extra start path = some (start, true) := by
      simpa [validate] using h
    exact irrefl _ (trace_sound (lt := lt) (v := v) trans hdom hfact hclash)
  | fork index a b c d e iha ihb ihc ihd ihe =>
    cases hs : fiveSets[index]? with
    | none => simp [validate, hs] at h
    | some s =>
      have ht := hgroups s (List.mem_of_getElem? hs)
      simp [validate, hs, alternatives, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩
      rcases ht with ha' | hb' | hc' | hd' | he'
      · exact iha ha (follows_append ha' hfact)
      · exact ihb hb (follows_append hb' hfact)
      · exact ihc hc (follows_append hc' hfact)
      · exact ihd hd (follows_append hd' hfact)
      · exact ihe he (follows_append he' hfact)

def triplesOf (s : Five) : List Nat :=
  [code s.a s.b s.c, code s.a s.b s.d, code s.a s.b s.e, code s.a s.c s.d, code s.a s.c s.e,
   code s.a s.d s.e, code s.b s.c s.d, code s.b s.c s.e, code s.b s.d s.e, code s.c s.d s.e]

def matchesTie (a b p q r s t : Nat) : Bool :=
  let x := sortCode p q t
  let y := sortCode p r s
  decide ((a = x ∧ b = y) ∨ (a = y ∧ b = x))

def pairCovered (s : Five) (a b : Nat) : Bool :=
  decide (a = b) || (dominates a b || (dominates b a ||
    (matchesTie a b s.a s.b s.c s.d s.e || (matchesTie a b s.b s.a s.c s.d s.e ||
     (matchesTie a b s.c s.a s.b s.d s.e || (matchesTie a b s.d s.a s.b s.c s.e ||
      matchesTie a b s.e s.a s.b s.c s.d))))))

theorem pairs_covered :
    (fiveSets.all fun s => (triplesOf s).all fun a => (triplesOf s).all (pairCovered s a)) = true := by
  simp only [fiveSets, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- A tie at an apex implies the comparisons listed by `tie` at the other apexes. -/
def crossing {α : Type} (lt : α → α → Prop) (v : Nat → α) : Prop :=
  ∀ s ∈ fiveSets,
    let H := fun p a b c d => v (sortCode p a d) = v (sortCode p b c) → follows lt v (tie p a b c d)
    H s.a s.b s.c s.d s.e ∧ H s.b s.a s.c s.d s.e ∧ H s.c s.a s.b s.d s.e ∧
      H s.d s.a s.b s.c s.e ∧ H s.e s.a s.b s.c s.d

theorem matched_values {α : Type} {v : Nat → α} {u w p a b c d : Nat}
    (h : matchesTie u w p a b c d = true) (heq : v u = v w) :
    v (sortCode p a d) = v (sortCode p b c) := by
  simp [matchesTie] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact heq
  · exact heq.symm

def Rainbow {α : Type} (v : Nat → α) (s : Five) : Prop :=
  ∀ u ∈ triplesOf s, ∀ w ∈ triplesOf s, v u = v w → u = w

theorem non_rainbow_has_tie {α : Type} {lt : α → α → Prop} {v : Nat → α} {s : Five}
    (irrefl : ∀ x, ¬lt x x) (hdom : obeys lt v dominates) (hcross : crossing lt v)
    (hs : s ∈ fiveSets) (hnot : ¬ Rainbow v s) : someTie lt v s := by
  classical
  obtain ⟨u, hU⟩ := Classical.not_forall.mp hnot
  have hu : u ∈ triplesOf s := Classical.byContradiction fun h => hU fun hu => False.elim (h hu)
  obtain ⟨w, hW⟩ := Classical.not_forall.mp (fun h => hU fun _ => h)
  have hw : w ∈ triplesOf s := Classical.byContradiction fun h => hW fun hw => False.elim (h hw)
  have heq : v u = v w := Classical.byContradiction fun h => hW fun _ huw => False.elim (h huw)
  have hne : u ≠ w := fun h => hW fun _ _ => h
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pairs_covered s hs) u hu) w hw
  simp only [pairCovered, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hcross s hs
  rcases hp with h | h | h | h | h | h | h | h
  · exact (hne h).elim
  · have hu_lt_w := hdom u w h
    rw [heq] at hu_lt_w
    exact (irrefl _ hu_lt_w).elim
  · have hw_lt_u := hdom w u h
    rw [heq] at hw_lt_u
    exact (irrefl _ hw_lt_u).elim
  · exact Or.inl (h₀ (matched_values h heq))
  · exact Or.inr (Or.inl (h₁ (matched_values h heq)))
  · exact Or.inr (Or.inr (Or.inl (h₂ (matched_values h heq))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h₃ (matched_values h heq)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h₄ (matched_values h heq)))))

theorem seven_points {α : Type} {lt : α → α → Prop} {v : Nat → α} {cert : Certificate}
    (checked : validate dominates cert = true)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominates) (hcross : crossing lt v) : ∃ s ∈ fiveSets, Rainbow v s := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hgroups : ∀ s ∈ fiveSets, someTie lt v s := by
    intro s hs
    exact non_rainbow_has_tie irrefl hdom hcross hs fun hr => hnot ⟨s, hs, hr⟩
  have hnil : follows lt v [] := by
    intro e he
    exact (List.not_mem_nil he).elim
  exact validate_sound (lt := lt) (v := v) trans irrefl hdom hgroups checked hnil

end RichHyperbola

-- Generated by make_hyperbola_certificate.py.



namespace RichHyperbola

def certificate : Certificate :=
  (.fork 0
    (.fork 1
      (.clash 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 11, false⟩])
      (.fork 2
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 11, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 27, true⟩, ⟨27, 66, false⟩, ⟨66, 12, false⟩])
        (.fork 10
          (.fork 3
            (.fork 4
              (.clash 12 [⟨12, 13, true⟩, ⟨13, 18, false⟩, ⟨18, 12, false⟩])
              (.fork 5
                (.clash 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 13, false⟩, ⟨13, 67, false⟩])
                (.clash 19 [⟨19, 68, true⟩, ⟨68, 13, false⟩, ⟨13, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
                (.fork 13
                  (.clash 26 [⟨26, 33, true⟩, ⟨33, 20, false⟩, ⟨20, 68, false⟩, ⟨68, 26, true⟩])
                  (.clash 13 [⟨13, 20, true⟩, ⟨20, 34, true⟩, ⟨34, 82, true⟩, ⟨82, 13, true⟩])
                  (.clash 13 [⟨13, 20, true⟩, ⟨20, 68, false⟩, ⟨68, 13, true⟩])
                  (.clash 75 [⟨75, 123, true⟩, ⟨123, 27, true⟩, ⟨27, 75, true⟩])
                  (.clash 12 [⟨12, 13, true⟩, ⟨13, 67, false⟩, ⟨67, 12, true⟩]))
                (.clash 26 [⟨26, 27, true⟩, ⟨27, 41, true⟩, ⟨41, 68, false⟩, ⟨68, 26, true⟩])
                (.clash 27 [⟨27, 34, true⟩, ⟨34, 41, true⟩, ⟨41, 69, false⟩, ⟨69, 27, false⟩]))
              (.clash 19 [⟨19, 20, true⟩, ⟨20, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
              (.clash 19 [⟨19, 20, true⟩, ⟨20, 34, true⟩, ⟨34, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
              (.clash 27 [⟨27, 34, true⟩, ⟨34, 69, false⟩, ⟨69, 27, false⟩]))
            (.clash 66 [⟨66, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 66, false⟩])
            (.clash 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
            (.clash 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
            (.clash 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 26, true⟩]))
          (.clash 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 123, true⟩, ⟨123, 19, false⟩])
          (.clash 26 [⟨26, 33, true⟩, ⟨33, 123, true⟩, ⟨123, 26, false⟩])
          (.clash 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.clash 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩])))
      (.fork 6
        (.fork 10
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, false⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, true⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 12, true⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 12, true⟩])
          (.clash 11 [⟨11, 12, true⟩, ⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 11, true⟩]))
        (.clash 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.clash 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.clash 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.clash 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩]))
      (.fork 3
        (.fork 6
          (.clash 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 74, true⟩, ⟨74, 12, false⟩])
          (.clash 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 19, true⟩])
          (.clash 19 [⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 19, true⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 18, true⟩, ⟨18, 12, false⟩]))
        (.clash 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 12, false⟩])
        (.clash 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 19, false⟩])
        (.clash 33 [⟨33, 67, true⟩, ⟨67, 33, false⟩])
        (.clash 25 [⟨25, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 25, true⟩]))
      (.fork 2
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 11, false⟩])
        (.fork 10
          (.fork 11
            (.clash 19 [⟨19, 20, true⟩, ⟨20, 25, false⟩, ⟨25, 19, false⟩])
            (.clash 19 [⟨19, 26, true⟩, ⟨26, 68, false⟩, ⟨68, 74, true⟩, ⟨74, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
            (.clash 27 [⟨27, 34, true⟩, ⟨34, 123, true⟩, ⟨123, 27, false⟩])
            (.clash 34 [⟨34, 123, true⟩, ⟨123, 34, false⟩])
            (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 11, true⟩]))
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 74, true⟩, ⟨74, 12, true⟩])
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 12, true⟩])
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 12, true⟩])
          (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 11, true⟩]))
        (.fork 6
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 25, true⟩, ⟨25, 12, false⟩])
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 34, true⟩, ⟨34, 74, true⟩, ⟨74, 12, false⟩])
          (.clash 19 [⟨19, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 19, true⟩])
          (.clash 19 [⟨19, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 19, true⟩])
          (.clash 18 [⟨18, 19, true⟩, ⟨19, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 18, true⟩]))
        (.clash 25 [⟨25, 26, true⟩, ⟨26, 34, true⟩, ⟨34, 67, true⟩, ⟨67, 25, true⟩])
        (.clash 27 [⟨27, 69, true⟩, ⟨69, 27, false⟩])))
    (.fork 1
      (.clash 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, false⟩])
      (.clash 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, false⟩])
      (.clash 11 [⟨11, 12, true⟩, ⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 11, false⟩])
      (.clash 11 [⟨11, 12, true⟩, ⟨12, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 11, false⟩])
      (.fork 2
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, false⟩])
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 11, false⟩])
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 11, false⟩])
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 27, true⟩, ⟨27, 66, false⟩, ⟨66, 11, false⟩])
        (.clash 27 [⟨27, 69, true⟩, ⟨69, 27, false⟩])))
    (.fork 1
      (.fork 10
        (.fork 15
          (.clash 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
          (.clash 17 [⟨17, 18, true⟩, ⟨18, 12, true⟩, ⟨12, 17, false⟩])
          (.clash 82 [⟨82, 123, true⟩, ⟨123, 82, false⟩])
          (.clash 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 11, true⟩]))
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 74, true⟩, ⟨74, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 66, false⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
      (.fork 2
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 27, true⟩, ⟨27, 66, false⟩, ⟨66, 12, false⟩])
        (.fork 10
          (.fork 3
            (.fork 4
              (.clash 12 [⟨12, 13, true⟩, ⟨13, 18, false⟩, ⟨18, 12, false⟩])
              (.fork 5
                (.clash 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 13, false⟩, ⟨13, 67, false⟩])
                (.clash 19 [⟨19, 68, true⟩, ⟨68, 13, false⟩, ⟨13, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
                (.fork 13
                  (.clash 26 [⟨26, 33, true⟩, ⟨33, 20, false⟩, ⟨20, 68, false⟩, ⟨68, 26, true⟩])
                  (.clash 13 [⟨13, 20, true⟩, ⟨20, 34, true⟩, ⟨34, 82, true⟩, ⟨82, 13, true⟩])
                  (.clash 13 [⟨13, 20, true⟩, ⟨20, 68, false⟩, ⟨68, 13, true⟩])
                  (.clash 75 [⟨75, 123, true⟩, ⟨123, 27, true⟩, ⟨27, 75, true⟩])
                  (.clash 12 [⟨12, 13, true⟩, ⟨13, 67, false⟩, ⟨67, 12, true⟩]))
                (.clash 26 [⟨26, 27, true⟩, ⟨27, 41, true⟩, ⟨41, 68, false⟩, ⟨68, 26, true⟩])
                (.clash 27 [⟨27, 34, true⟩, ⟨34, 41, true⟩, ⟨41, 69, false⟩, ⟨69, 27, false⟩]))
              (.clash 19 [⟨19, 20, true⟩, ⟨20, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
              (.clash 19 [⟨19, 20, true⟩, ⟨20, 34, true⟩, ⟨34, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
              (.clash 27 [⟨27, 34, true⟩, ⟨34, 69, false⟩, ⟨69, 27, false⟩]))
            (.clash 18 [⟨18, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
            (.clash 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
            (.clash 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 19, false⟩])
            (.clash 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 26, true⟩]))
          (.clash 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
          (.clash 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
          (.clash 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.clash 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩])))
      (.clash 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, false⟩])
      (.clash 18 [⟨18, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 18, false⟩])
      (.fork 2
        (.fork 3
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 18, true⟩, ⟨18, 12, false⟩])
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 67, true⟩, ⟨67, 12, false⟩])
          (.fork 10
            (.clash 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
            (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 74, true⟩, ⟨74, 12, true⟩])
            (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 67, true⟩, ⟨67, 12, true⟩])
            (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 12, true⟩])
            (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
          (.clash 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, true⟩])
          (.clash 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 26, false⟩]))
        (.fork 3
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 18, false⟩, ⟨18, 12, false⟩])
          (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 12, false⟩])
          (.fork 10
            (.clash 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
            (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 74, true⟩, ⟨74, 12, true⟩])
            (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 12, true⟩])
            (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 12, true⟩])
            (.clash 11 [⟨11, 12, true⟩, ⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 11, true⟩]))
          (.clash 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, true⟩])
          (.clash 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 26, false⟩]))
        (.clash 18 [⟨18, 19, true⟩, ⟨19, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 18, false⟩])
        (.clash 18 [⟨18, 19, true⟩, ⟨19, 27, true⟩, ⟨27, 66, false⟩, ⟨66, 18, false⟩])
        (.clash 27 [⟨27, 69, true⟩, ⟨69, 27, false⟩])))
    (.fork 1
      (.fork 10
        (.fork 6
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, false⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 68, true⟩, ⟨68, 74, true⟩, ⟨74, 12, false⟩])
          (.clash 26 [⟨26, 33, true⟩, ⟨33, 68, true⟩, ⟨68, 74, true⟩, ⟨74, 26, false⟩])
          (.clash 33 [⟨33, 68, true⟩, ⟨68, 74, true⟩, ⟨74, 33, false⟩])
          (.clash 18 [⟨18, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 66, false⟩, ⟨66, 18, true⟩]))
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 74, true⟩, ⟨74, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 66, false⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
      (.fork 2
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 27, true⟩, ⟨27, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 26 [⟨26, 33, true⟩, ⟨33, 68, true⟩, ⟨68, 26, true⟩]))
      (.fork 6
        (.clash 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 25, false⟩, ⟨25, 12, false⟩])
        (.clash 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.clash 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.clash 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.clash 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩]))
      (.clash 25 [⟨25, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 25, false⟩])
      (.clash 26 [⟨26, 33, true⟩, ⟨33, 68, true⟩, ⟨68, 26, false⟩]))
    (.fork 1
      (.fork 10
        (.fork 15
          (.clash 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
          (.clash 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
          (.clash 17 [⟨17, 18, true⟩, ⟨18, 12, true⟩, ⟨12, 17, false⟩])
          (.clash 82 [⟨82, 123, true⟩, ⟨123, 82, false⟩])
          (.clash 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 11, true⟩]))
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 74, true⟩, ⟨74, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 17 [⟨17, 66, true⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
        (.clash 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
      (.fork 2
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 20, true⟩, ⟨20, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 12 [⟨12, 13, true⟩, ⟨13, 27, true⟩, ⟨27, 66, false⟩, ⟨66, 12, false⟩])
        (.clash 26 [⟨26, 68, true⟩, ⟨68, 26, true⟩]))
      (.fork 6
        (.clash 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 25, false⟩, ⟨25, 12, false⟩])
        (.clash 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.clash 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.clash 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.clash 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩]))
      (.clash 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 25, false⟩])
      (.clash 26 [⟨26, 68, true⟩, ⟨68, 26, false⟩])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certificate_valid : validate dominates certificate = true := by
  decide +kernel

theorem seven_points_rainbow {α : Type} {lt : α → α → Prop} {v : Nat → α}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominates) (hcross : crossing lt v) : ∃ s ∈ fiveSets, Rainbow v s :=
  seven_points (lt := lt) (v := v) certificate_valid trans irrefl hdom hcross


end RichHyperbola

namespace RichHyperbola

noncomputable def codedScore (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  radiusScore (x (n/49)) (x (n/7%7)) (x (n%7))

private theorem codedScore_of_code (x : ℕ → ℝ) {a b c : ℕ} (hb : b < 7) (hc : c < 7) :
    codedScore x (code a b c) = radiusScore (x a) (x b) (x c) := by
  have ha' : code a b c / 49 = a := by unfold code; omega
  have hb' : code a b c / 7 % 7 = b := by unfold code; omega
  have hc' : code a b c % 7 = c := by unfold code; omega
  simp only [codedScore, ha', hb', hc']

private theorem sortCode_of_ordered {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sortCode a b c = code a b c := by
  simp only [sortCode, min_eq_left hbc, min_eq_left hab, max_eq_right hbc,
    max_eq_right (hab.trans hbc)]
  have hm : a+b+c-a-c = b := by omega
  rw [hm]

private theorem sortCode_swap_left (a b c : ℕ) : sortCode a b c = sortCode b a c := by
  simp only [sortCode, min_left_comm a b c, max_left_comm a b c, Nat.add_comm a b]

private theorem sortCode_swap_right (a b c : ℕ) : sortCode a b c = sortCode a c b := by
  simp only [sortCode, min_comm b c, max_comm b c, Nat.add_right_comm a b c]

private theorem radiusScore_swap_left (a b c : ℝ) : radiusScore a b c = radiusScore b a c := by
  unfold radiusScore
  congr 1 <;> ring

private theorem radiusScore_swap_right (a b c : ℝ) : radiusScore a b c = radiusScore a c b := by
  unfold radiusScore
  congr 1 <;> ring

private theorem radiusScore_cycle (a b c : ℝ) : radiusScore a b c = radiusScore b c a :=
  (radiusScore_swap_left a b c).trans (radiusScore_swap_right b a c)

private theorem codedScore_of_sortCode (x : ℕ → ℝ) {a b c : ℕ}
    (ha : a < 7) (hb : b < 7) (hc : c < 7) :
    codedScore x (sortCode a b c) = radiusScore (x a) (x b) (x c) := by
  let Q := fun i j k => codedScore x (sortCode i j k) = radiusScore (x i) (x j) (x k)
  have hlo {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hj : j < 7) (hk : k < 7) : Q i j k := by
    dsimp only [Q]
    rw [sortCode_of_ordered hij hjk]
    exact codedScore_of_code x hj hk
  have h12 (i j k : ℕ) : Q i j k ↔ Q j i k := by
    simp only [Q, sortCode_swap_left i j k, radiusScore_swap_left (x i) (x j) (x k)]
  have h23 (i j k : ℕ) : Q i j k ↔ Q i k j := by
    simp only [Q, sortCode_swap_right i j k, radiusScore_swap_right (x i) (x j) (x k)]
  show Q a b c
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hlo hab hbc hb hc
    · rcases le_total a c with hac | hca
      · exact (h23 a b c).2 (hlo hac hcb hc hb)
      · exact (h23 a b c).2 ((h12 a c b).2 (hlo hca hab ha hb))
  · rcases le_total a c with hac | hca
    · exact (h12 a b c).2 (hlo hba hac ha hc)
    · rcases le_total b c with hbc | hcb
      · exact (h12 a b c).2 ((h23 b a c).2 (hlo hbc hca hc ha))
      · exact (h12 a b c).2 ((h23 b a c).2 ((h12 b c a).2 (hlo hcb hba hb ha)))

private theorem decoded_code (n : ℕ) : code (n/49) (n/7%7) (n%7) = n := by
  unfold code
  omega

private theorem codedScore_obeys {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i) :
    obeys (· < ·) (codedScore x) dominates := by
  intro u w hw
  simp only [dominates, decide_eq_true_eq] at hw
  obtain ⟨hu₁, hu₂, hw₁, hw₂, h₁, h₂, h₃, hne⟩ := hw
  have hu₃ : u%7 < 7 := Nat.mod_lt _ (by decide)
  have hw₃ : w%7 < 7 := Nat.mod_lt _ (by decide)
  have hmono {i j} (h : i ≤ j) (hj : j < 7) : x i ≤ x j := by
    rcases lt_or_eq_of_le h with h' | rfl
    · exact (hincreases h' hj).le
    · exact le_rfl
  have hstrict : x (u/49) < x (w/49) ∨ x (u/7%7) < x (w/7%7) ∨ x (u%7) < x (w%7) := by
    rcases lt_or_eq_of_le h₁ with h | eq₁
    · exact Or.inl (hincreases h (hw₁.trans (hw₂.trans hw₃)))
    rcases lt_or_eq_of_le h₂ with h | eq₂
    · exact Or.inr (Or.inl (hincreases h (hw₂.trans hw₃)))
    rcases lt_or_eq_of_le h₃ with h | eq₃
    · exact Or.inr (Or.inr (hincreases h hw₃))
    exfalso
    apply hne
    rw [← decoded_code u, ← decoded_code w, eq₁, eq₂, eq₃]
  exact radiusScore_lt_of_domination
    (hone _ (hu₁.trans (hu₂.trans hu₃))) (hone _ (hu₂.trans hu₃)) (hone _ hu₃)
    (hmono h₁ (hw₁.trans (hw₂.trans hw₃))) (hmono h₂ (hw₂.trans hw₃))
    (hmono h₃ hw₃) hstrict

private theorem codedScore_follows_tie {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i)
    {p a b c d : ℕ} (hp : p < 7)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 7)
    (htie : codedScore x (sortCode p a d) = codedScore x (sortCode p b c)) :
    follows (· < ·) (codedScore x) (tie p a b c d) := by
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have valueOuter (i : ℕ) (hi : i < 7) :
      codedScore x (sortCode i a d) = radiusScore (x a) (x d) (x i) :=
    (codedScore_of_sortCode x hi ha hd).trans (radiusScore_cycle _ _ _)
  have valueInner (i : ℕ) (hi : i < 7) :
      codedScore x (sortCode i b c) = radiusScore (x b) (x c) (x i) :=
    (codedScore_of_sortCode x hi hb hc).trans (radiusScore_cycle _ _ _)
  have hv := htie
  rw [valueOuter p hp, valueInner p hp] at hv
  intro edge he
  unfold tie at he
  rcases List.mem_append.mp he with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact htie
    · exact htie.symm
  · obtain ⟨i, hi, hi_edge⟩ := List.mem_filterMap.mp h
    have hi' := List.mem_range.mp hi
    have hr := shared_vertex_crossing (hone a ha) (hincreases hab hb) (hincreases hbc hc)
      (hincreases hcd hd) (hone p hp) (hone i hi') hv
    by_cases heq : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = p
    · simp [heq] at hi_edge
    · by_cases hlt : i < p
      · have hh : ({src := sortCode i b c, dst := sortCode i a d, strict := true} : Edge) = edge := by
          simpa [heq, hlt] using hi_edge
        subst edge
        change codedScore x (sortCode i b c) < codedScore x (sortCode i a d)
        rw [valueOuter i hi', valueInner i hi']
        exact hr.1 (hincreases hlt hp)
      · have hh : ({src := sortCode i a d, dst := sortCode i b c, strict := true} : Edge) = edge := by
          simpa [heq, hlt] using hi_edge
        subst edge
        change codedScore x (sortCode i a d) < codedScore x (sortCode i b c)
        have hpi : p < i := by omega
        rw [valueOuter i hi', valueInner i hi']
        exact hr.2 (hincreases hpi hi')

private theorem fiveSets_increasing {s : Five} (hs : s ∈ fiveSets) :
    s.a < s.b ∧ s.b < s.c ∧ s.c < s.d ∧ s.d < s.e ∧ s.e < 7 := by
  have h : (fiveSets.all fun t =>
      decide (t.a < t.b ∧ t.b < t.c ∧ t.c < t.d ∧ t.d < t.e ∧ t.e < 7)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

private theorem codedScore_crossing {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i) :
    crossing (· < ·) (codedScore x) := by
  intro s hs
  obtain ⟨hab, hbc, hcd, hde, he⟩ := fiveSets_increasing hs
  have hd := hde.trans he
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have ha := hab.trans hb
  exact ⟨codedScore_follows_tie hincreases hone ha hbc hcd hde he,
    codedScore_follows_tie hincreases hone hb (hab.trans hbc) hcd hde he,
    codedScore_follows_tie hincreases hone hc hab (hbc.trans hcd) hde he,
    codedScore_follows_tie hincreases hone hd hab hbc (hcd.trans hde) he,
    codedScore_follows_tie hincreases hone he hab hbc hcd hd⟩

/-- Among seven strictly increasing squared parameters at least one, five have ten distinct scores. -/
theorem seven_normalized_scores_rainbow {x : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → x i < x j)
    (hone : ∀ i < 7, 1 ≤ x i) :
    ∃ s ∈ fiveSets, Rainbow (codedScore x) s :=
  seven_points_rainbow (lt := fun a b : ℝ => a < b) (v := codedScore x)
    (fun {a b c} (hab : a < b) (hbc : b < c) => hab.trans hbc) (fun z => lt_irrefl z)
    (codedScore_obeys hincreases hone) (codedScore_crossing hincreases hone)

/-- A circle of radius `r` through the three normalized points encoded by `n`. -/
def codedCircle (t : ℕ → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∃ c : Plane, dist (normalizedPoint (t (n/49))) c = r ∧
    dist (normalizedPoint (t (n/7%7))) c = r ∧
    dist (normalizedPoint (t (n%7))) c = r

private theorem triples_increasing {s : Five} {n : ℕ}
    (hs : s ∈ fiveSets) (hn : n ∈ triplesOf s) :
    n/49 < n/7%7 ∧ n/7%7 < n%7 := by
  have h : (fiveSets.all fun z => (triplesOf z).all fun m =>
      decide (m/49 < m/7%7 ∧ m/7%7 < m%7)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s hs) n hn)

private theorem score_of_codedCircle {t : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → (t i)^2 < (t j)^2)
    (hone : ∀ i < 7, 1 ≤ (t i)^2)
    (hij : n/49 < n/7%7) (hjk : n/7%7 < n%7) (hc : codedCircle t n r) :
    4*r^2 = codedScore (fun i => (t i)^2) n := by
  have hk : n%7 < 7 := Nat.mod_lt _ (by decide)
  have hj := hjk.trans hk
  have hi := hij.trans hj
  have nz {i : ℕ} (h : i < 7) : t i ≠ 0 := by
    intro hz
    have himpossible : (1 : ℝ) ≤ 0 := by simpa [hz] using hone i h
    exact (not_le_of_gt zero_lt_one) himpossible
  have different {i j : ℕ} (hij' : i < j) (hj' : j < 7) : t i ≠ t j := by
    intro hsame
    exact (ne_of_lt (hincreases hij' hj')) (congrArg (fun u : ℝ => u^2) hsame)
  obtain ⟨c, hI, hJ, hK⟩ := hc
  exact radiusScore_of_plane_circle (nz hi) (nz hj) (nz hk)
    (different hij hj) (different (hij.trans hjk) hk) (different hjk hk) hI hJ hK

/-- Five of the seven normalized points have pairwise distinct triangle circumradii. -/
theorem seven_normalized_radii_rainbow {t : ℕ → ℝ}
    (hincreases : ∀ {i j}, i < j → j < 7 → (t i)^2 < (t j)^2)
    (hone : ∀ i < 7, 1 ≤ (t i)^2) :
    ∃ s ∈ fiveSets, ∀ u ∈ triplesOf s, ∀ w ∈ triplesOf s, ∀ r : ℝ,
      codedCircle t u r → codedCircle t w r → u = w := by
  obtain ⟨s, hs, hRainbow⟩ := seven_normalized_scores_rainbow hincreases hone
  refine ⟨s, hs, ?_⟩
  intro u hu w hw r hU hW
  obtain ⟨hu₁, hu₂⟩ := triples_increasing hs hu
  obtain ⟨hw₁, hw₂⟩ := triples_increasing hs hw
  have hsu := score_of_codedCircle hincreases hone hu₁ hu₂ hU
  have hsw := score_of_codedCircle hincreases hone hw₁ hw₂ hW
  exact hRainbow u hu w hw (hsu.symm.trans hsw)


end RichHyperbola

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

namespace RichHyperbola

def onCircleOfRadius (S : Finset Plane) (r : ℝ) : Prop :=
  ∃ c : Plane, ∀ p ∈ S, dist p c = r

def hasDistinctCircumradii (S : Finset Plane) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, U.card = 3 → V.card = 3 → U ≠ V →
    ∀ r : ℝ, onCircleOfRadius U r → ¬ onCircleOfRadius V r

private def fiveIndices (s : Five) : Finset ℕ := {s.a, s.b, s.c, s.d, s.e}
private def triangleIndices (n : ℕ) : Finset ℕ := {n/49, n/7%7, n%7}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem finite_index_certificate :
    (fiveSets.all fun s => decide ((fiveIndices s).card = 5 ∧
      (∀ i ∈ fiveIndices s, i < 7) ∧
      ((triplesOf s).map triangleIndices).toFinset = (fiveIndices s).powersetCard 3)) = true := by
  decide +kernel

private theorem square_injective_on {U : Finset Plane} {T : Plane → Plane} {scale : ℝ}
    (hscale : 0 < scale)
    (hdist : ∀ p q, dist (T p) (T q) = scale * dist p q)
    (hunit : ∀ p ∈ U, (T p) 0 * (T p) 1 = 1)
    (hopp : ∀ p ∈ U, ∀ q ∈ U, p ≠ q →
      ¬ ((T p) 0 + (T q) 0 = 0 ∧ (T p) 1 + (T q) 1 = 0)) :
    Set.InjOn (fun p => ((T p) 0)^2) (U : Set Plane) := by
  intro p hp q hq heq
  have hpN := (point_on_unit_product (hunit p hp)).2
  have hqN := (point_on_unit_product (hunit q hq)).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · have ht : T p = T q := hpN.trans ((congrArg normalizedPoint h).trans hqN.symm)
    have hz := hdist p q
    rw [ht, dist_self] at hz
    exact dist_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left hscale.ne')
  · by_contra hne
    have hp1 : (T p) 1 = ((T p) 0)⁻¹ := congrArg (fun z : Plane => z 1) hpN
    have hq1 : (T q) 1 = ((T q) 0)⁻¹ := congrArg (fun z : Plane => z 1) hqN
    apply hopp p hp q hq hne
    constructor
    · rw [h, neg_add_cancel]
    · rw [hp1, hq1, h, inv_neg, neg_add_cancel]

private theorem seven_above_one {U : Finset Plane} {T : Plane → Plane} {scale : ℝ}
    (hcard : 7 ≤ U.card) (hscale : 0 < scale)
    (hdist : ∀ p q, dist (T p) (T q) = scale * dist p q)
    (hunit : ∀ p ∈ U, (T p) 0 * (T p) 1 = 1)
    (hopp : ∀ p ∈ U, ∀ q ∈ U, p ≠ q →
      ¬ ((T p) 0 + (T q) 0 = 0 ∧ (T p) 1 + (T q) 1 = 0))
    (hupper : ∀ p ∈ U, 1 ≤ ((T p) 0)^2) :
    ∃ Y ⊆ U, Y.card = 5 ∧ hasDistinctCircumradii Y := by
  classical
  let scores := U.image (fun p => ((T p) 0)^2)
  have hsCard : scores.card = U.card :=
    Finset.card_image_of_injOn (square_injective_on hscale hdist hunit hopp)
  have hseven : 7 ≤ scores.card := by rw [hsCard]; exact hcard
  obtain ⟨K, hK, hKcard⟩ := Finset.exists_subset_card_eq hseven
  let order := K.orderEmbOfFin hKcard
  have witness (i : Fin 7) : ∃ p ∈ U, ((T p) 0)^2 = order i :=
    Finset.mem_image.mp (hK (K.orderEmbOfFin_mem hKcard i))
  let point (i : Fin 7) := Classical.choose (witness i)
  have point_mem (i : Fin 7) : point i ∈ U := (Classical.choose_spec (witness i)).1
  have point_square (i : Fin 7) : ((T (point i)) 0)^2 = order i :=
    (Classical.choose_spec (witness i)).2
  let get (n : ℕ) := if h : n < 7 then point ⟨n, h⟩ else point 0
  let t (n : ℕ) := (T (get n)) 0
  have get_mem (n : ℕ) (hn : n < 7) : get n ∈ U := by
    simpa only [get, dif_pos hn] using point_mem ⟨n, hn⟩
  have increasing {i j : ℕ} (hij : i < j) (hj : j < 7) : (t i)^2 < (t j)^2 := by
    have hi := hij.trans hj
    simp only [t, get, dif_pos hi, dif_pos hj, point_square]
    exact order.strictMono (show (⟨i, hi⟩ : Fin 7) < ⟨j, hj⟩ from hij)
  obtain ⟨s, hs, hRainbow⟩ := seven_normalized_radii_rainbow increasing
    (fun i hi => hupper (get i) (get_mem i hi))
  have hFinite := of_decide_eq_true (List.all_eq_true.mp finite_index_certificate s hs)
  obtain ⟨hfive, hbounded, htriples⟩ := hFinite
  have hinj : Set.InjOn get (fiveIndices s : Set ℕ) := by
    intro i hi j hj he
    have h : (t i)^2 = (t j)^2 := congrArg (fun p : Plane => ((T p) 0)^2) he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · exact (increasing hl (hbounded j hj)).ne h
    · exact (increasing hg (hbounded i hi)).ne h.symm
  let Y := (fiveIndices s).image get
  have hYU : Y ⊆ U := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact get_mem i (hbounded i hi)
  have hYcard : Y.card = 5 := (Finset.card_image_of_injOn hinj).trans hfive
  refine ⟨Y, hYU, hYcard, ?_⟩
  have encode_circle (B : Finset Plane) (hBY : B ⊆ Y) (hB : B.card = 3)
      (r : ℝ) (hcirc : onCircleOfRadius B r) :
      ∃ n ∈ triplesOf s, (triangleIndices n).image get = B ∧ codedCircle t n (scale*r) := by
    let I := (fiveIndices s).filter (fun i => get i ∈ B)
    have hIF : I ⊆ fiveIndices s := Finset.filter_subset _ _
    have hImage : I.image get = B := by
      ext p
      constructor
      · intro hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hi).2
      · intro hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hBY hp)
        exact Finset.mem_image_of_mem get (Finset.mem_filter.mpr ⟨hi, hp⟩)
    have hIinj : Set.InjOn get (I : Set ℕ) :=
      fun _ hi _ hj h => hinj (hIF hi) (hIF hj) h
    have hIcard : I.card = 3 :=
      (Finset.card_image_of_injOn hIinj).symm.trans
        ((congrArg Finset.card hImage).trans hB)
    have hListed : I ∈ ((triplesOf s).map triangleIndices).toFinset := by
      rw [htriples]
      exact Finset.mem_powersetCard.mpr ⟨hIF, hIcard⟩
    obtain ⟨n, hn, hI⟩ := List.mem_map.mp (List.mem_toFinset.mp hListed)
    refine ⟨n, hn, ?_, ?_⟩
    · rw [hI, hImage]
    obtain ⟨c, hc⟩ := hcirc
    have hdist' (i : ℕ) (hi : i ∈ triangleIndices n) :
        dist (normalizedPoint (t i)) (T c) = scale*r := by
      rw [hI] at hi
      have hpoint : get i ∈ U := get_mem i (hbounded i (hIF hi))
      have hpos : T (get i) = normalizedPoint (t i) := (point_on_unit_product (hunit _ hpoint)).2
      have hBpoint : get i ∈ B := (Finset.mem_filter.mp hi).2
      rw [← hpos, hdist, hc _ hBpoint]
    refine ⟨T c, hdist' _ ?_, hdist' _ ?_, hdist' _ ?_⟩ <;> simp [triangleIndices]
  intro B hBY D hDY hB hD hne r hBr hDr
  obtain ⟨n, hn, hBn, hcn⟩ := encode_circle B hBY hB r hBr
  obtain ⟨m, hm, hDm, hcm⟩ := encode_circle D hDY hD r hDr
  have hnm := hRainbow n hn m hm (scale*r) hcn hcm
  exact hne (hBn.symm.trans ((congrArg (fun z => (triangleIndices z).image get) hnm).trans hDm))

private noncomputable def swapCoordinates (p : Plane) : Plane := planePoint (p 1) (p 0)

private theorem swap_dist (p q : Plane) : dist (swapCoordinates p) (swapCoordinates q) = dist p q := by
  have h : dist (swapCoordinates p) (swapCoordinates q)^2 = dist p q ^ 2 := by
    rw [dist_sq_coordinates (swapCoordinates p) (swapCoordinates q), dist_sq_coordinates p q]
    simp only [swapCoordinates, planePoint_zero, planePoint_one, add_comm]
  simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt h

private theorem swapped_square_at_least_one {p : Plane} (h : p 0 * p 1 = 1)
    (hsmall : (p 0)^2 < 1) : 1 ≤ (swapCoordinates p 0)^2 := by
  simp only [swapCoordinates, planePoint_zero]
  apply le_of_not_gt
  intro hn
  have hprod : (p 0)^2 * (p 1)^2 = 1 := by rw [← mul_pow, h, one_pow]
  have hle := mul_le_mul_of_nonneg_left hn.le (sq_nonneg (p 0))
  rw [hprod, mul_one] at hle
  exact (not_le_of_gt hsmall) hle

/-- Thirteen points mapped to a unit-product level without opposition give five with distinct radii. -/
theorem thirteen_on_unit_product {Z : Finset Plane} {T : Plane → Plane} {scale : ℝ}
    (hcard : 13 ≤ Z.card) (hscale : 0 < scale)
    (hdist : ∀ p q, dist (T p) (T q) = scale * dist p q)
    (hunit : ∀ p ∈ Z, (T p) 0 * (T p) 1 = 1)
    (hopp : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      ¬ ((T p) 0 + (T q) 0 = 0 ∧ (T p) 1 + (T q) 1 = 0)) :
    ∃ Y ⊆ Z, Y.card = 5 ∧ hasDistinctCircumradii Y := by
  classical
  let upper := Z.filter (fun p => 1 ≤ ((T p) 0)^2)
  let lower := Z.filter (fun p => ¬ 1 ≤ ((T p) 0)^2)
  have hsplit : upper.card + lower.card = Z.card :=
    Finset.card_filter_add_card_filter_not (s := Z) (fun p => 1 ≤ ((T p) 0)^2)
  have hseven : 7 ≤ upper.card ∨ 7 ≤ lower.card := by omega
  rcases hseven with hUp | hLow
  · have hUpper : upper ⊆ Z := Finset.filter_subset _ _
    obtain ⟨Y, hY, hN, hR⟩ := seven_above_one hUp hscale hdist
      (fun p hp => hunit p (hUpper hp))
      (fun p hp q hq hn => hopp p (hUpper hp) q (hUpper hq) hn)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    exact ⟨Y, fun p hp => hUpper (hY hp), hN, hR⟩
  · have hLower : lower ⊆ Z := Finset.filter_subset _ _
    let S := fun p => swapCoordinates (T p)
    have hSdist (p q) : dist (S p) (S q) = scale * dist p q :=
      (swap_dist _ _).trans (hdist p q)
    have hSunit (p) (hp : p ∈ lower) : S p 0 * S p 1 = 1 := by
      simpa only [S, swapCoordinates, planePoint_zero, planePoint_one, mul_comm]
        using hunit p (hLower hp)
    have hSopp (p) (hp : p ∈ lower) (q) (hq : q ∈ lower) (hne : p ≠ q) :
        ¬ (S p 0 + S q 0 = 0 ∧ S p 1 + S q 1 = 0) := by
      rintro ⟨h0, h1⟩
      exact hopp p (hLower hp) q (hLower hq) hne ⟨h1, h0⟩
    have hSupper (p) (hp : p ∈ lower) : 1 ≤ (S p 0)^2 :=
      swapped_square_at_least_one (hunit p (hLower hp)) (lt_of_not_ge (Finset.mem_filter.mp hp).2)
    obtain ⟨Y, hY, hN, hR⟩ := seven_above_one hLow hscale hSdist hSunit hSopp hSupper
    exact ⟨Y, fun p hp => hLower (hY hp), hN, hR⟩

end RichHyperbola

namespace RichHyperbola

private theorem frame_first_zero_on_line {a b cx cy : ℝ} (hN : 0 < a^2+b^2) {p : Plane}
    (hp : centeredFrame a b cx cy p 0 = 0) :
    ∃ t : ℝ, p = planePoint cx cy + t • planePoint b a := by
  let t := (b*(p 0-cx)+a*(p 1-cy))/(a^2+b^2)
  have ht : (a^2+b^2)*t = b*(p 0-cx)+a*(p 1-cy) := by
    dsimp only [t]
    field_simp [hN.ne']
  simp only [centeredFrame, planePoint_zero] at hp
  have hx : p 0 = cx+t*b := by
    apply mul_left_cancel₀ hN.ne'
    linear_combination a*hp-b*ht
  have hy : p 1 = cy+t*a := by
    apply mul_left_cancel₀ hN.ne'
    linear_combination -b*hp-a*ht
  refine ⟨t, PiLp.ext ?_⟩
  intro i
  refine Fin.cases ?_ (fun j : Fin 1 => ?_) i
  · change p 0 = (planePoint cx cy + t • planePoint b a) 0
    simpa only [PiLp.add_apply, PiLp.smul_apply, planePoint_zero, smul_eq_mul] using hx
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change p 1 = (planePoint cx cy + t • planePoint b a) 1
    simpa only [PiLp.add_apply, PiLp.smul_apply, planePoint_one, smul_eq_mul] using hy

private theorem degenerate_card_le_four {Z : Finset Plane} {a b cx cy : ℝ}
    (hline : ∀ c v : Plane, ∀ S ⊆ Z,
      (∀ p ∈ S, ∃ t : ℝ, p = c + t • v) → S.card ≤ 2)
    (hN : 0 < a^2+b^2)
    (hprod : ∀ p ∈ Z, centeredFrame a b cx cy p 0 * centeredFrame a b cx cy p 1 = 0) :
    Z.card ≤ 4 := by
  classical
  let I := Z.filter (fun p => centeredFrame a b cx cy p 0 = 0)
  let J := Z.filter (fun p => centeredFrame a b cx cy p 0 ≠ 0)
  have hI : I.card ≤ 2 := by
    apply hline (planePoint cx cy) (planePoint b a) I (Finset.filter_subset _ _)
    intro p hp
    exact frame_first_zero_on_line hN (Finset.mem_filter.mp hp).2
  have hJ : J.card ≤ 2 := by
    apply hline (planePoint cx cy) (planePoint (-a) b) J (Finset.filter_subset _ _)
    intro p hp
    obtain ⟨hpZ, h0⟩ := Finset.mem_filter.mp hp
    have h1 := (mul_eq_zero.mp (hprod p hpZ)).resolve_left h0
    have hN' : 0 < b^2+(-a)^2 := by simpa only [neg_sq, add_comm] using hN
    apply frame_first_zero_on_line hN'
    simpa only [centeredFrame, planePoint_zero, planePoint_one, neg_mul, sub_neg_eq_add]
      using h1
  have hsplit : I.card + J.card = Z.card :=
    Finset.card_filter_add_card_filter_not (s := Z) (fun p => centeredFrame a b cx cy p 0 = 0)
  omega

/-- Thirteen points on a rectangular conic with the stated center and line bounds have a
five-point subset with distinct circumradii. -/
theorem thirteen_on_rectangular_conic {Z : Finset Plane}
    (hsize : 13 ≤ Z.card)
    (hline : ∀ c v : Plane, ∀ S ⊆ Z,
      (∀ p ∈ S, ∃ t : ℝ, p = c + t • v) → S.card ≤ 2)
    {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0)
    (hcenter : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A^2+B^2)*(p 0+q 0)+(A*D+B*E) ≠ 0 ∨
      (A^2+B^2)*(p 1+q 1)-(A*E-B*D) ≠ 0) :
    ∃ Y ⊆ Z, Y.card = 5 ∧ hasDistinctCircumradii Y := by
  let cx := conicCenterX A B D E
  let cy := conicCenterY A B D E
  obtain ⟨a, b, k, hN, hcoords⟩ := rectangular_normal_form (D := D) (E := E) (F := F) hAB
  have hprod (p) (hp : p ∈ Z) :
      centeredFrame a b cx cy p 0 * centeredFrame a b cx cy p 1 = k :=
    (hcoords p).mp (hcurve p hp)
  by_cases hk : k = 0
  · have hsmall := degenerate_card_le_four hline hN
      (fun p hp => (hprod p hp).trans hk)
    omega
  · obtain ⟨T, scale, hscale, hdist, hunit, hopp⟩ :=
      normalize_product_level (cx := cx) (cy := cy) hN hk
    refine thirteen_on_unit_product hsize hscale hdist (fun p hp => hunit p (hprod p hp)) ?_
    intro p hp q hq hne hsum
    obtain ⟨hx, hy⟩ := hopp p q hsum.1 hsum.2
    have hAB2 := (conic_discriminant_pos hAB).ne'
    have hX : (A^2+B^2)*(p 0+q 0)+(A*D+B*E) = 0 := by
      rw [hx]
      dsimp only [cx, conicCenterX]
      field_simp [hAB2] <;> ring
    have hY : (A^2+B^2)*(p 1+q 1)-(A*E-B*D) = 0 := by
      rw [hy]
      dsimp only [cy, conicCenterY]
      field_simp [hAB2] <;> ring
    exact (hcenter p hp q hq hne).elim (fun h => h hX) (fun h => h hY)

private theorem line_card_bound {X Z : Finset Plane} (hZX : Z ⊆ X)
    (hnocol : ∀ ⦃p q r : Plane⦄, p ∈ X → q ∈ X → r ∈ X →
      p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p,q,r} : Set Plane))
    (c v : Plane) (S : Finset Plane) (hSZ : S ⊆ Z)
    (hline : ∀ p ∈ S, ∃ t : ℝ, p = c + t • v) : S.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨D, hDS, hD⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  obtain ⟨p, q, r, hpq, hpr, hqr, hEq⟩ := Finset.card_eq_three.mp hD
  have memS (w : Plane) (hw : w ∈ ({p,q,r} : Set Plane)) : w ∈ S := by
    apply hDS
    rw [hEq]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      using hw
  have hp := memS p (by simp)
  have hq := memS q (by simp)
  have hr := memS r (by simp)
  apply hnocol (hZX (hSZ hp)) (hZX (hSZ hq)) (hZX (hSZ hr)) hpq hqr hpr
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨c, v, ?_⟩
  intro w hw
  obtain ⟨t, ht⟩ := hline w (memS w hw)
  refine ⟨t, ?_⟩
  change w = t • v + c
  exact ht.trans (add_comm _ _)

/-- The rich rectangular-conic case for a set with no three collinear points. -/
theorem rich_rectangular_conic_case {X Z : Finset Plane} (hZX : Z ⊆ X)
    (hnocol : ∀ ⦃p q r : Plane⦄, p ∈ X → q ∈ X → r ∈ X →
      p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p,q,r} : Set Plane))
    (hsize : 13 ≤ Z.card) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0)
    (hcenter : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A^2+B^2)*(p 0+q 0)+(A*D+B*E) ≠ 0 ∨
      (A^2+B^2)*(p 1+q 1)-(A*E-B*D) ≠ 0) :
    ∃ Y ⊆ X, Y.card = 5 ∧ hasDistinctCircumradii Y := by
  obtain ⟨Y, hYZ, hY⟩ :=
    thirteen_on_rectangular_conic hsize (line_card_bound hZX hnocol) hAB hcurve hcenter
  exact ⟨Y, hYZ.trans hZX, hY⟩


end RichHyperbola

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H1 := by
  intro X hgp A B D E F hAB Z hZX hsize hcurve hcenter
  refine RichHyperbola.rich_rectangular_conic_case hZX ?_ hsize hAB hcurve hcenter
  intro p q r hp hq hr hpq hqr hpr
  exact hgp.1 hp hq hr hpq hqr hpr
