module

public import RectangularConicSelection
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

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

/-- Transfer a selector on ordered squares to a rectangular conic with the
stated center and line bounds. -/
theorem on_rectangular_conic_with_selector {Z : Finset Plane} {n : ℕ}
    (hn : 3 ≤ n) (solve : NormalizedScoreSelector n) (hsize : 2*n-1 ≤ Z.card)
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
    refine on_unit_product_with_selector (by omega : 0 < n) solve hsize hscale hdist
      (fun p hp => hunit p (hprod p hp)) ?_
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
    ∃ Y ⊆ Z, Y.card = 5 ∧ hasDistinctCircumradii Y :=
  on_rectangular_conic_with_selector (by decide : 3 ≤ 7) seven_score_selector hsize hline hAB hcurve hcenter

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

/-- The selector implication for a set with no three collinear points. -/
theorem rich_rectangular_conic_case_with_selector {X Z : Finset Plane} {n : ℕ}
    (hn : 3 ≤ n) (solve : NormalizedScoreSelector n) (hZX : Z ⊆ X)
    (hnocol : ∀ ⦃p q r : Plane⦄, p ∈ X → q ∈ X → r ∈ X →
      p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p,q,r} : Set Plane))
    (hsize : 2*n-1 ≤ Z.card) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0)
    (hcenter : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A^2+B^2)*(p 0+q 0)+(A*D+B*E) ≠ 0 ∨
      (A^2+B^2)*(p 1+q 1)-(A*E-B*D) ≠ 0) :
    ∃ Y ⊆ X, Y.card = 5 ∧ hasDistinctCircumradii Y := by
  obtain ⟨Y, hYZ, hY⟩ :=
    on_rectangular_conic_with_selector hn solve hsize (line_card_bound hZX hnocol) hAB hcurve hcenter
  exact ⟨Y, hYZ.trans hZX, hY⟩

/-- The rich rectangular-conic case for a set with no three collinear points. -/
theorem rich_rectangular_conic_case {X Z : Finset Plane} (hZX : Z ⊆ X)
    (hnocol : ∀ ⦃p q r : Plane⦄, p ∈ X → q ∈ X → r ∈ X →
      p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p,q,r} : Set Plane))
    (hsize : 13 ≤ Z.card) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hcurve : ∀ p ∈ Z, conicValue A B D E F (p 0) (p 1) = 0)
    (hcenter : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A^2+B^2)*(p 0+q 0)+(A*D+B*E) ≠ 0 ∨
      (A^2+B^2)*(p 1+q 1)-(A*E-B*D) ≠ 0) :
    ∃ Y ⊆ X, Y.card = 5 ∧ hasDistinctCircumradii Y :=
  rich_rectangular_conic_case_with_selector (by decide : 3 ≤ 7) seven_score_selector hZX hnocol
    hsize hAB hcurve hcenter


end RichHyperbola

#print axioms RichHyperbola.thirteen_on_rectangular_conic


#print axioms RichHyperbola.rich_rectangular_conic_case
