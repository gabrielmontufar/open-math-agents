import FormalConjectures.ErdosProblems.«827»
import RectangularHyperbolaRadius
import Mathlib

/-! Classification of the four-point subsets of six points on a normalized rectangular conic. -/

open EuclideanGeometry
open Finset
open scoped BigOperators Classical

namespace Erdos827.ConicExtensions

open RichHyperbola (normalizedPoint radiusScore radiusScore_of_plane_circle dist_sq_coordinates)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pointEmbedding : ℝ ↪ Plane :=
  ⟨normalizedPoint, fun _ _ h => congrArg (fun p : Plane => p 0) h⟩

noncomputable def points (s : Finset ℝ) : Finset Plane := s.map pointEmbedding

@[simp] theorem pointEmbedding_apply (x : ℝ) : pointEmbedding x = normalizedPoint x := rfl

private theorem shared_edge_score {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (tie : radiusScore a b x = radiusScore a b y) :
    a * b * x * y = 1 := by
  have form (z : ℝ) (hz : z ≠ 0) :
      radiusScore a b z = ((1 + a * b) / (a * b)) * ((a + b) + (a * b * z + z⁻¹)) := by
    unfold radiusScore
    field_simp [ha.ne', hb.ne', hz]
    ring
  have nonzero : (1 + a * b) / (a * b) ≠ 0 := by positivity
  rw [form x hx.ne', form y hy.ne'] at tie
  have equal : a * b * x + x⁻¹ = a * b * y + y⁻¹ :=
    add_left_cancel (mul_left_cancel₀ nonzero tie)
  have scaled := congrArg (fun t : ℝ => x * y * t) equal
  have sub_factor : (x - y) * (a * b * x * y - 1) = 0 := by
    have invX : x * y * x⁻¹ = y := by field_simp [hx.ne']
    have invY : x * y * y⁻¹ = x := by field_simp [hy.ne']
    calc
      _ = x * y * (a * b * x + x⁻¹) - x * y * (a * b * y + y⁻¹) := by
        rw [mul_add, mul_add, invX, invY]
        ring
      _ = 0 := sub_eq_zero.mpr scaled
  exact sub_eq_zero.mp ((mul_eq_zero.mp sub_factor).resolve_left (sub_ne_zero.mpr hne))

private theorem same_distance_of_squares {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r ^ 2 = s ^ 2) : r = s := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with eq | eq
  · exact eq
  · linarith only [hr, hs, eq]

/-- Four parameters with product one give points on one circle.
Repetitions are permitted, which also gives a circle through any three nonzero parameters. -/
theorem circle_of_product_one {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (prod : a * b * c * d = 1) :
    ∃ r : ℝ, OnCircleOfRadius (points {a, b, c, d}) r := by
  let α := a + b + c + d
  let γ := a*b + a*c + a*d + b*c + b*d + c*d
  let β := a*b*c + a*b*d + a*c*d + b*c*d
  let center : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then α/2 else β/2)
  let squared := (α/2)^2 + (β/2)^2 - γ
  have polynomial (x : ℝ) (hx : x ∈ ({a, b, c, d} : Finset ℝ)) :
      x^4 - α*x^3 + γ*x^2 - β*x + 1 = 0 := by
    have expansion : x^4 - α*x^3 + γ*x^2 - β*x + 1 = (x-a)*(x-b)*(x-c)*(x-d) := by
      dsimp [α, γ, β]
      linear_combination -prod
    rw [expansion]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have dist_eq (x : ℝ) (hx : x ∈ ({a, b, c, d} : Finset ℝ)) :
      dist (normalizedPoint x) center ^ 2 = squared := by
    have xn : x ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have circle_equation : x^2 + (x⁻¹)^2 - α*x - β*x⁻¹ + γ = 0 := by
      field_simp [xn]
      linear_combination polynomial x hx
    rw [dist_sq_coordinates]
    change (x - α/2)^2 + (x⁻¹ - β/2)^2 = (α/2)^2 + (β/2)^2 - γ
    linear_combination circle_equation
  refine ⟨dist (normalizedPoint a) center, center, ?_⟩
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
  exact same_distance_of_squares dist_nonneg dist_nonneg
    ((dist_eq x hx).trans (dist_eq a (by simp)).symm)

private theorem four_circle_forces_product_ne_one {X : Set Plane} (hnc : NoFourConcyclic X)
    {S : Finset ℝ} (four : S.card = 4) (no_zero : ∀ x ∈ S, x ≠ 0)
    (sub : ∀ x ∈ S, normalizedPoint x ∈ X) :
    (∏ x ∈ S, x) ≠ (1 : ℝ) := by
  intro product
  obtain ⟨a, S₁, ha, rfl, h₁⟩ := (card_eq_succ (n := 3)).mp four
  obtain ⟨b, S₂, hb, rfl, h₂⟩ := (card_eq_succ (n := 2)).mp h₁
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp h₂
  simp only [prod_insert ha, prod_insert hb, prod_insert (show c ∉ ({d} : Finset ℝ) by simpa),
    prod_singleton] at product
  have h : a * b * c * d = 1 := by
    simpa only [mul_assoc] using product
  obtain ⟨r, p, cone⟩ := circle_of_product_one
    (no_zero a (by simp)) (no_zero b (by simp)) (no_zero c (by simp)) (no_zero d (by simp)) h
  apply hnc (points {a, b, c, d} : Set Plane)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hy)
    exact sub x hx
  · rw [Set.ncard_coe_finset]
    exact (card_map _).trans four
  · exact ⟨p, r, fun y hy => cone y (mem_coe.mp hy)⟩

private theorem lift_subpoints {S : Finset ℝ} {T : Finset Plane} (hT : T ⊆ points S) :
    ∃ U ⊆ S, points U = T := by
  refine ⟨S.filter (fun x => normalizedPoint x ∈ T), filter_subset _ _, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    exact (mem_filter.mp hx).2
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (hT hp)
    exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, hp⟩, rfl⟩

private theorem parameter_triples {S A B : Finset ℝ} (four : S.card = 4)
    (subA : A ⊆ S) (subB : B ⊆ S) (hA : A.card = 3) (hB : B.card = 3)
    (hne : A ≠ B) :
    ∃ a b c d : ℝ, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      A = {a,b,c} ∧ B = {a,b,d} ∧ S = {a,b,c,d} := by
  have union_subset : A ∪ B ⊆ S := union_subset subA subB
  have ub := card_le_card union_subset
  have inter_lt : (A ∩ B).card < 3 := by
    by_contra! not_lt
    have ea : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (hA ▸ not_lt)
    have eb : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hB ▸ not_lt)
    exact hne (ea.symm.trans eb)
  have join := card_union_add_card_inter A B
  have inter_card : (A ∩ B).card = 2 := by omega
  have union_card : (A ∪ B).card = 4 := by omega
  have eqS : A ∪ B = S := eq_of_subset_of_card_le union_subset (by omega)
  obtain ⟨a, b, hab, hab_eq⟩ := card_eq_two.mp inter_card
  have a_in : a ∈ A ∩ B := by rw [hab_eq]; simp
  have b_in : b ∈ A ∩ B := by rw [hab_eq]; simp
  have c_card : (A \ B).card = 1 := by
    have split := card_sdiff_add_card_inter A B
    omega
  have d_card : (B \ A).card = 1 := by
    have split := card_sdiff_add_card_inter B A
    rw [inter_comm] at split
    omega
  obtain ⟨c, hc⟩ := card_eq_one.mp c_card
  obtain ⟨d, hd⟩ := card_eq_one.mp d_card
  have cc : c ∈ A \ B := by rw [hc]; simp
  have dd : d ∈ B \ A := by rw [hd]; simp
  have hAc : A = {a,b,c} := by
    rw [← sdiff_union_inter A B, hc, hab_eq]
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hBd : B = {a,b,d} := by
    rw [← sdiff_union_inter B A, inter_comm B A, hd, hab_eq]
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  refine ⟨a,b,c,d,hab,?_,?_,?_,?_,?_,hAc,hBd,?_⟩
  · rintro rfl
    exact (mem_sdiff.mp cc).2 (mem_inter.mp a_in).2
  · rintro rfl
    exact (mem_sdiff.mp dd).2 (mem_inter.mp a_in).1
  · rintro rfl
    exact (mem_sdiff.mp cc).2 (mem_inter.mp b_in).2
  · rintro rfl
    exact (mem_sdiff.mp dd).2 (mem_inter.mp b_in).1
  · rintro rfl
    exact (mem_sdiff.mp dd).2 (mem_sdiff.mp cc).1
  · rw [← eqS, hAc, hBd]
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto

private theorem circle_product_of_collision
    {S A B : Finset ℝ} (four : S.card = 4)
    (subA : A ⊆ S) (subB : B ⊆ S) (hA : A.card = 3) (hB : B.card = 3)
    (hne : A ≠ B) (no_zero : ∀ x ∈ S, x ≠ 0)
    (square_inj : Set.InjOn (fun x : ℝ => x^2) (S : Set ℝ)) {r : ℝ}
    (cA : OnCircleOfRadius (points A) r) (cB : OnCircleOfRadius (points B) r) :
    (∏ x ∈ S, x)^2 = 1 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl,rfl,rfl⟩ :=
    parameter_triples four subA subB hA hB hne
  have ha := no_zero a (by simp)
  have hb := no_zero b (by simp)
  have hc := no_zero c (by simp)
  have hd := no_zero d (by simp)
  obtain ⟨p, hp⟩ := cA
  obtain ⟨q, hq⟩ := cB
  have onA (x : ℝ) (hx : x ∈ ({a,b,c} : Finset ℝ)) : dist (normalizedPoint x) p = r :=
    hp _ (mem_map.mpr ⟨x, hx, rfl⟩)
  have onB (x : ℝ) (hx : x ∈ ({a,b,d} : Finset ℝ)) : dist (normalizedPoint x) q = r :=
    hq _ (mem_map.mpr ⟨x, hx, rfl⟩)
  have eA := radiusScore_of_plane_circle ha hb hc hab hac hbc
    (onA a (by simp)) (onA b (by simp)) (onA c (by simp))
  have eB := radiusScore_of_plane_circle ha hb hd hab had hbd
    (onB a (by simp)) (onB b (by simp)) (onB d (by simp))
  have h_diff : c^2 ≠ d^2 := fun h =>
    hcd (square_inj (by simp) (by simp) h)
  have product := shared_edge_score (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
    (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hd) h_diff (eA.symm.trans eB)
  simp only [prod_insert (show a ∉ ({b,c,d} : Finset ℝ) by simp [hab,hac,had]),
    prod_insert (show b ∉ ({c,d} : Finset ℝ) by simp [hbc,hbd]),
    prod_insert (show c ∉ ({d} : Finset ℝ) by simp [hcd]), prod_singleton]
  linear_combination product

theorem distinct_radii_with_antipodal_mate {X : Set Plane} (hnc : NoFourConcyclic X)
    {S : Finset ℝ} (four : S.card = 4) (no_zero : ∀ x ∈ S, x ≠ 0)
    (sub : ∀ x ∈ S, normalizedPoint x ∈ X)
    (square_inj : Set.InjOn (fun x : ℝ => x^2) (S : Set ℝ))
    (mate : ∃ a ∈ S, normalizedPoint (-a) ∈ X) :
    HasDistinctCircumradii (points S) := by
  intro T hTS T' hT'S hT hT' hne r cr cr'
  obtain ⟨A, haS, rfl⟩ := lift_subpoints hTS
  obtain ⟨B, hbS, rfl⟩ := lift_subpoints hT'S
  have hA : A.card = 3 := by simpa [points] using hT
  have hB : B.card = 3 := by simpa [points] using hT'
  have hab : A ≠ B := fun h => hne (congrArg points h)
  have product_sq := circle_product_of_collision four haS hbS hA hB hab no_zero square_inj cr cr'
  have sign : (∏ x ∈ S, x) = 1 ∨ (∏ x ∈ S, x) = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using product_sq)
  rcases sign with plus | minus
  · exact four_circle_forces_product_ne_one hnc four no_zero sub plus
  · obtain ⟨a, ha, hmate⟩ := mate
    have not_mem : -a ∉ S := by
      intro hna
      have eq : -a = a := square_inj hna ha (by ring)
      exact no_zero a ha (by linarith only [eq])
    have not_mem_erase : -a ∉ S.erase a := fun h => not_mem (mem_of_mem_erase h)
    let flipped := insert (-a) (S.erase a)
    have count : flipped.card = 4 := by
      rw [show flipped = insert (-a) (S.erase a) from rfl, card_insert_of_notMem not_mem_erase,
        card_erase_of_mem ha, four]
    have nonzero (x : ℝ) (hx : x ∈ flipped) : x ≠ 0 := by
      rcases mem_insert.mp hx with rfl | he
      · exact neg_ne_zero.mpr (no_zero a ha)
      · exact no_zero x (mem_of_mem_erase he)
    have inside (x : ℝ) (hx : x ∈ flipped) : normalizedPoint x ∈ X := by
      rcases mem_insert.mp hx with rfl | he
      · exact hmate
      · exact sub x (mem_of_mem_erase he)
    have prod_flip : (∏ x ∈ flipped, x) = 1 := by
      rw [show flipped = insert (-a) (S.erase a) from rfl, prod_insert not_mem_erase, neg_mul]
      rw [mul_prod_erase S (fun x : ℝ => x) ha, minus, neg_neg]
    exact four_circle_forces_product_ne_one hnc count nonzero inside prod_flip

private theorem triple_has_circle {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ r : ℝ, OnCircleOfRadius (points {a,b,c}) r := by
  let d := (a*b*c)⁻¹
  have d_ne : d ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
  have prod : a*b*c*d = 1 := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hc)
  obtain ⟨r, p, hp⟩ := circle_of_product_one ha hb hc d_ne prod
  refine ⟨r, p, fun y hy => hp y ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  simp only [mem_insert, mem_singleton] at hx
  exact mem_map.mpr ⟨x, by rcases hx with rfl | rfl | rfl <;> simp, rfl⟩

/-- An antipodal pair among four parameters always repeats a circumradius. -/
theorem not_distinct_radii_with_antipodal_pair {S : Finset ℝ} (four : S.card = 4)
    (no_zero : ∀ x ∈ S, x ≠ 0) {a : ℝ} (ha : a ∈ S) (hna : -a ∈ S) :
    ¬HasDistinctCircumradii (points S) := by
  have a_ne : a ≠ -a := fun h => no_zero a ha (by linarith only [h])
  have pair_inside : ({a,-a} : Finset ℝ) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hna)
  have two : (S \ {a,-a}).card = 2 := by
    rw [card_sdiff_of_subset pair_inside, four, card_pair a_ne]
  obtain ⟨b,c,hbc,hrest⟩ := card_eq_two.mp two
  have b_mem : b ∈ S \ {a,-a} := by rw [hrest]; simp
  have c_mem : c ∈ S \ {a,-a} := by rw [hrest]; simp
  obtain ⟨hb, hb_out⟩ := mem_sdiff.mp b_mem
  obtain ⟨hc, hc_out⟩ := mem_sdiff.mp c_mem
  have hab : a ≠ b := fun h => hb_out (by simp [← h])
  have hac : a ≠ c := fun h => hc_out (by simp [← h])
  have hnab : -a ≠ b := fun h => hb_out (by simp [← h])
  have hnac : -a ≠ c := fun h => hc_out (by simp [← h])
  have sz (x : ℝ) (hx : x ≠ b) (hy : x ≠ c) : (points {x,b,c}).card = 3 := by
    change (({x,b,c} : Finset ℝ).map pointEmbedding).card = 3
    rw [card_map]
    simp [hx,hy,hbc]
  have contained (x : ℝ) (hx : x ∈ S) : points {x,b,c} ⊆ points S := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨z, insert_subset hx (insert_subset hb (singleton_subset_iff.mpr hc)) hz, rfl⟩
  have different : points {a,b,c} ≠ points {-a,b,c} := by
    intro eq
    have pre : ({a,b,c} : Finset ℝ) = {-a,b,c} := map_injective pointEmbedding eq
    have a_in : a ∈ ({-a,b,c} : Finset ℝ) := by rw [← pre]; simp
    simp [a_ne,hab,hac] at a_in
  obtain ⟨r, p, hp⟩ := triple_has_circle (no_zero a ha) (no_zero b hb) (no_zero c hc)
  obtain ⟨s, q, hq⟩ := triple_has_circle (no_zero (-a) hna) (no_zero b hb) (no_zero c hc)
  have onP (x : ℝ) (hx : x ∈ ({a,b,c} : Finset ℝ)) : dist (normalizedPoint x) p = r :=
    hp _ (mem_map.mpr ⟨x,hx,rfl⟩)
  have onQ (x : ℝ) (hx : x ∈ ({-a,b,c} : Finset ℝ)) : dist (normalizedPoint x) q = s :=
    hq _ (mem_map.mpr ⟨x,hx,rfl⟩)
  have eP := radiusScore_of_plane_circle (no_zero a ha) (no_zero b hb) (no_zero c hc)
    hab hac hbc (onP a (by simp)) (onP b (by simp)) (onP c (by simp))
  have eQ := radiusScore_of_plane_circle (no_zero (-a) hna) (no_zero b hb) (no_zero c hc)
    hnab hnac hbc (onQ (-a) (by simp)) (onQ b (by simp)) (onQ c (by simp))
  have eQ' : 4*s^2 = radiusScore (a^2) (b^2) (c^2) := by simpa using eQ
  have er : r = s := same_distance_of_squares
    (by rw [← onP a (by simp)]; exact dist_nonneg)
    (by rw [← onQ (-a) (by simp)]; exact dist_nonneg)
    (by linarith only [eP, eQ'])
  intro good
  have matching : OnCircleOfRadius (points {-a,b,c}) r := by
    rw [er]
    exact ⟨q,hq⟩
  exact good _ (contained a ha) _ (contained (-a) hna) (sz a hab hac) (sz (-a) hnab hnac)
    different r ⟨p,hp⟩ matching


def classOf (thirdPair : Bool) (i : Fin 6) : Fin 4 :=
  if thirdPair then ![0, 0, 1, 1, 2, 2] i else ![0, 0, 1, 1, 2, 3] i

private def partner (i : Fin 6) : Fin 6 := ![1, 0, 3, 2, 5, 4] i

private abbrev paired (thirdPair : Bool) (i : Fin 6) : Prop := i.val < 4 ∨ thirdPair = true

private def negative (thirdPair : Bool) (i : Fin 6) : Bool :=
  decide (i = 1 ∨ i = 3 ∨ (thirdPair = true ∧ i = 5))

noncomputable def signedLabel (thirdPair : Bool) (values : Fin 4 → ℝ) (i : Fin 6) : ℝ :=
  if negative thirdPair i then -values (classOf thirdPair i) else values (classOf thirdPair i)

private theorem signedLabel_sq (thirdPair : Bool) (values : Fin 4 → ℝ) (i : Fin 6) :
    (signedLabel thirdPair values i)^2 = (values (classOf thirdPair i))^2 := by
  unfold signedLabel
  split <;> simp

private theorem partner_class :
    ∀ (thirdPair : Bool) (i : Fin 6), paired thirdPair i →
      classOf thirdPair (partner i) = classOf thirdPair i := by decide

private theorem partner_negative :
    ∀ (thirdPair : Bool) (i : Fin 6), paired thirdPair i →
      negative thirdPair (partner i) = !(negative thirdPair i) := by decide

private theorem signedLabel_partner (thirdPair : Bool) (values : Fin 4 → ℝ)
    (i : Fin 6) (hi : paired thirdPair i) :
    signedLabel thirdPair values (partner i) = -signedLabel thirdPair values i := by
  unfold signedLabel
  rw [partner_class thirdPair i hi, partner_negative thirdPair i hi]
  cases negative thirdPair i <;> simp

private theorem eq_or_partner :
    ∀ (thirdPair : Bool) (i j : Fin 6), classOf thirdPair i = classOf thirdPair j →
       i = j ∨ (paired thirdPair i ∧ partner i = j) := by decide

private abbrev hasPair (thirdPair : Bool) (Q : Finset (Fin 6)) : Prop :=
  ∃ i ∈ Q, paired thirdPair i ∧ partner i ∈ Q

private theorem some_paired :
    ∀ (thirdPair : Bool) (Q : Finset (Fin 6)), Q.card = 4 →
      ∃ i ∈ Q, paired thirdPair i := by decide

private theorem code_count (thirdPair : Bool) :
    (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter
      (fun Q => ¬hasPair thirdPair Q)).card = if thirdPair then 0 else 4 := by
  cases thirdPair <;> decide

private theorem signedLabel_nonzero {thirdPair : Bool} {values : Fin 4 → ℝ}
    (nonzero : ∀ i, values (classOf thirdPair i) ≠ 0) (i : Fin 6) :
    signedLabel thirdPair values i ≠ 0 := by
  unfold signedLabel
  split
  · exact neg_ne_zero.mpr (nonzero i)
  · exact nonzero i

private theorem signedLabel_injective {thirdPair : Bool} {values : Fin 4 → ℝ}
    (nonzero : ∀ i, values (classOf thirdPair i) ≠ 0)
    (squares : Set.InjOn (fun i : Fin 4 => (values i)^2) (Set.range (classOf thirdPair))) :
    Function.Injective (signedLabel thirdPair values) := by
  intro i j equal
  have eq_pow := congrArg (fun x : ℝ => x^2) equal
  change (signedLabel thirdPair values i)^2 = (signedLabel thirdPair values j)^2 at eq_pow
  rw [signedLabel_sq, signedLabel_sq] at eq_pow
  have equal_class : classOf thirdPair i = classOf thirdPair j :=
    squares (Set.mem_range_self i) (Set.mem_range_self j) eq_pow
  rcases eq_or_partner thirdPair i j equal_class with eq | ⟨hi, rfl⟩
  · exact eq
  · exfalso
    rw [signedLabel_partner thirdPair values i hi] at equal
    exact signedLabel_nonzero nonzero i (by linarith only [equal])

/-- Six normalized points with two antipodal pairs and two singleton classes have
exactly four good quadruples. With three antipodal pairs the count is zero. -/
theorem six_point_good_count
    {X : Set Plane} (no_four : NoFourConcyclic X) (thirdPair : Bool) (values : Fin 4 → ℝ)
    (nonzero : ∀ i, values (classOf thirdPair i) ≠ 0)
    (squares : Set.InjOn (fun i : Fin 4 => (values i)^2) (Set.range (classOf thirdPair)))
    (inside : ∀ i, normalizedPoint (signedLabel thirdPair values i) ∈ X) :
    let S := (Finset.univ : Finset (Fin 6)).image (fun i =>
      normalizedPoint (signedLabel thirdPair values i))
    ((S.powersetCard 4).filter HasDistinctCircumradii).card =
      if thirdPair then 0 else 4 := by
  let parameters : Fin 6 ↪ ℝ :=
    ⟨signedLabel thirdPair values, signedLabel_injective nonzero squares⟩
  let label := parameters.trans pointEmbedding
  let codes := (Finset.univ : Finset (Fin 6)).powersetCard 4
  have label_desc (i : Fin 6) : label i = normalizedPoint (signedLabel thirdPair values i) := rfl
  have image_map : (Finset.univ : Finset (Fin 6)).image (fun i =>
      normalizedPoint (signedLabel thirdPair values i)) = Finset.univ.map label := by
    ext p
    simp only [mem_image, mem_map, label_desc]
  have classify (Q : Finset (Fin 6)) (hQ : Q ∈ codes) :
      HasDistinctCircumradii (Q.map label) ↔ ¬hasPair thirdPair Q := by
    let A := Q.map parameters
    have point_map : points A = Q.map label := by
      change (Q.map parameters).map pointEmbedding = Q.map label
      rw [map_map]
    have four : A.card = 4 := (card_map _).trans (mem_powersetCard.mp hQ).2
    have no_zero (x : ℝ) (hx : x ∈ A) : x ≠ 0 := by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact signedLabel_nonzero nonzero i
    have in_X (x : ℝ) (hx : x ∈ A) : normalizedPoint x ∈ X := by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact inside i
    rw [← point_map]
    by_cases pair : hasPair thirdPair Q
    · obtain ⟨i, hi, hp, hm⟩ := pair
      exact iff_of_false (not_distinct_radii_with_antipodal_pair four no_zero
        (mem_map.mpr ⟨i, hi, rfl⟩) (mem_map.mpr ⟨partner i, hm,
          signedLabel_partner thirdPair values i hp⟩))
        (fun h => h ⟨i, hi, hp, hm⟩)
    · have sq_inj : Set.InjOn (fun x : ℝ => x^2) (A : Set ℝ) := by
        intro x hx y hy hs
        obtain ⟨i, hi, rfl⟩ := mem_map.mp (mem_coe.mp hx)
        obtain ⟨j, hj, rfl⟩ := mem_map.mp (mem_coe.mp hy)
        change (signedLabel thirdPair values i)^2 = (signedLabel thirdPair values j)^2 at hs
        have ec : classOf thirdPair i = classOf thirdPair j :=
          squares (Set.mem_range_self i) (Set.mem_range_self j)
            (by simpa only [signedLabel_sq] using hs)
        rcases eq_or_partner thirdPair i j ec with eq | ⟨hp, rfl⟩
        · rw [eq]
        · exact (pair ⟨i, hi, hp, hj⟩).elim
      obtain ⟨i, hi, hp⟩ := some_paired thirdPair Q (mem_powersetCard.mp hQ).2
      have mate : normalizedPoint (-(parameters i)) ∈ X := by
        rw [show -(parameters i) = parameters (partner i) from
          (signedLabel_partner thirdPair values i hp).symm]
        exact inside (partner i)
      exact iff_of_true
        (distinct_radii_with_antipodal_mate no_four four no_zero in_X sq_inj
          ⟨parameters i, mem_map.mpr ⟨i, hi, rfl⟩, mate⟩) pair
  dsimp only
  rw [image_map, powersetCard_map]
  change ((codes.map (mapEmbedding label).toEmbedding).filter HasDistinctCircumradii).card = _
  have filtered_eq : (codes.map (mapEmbedding label).toEmbedding).filter HasDistinctCircumradii =
      (codes.filter (fun Q => ¬hasPair thirdPair Q)).map (mapEmbedding label).toEmbedding := by
    ext q
    simp only [mem_filter, mem_map]
    constructor
    · rintro ⟨⟨Q, hQ, rfl⟩, good⟩
      exact ⟨Q, ⟨hQ, (classify Q hQ).mp good⟩, rfl⟩
    · rintro ⟨Q, ⟨hQ, no_pair⟩, rfl⟩
      exact ⟨⟨Q, hQ, rfl⟩, (classify Q hQ).mpr no_pair⟩
  rw [filtered_eq, card_map]
  exact code_count thirdPair

end Erdos827.ConicExtensions

#print axioms Erdos827.ConicExtensions.circle_of_product_one
#print axioms Erdos827.ConicExtensions.distinct_radii_with_antipodal_mate
#print axioms Erdos827.ConicExtensions.not_distinct_radii_with_antipodal_pair
#print axioms Erdos827.ConicExtensions.six_point_good_count

namespace Erdos827.ConicExtensions

open RichHyperbola (normalizedPoint radiusScore_of_plane_circle)

/-- If one point has an antipodal mate outside the quad, the four signed parameters
cannot have product of squared values equal to one. -/
theorem product_square_ne_one_with_unused_antipode {X : Set Plane} (hnc : NoFourConcyclic X)
    {Q : Finset ℝ} (four : Q.card = 4)
    (no_zero : ∀ x ∈ Q, x ≠ 0) (inside : ∀ x ∈ Q, normalizedPoint x ∈ X)
    (mate : ∃ a ∈ Q, -a ∉ Q ∧ normalizedPoint (-a) ∈ X) :
    (∏ x ∈ Q, x)^2 ≠ 1 := by
  intro eq
  have sign : (∏ x ∈ Q, x) = 1 ∨ (∏ x ∈ Q, x) = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using eq)
  rcases sign with plus | minus
  · exact four_circle_forces_product_ne_one hnc four no_zero inside plus
  · obtain ⟨a, ha, outside, exists_in_X⟩ := mate
    have outside_erase : -a ∉ Q.erase a := fun h => outside (mem_of_mem_erase h)
    let switched := insert (-a) (Q.erase a)
    have switched_four : switched.card = 4 := by
      change (insert (-a) (Q.erase a)).card = 4
      rw [card_insert_of_notMem outside_erase, card_erase_of_mem ha, four]
    have switched_nonzero (x : ℝ) (hx : x ∈ switched) : x ≠ 0 := by
      rcases mem_insert.mp hx with rfl | h
      · exact neg_ne_zero.mpr (no_zero a ha)
      · exact no_zero _ (mem_of_mem_erase h)
    have switched_inside (x : ℝ) (hx : x ∈ switched) : normalizedPoint x ∈ X := by
      rcases mem_insert.mp hx with rfl | h
      · exact exists_in_X
      · exact inside _ (mem_of_mem_erase h)
    have product : (∏ x ∈ switched, x) = 1 := by
      change (∏ x ∈ insert (-a) (Q.erase a), x) = 1
      rw [prod_insert outside_erase, neg_mul, mul_prod_erase Q (fun x : ℝ => x) ha,
        minus, neg_neg]
    exact four_circle_forces_product_ne_one hnc switched_four switched_nonzero
      switched_inside product

/-- In a quartet with an unused antipodal mate, a radius collision can only
exchange an antipodal pair. Its remaining chord is fixed by that pair. -/
theorem collision_replaces_antipodes {X : Set Plane} (hnc : NoFourConcyclic X)
    {Q : Finset ℝ} (four : Q.card = 4)
    (no_zero : ∀ x ∈ Q, x ≠ 0) (inside : ∀ x ∈ Q, normalizedPoint x ∈ X)
    (mate : ∃ a ∈ Q, -a ∉ Q ∧ normalizedPoint (-a) ∈ X)
    {A B : Finset ℝ} (a_inside : A ⊆ Q) (b_inside : B ⊆ Q)
    (a_three : A.card = 3) (b_three : B.card = 3) (different : A ≠ B)
    {r : ℝ} (onA : OnCircleOfRadius (points A) r) (onB : OnCircleOfRadius (points B) r) :
    ∃ c ∈ A \ B, ∃ d ∈ B \ A, d = -c := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl,rfl,rfl⟩ :=
    parameter_triples four a_inside b_inside a_three b_three different
  have ha := no_zero a (by simp)
  have hb := no_zero b (by simp)
  have hc := no_zero c (by simp)
  have hd := no_zero d (by simp)
  obtain ⟨p,hp⟩ := onA
  obtain ⟨q,hq⟩ := onB
  have fromA (x : ℝ) (hx : x ∈ ({a,b,c} : Finset ℝ)) :
      dist (normalizedPoint x) p = r := hp _ (mem_map.mpr ⟨x,hx,rfl⟩)
  have fromB (x : ℝ) (hx : x ∈ ({a,b,d} : Finset ℝ)) :
      dist (normalizedPoint x) q = r := hq _ (mem_map.mpr ⟨x,hx,rfl⟩)
  have eqA := radiusScore_of_plane_circle ha hb hc hab hac hbc
    (fromA a (by simp)) (fromA b (by simp)) (fromA c (by simp))
  have eqB := radiusScore_of_plane_circle ha hb hd hab had hbd
    (fromB a (by simp)) (fromB b (by simp)) (fromB d (by simp))
  have same_sq : c^2 = d^2 := by
    by_contra unequal
    have product := shared_edge_score (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
      (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hd) unequal (eqA.symm.trans eqB)
    apply product_square_ne_one_with_unused_antipode hnc four no_zero inside mate
    simp only [prod_insert (show a ∉ ({b,c,d} : Finset ℝ) by simp [hab,hac,had]),
      prod_insert (show b ∉ ({c,d} : Finset ℝ) by simp [hbc,hbd]),
      prod_insert (show c ∉ ({d} : Finset ℝ) by simp [hcd]), prod_singleton]
    linear_combination product
  have negative : c = -d := (sq_eq_sq_iff_eq_or_eq_neg.mp same_sq).resolve_left hcd
  refine ⟨c, by simp [hac.symm,hbc.symm,hcd], d, by simp [had.symm,hbd.symm,hcd.symm], ?_⟩
  rw [negative, neg_neg]

/-- The two triangles in a collision are determined by the only antipodal
pair inside a quad when another member has an antipode outside it. -/
theorem unique_collision_with_one_antipodal_pair {X : Set Plane} (hnc : NoFourConcyclic X)
    {Q : Finset ℝ} (four : Q.card = 4)
    (no_zero : ∀ x ∈ Q, x ≠ 0) (inside : ∀ x ∈ Q, normalizedPoint x ∈ X)
    (mate : ∃ a ∈ Q, -a ∉ Q ∧ normalizedPoint (-a) ∈ X)
    {a : ℝ} (only_pair : ∀ x ∈ Q, -x ∈ Q → x = a ∨ x = -a)
    {A B : Finset ℝ} (a_inside : A ⊆ Q) (b_inside : B ⊆ Q)
    (a_three : A.card = 3) (b_three : B.card = 3) (different : A ≠ B)
    {r : ℝ} (onA : OnCircleOfRadius (points A) r) (onB : OnCircleOfRadius (points B) r) :
    (A = Q.erase a ∧ B = Q.erase (-a)) ∨ (A = Q.erase (-a) ∧ B = Q.erase a) := by
  obtain ⟨c, hc, d, hd, equality⟩ := collision_replaces_antipodes hnc four no_zero inside mate
    a_inside b_inside a_three b_three different onA onB
  have cQ := a_inside (mem_sdiff.mp hc).1
  have dQ := b_inside (mem_sdiff.mp hd).1
  have A_eq : A = Q.erase d := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hd).2 (h ▸ hx),a_inside hx⟩
    · rw [card_erase_of_mem dQ, four, a_three]
  have B_eq : B = Q.erase c := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h ▸ hx),b_inside hx⟩
    · rw [card_erase_of_mem cQ, four, b_three]
  have mate_inside : -c ∈ Q := by simpa only [equality] using dQ
  rcases only_pair c cQ mate_inside with eq | eq
  · right
    rw [equality, eq] at A_eq
    rw [eq] at B_eq
    exact ⟨A_eq,B_eq⟩
  · left
    rw [equality, eq, neg_neg] at A_eq
    rw [eq] at B_eq
    exact ⟨A_eq,B_eq⟩

end Erdos827.ConicExtensions

#print axioms Erdos827.ConicExtensions.product_square_ne_one_with_unused_antipode
#print axioms Erdos827.ConicExtensions.collision_replaces_antipodes
#print axioms Erdos827.ConicExtensions.unique_collision_with_one_antipodal_pair
