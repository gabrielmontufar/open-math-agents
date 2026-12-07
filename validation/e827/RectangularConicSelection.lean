module

public import RectangularConicNormalization
public import RectangularHyperbolaCertificateBridge
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

@[expose] public section

namespace RichHyperbola

def onCircleOfRadius (S : Finset Plane) (r : ℝ) : Prop :=
  ∃ c : Plane, ∀ p ∈ S, dist p c = r

def hasDistinctCircumradii (S : Finset Plane) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, U.card = 3 → V.card = 3 → U ≠ V →
    ∀ r : ℝ, onCircleOfRadius U r → ¬ onCircleOfRadius V r

def fiveIndices (s : Five) : Finset ℕ := {s.a, s.b, s.c, s.d, s.e}
private def triangleIndices (n : ℕ) : Finset ℕ := {n/49, n/7%7, n%7}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem finite_index_certificate :
    (fiveSets.all fun s => decide ((fiveIndices s).card = 5 ∧
      (∀ i ∈ fiveIndices s, i < 7) ∧
      ((triplesOf s).map triangleIndices).toFinset = (fiveIndices s).powersetCard 3)) = true := by
  decide +kernel

/-- Among the first `k` ordered squared coordinates, select five whose
encoded triangles have distinct scores. -/
def NormalizedScoreSelector (k : ℕ) : Prop :=
  ∀ x : ℕ → ℝ, (∀ {i j}, i < j → j < k → x i < x j) → (∀ i < k, 1 ≤ x i) →
    ∃ s ∈ fiveSets, (∀ i ∈ fiveIndices s, i < k) ∧ Rainbow (codedScore x) s

theorem seven_score_selector : NormalizedScoreSelector 7 := by
  intro x increasing hone
  obtain ⟨s, hs, hRainbow⟩ := seven_normalized_scores_rainbow increasing hone
  have finite := of_decide_eq_true (List.all_eq_true.mp finite_index_certificate s hs)
  exact ⟨s, hs, finite.2.1, hRainbow⟩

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

private theorem select_above_one {U : Finset Plane} {T : Plane → Plane} {scale : ℝ} {k : ℕ}
    (hk : 0 < k) (solve : NormalizedScoreSelector k) (hcard : k ≤ U.card) (hscale : 0 < scale)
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
  have hscores : k ≤ scores.card := by rwa [hsCard]
  obtain ⟨K, hK, hKcard⟩ := Finset.exists_subset_card_eq hscores
  let order := K.orderEmbOfFin hKcard
  have witness (i : Fin k) : ∃ p ∈ U, ((T p) 0)^2 = order i :=
    Finset.mem_image.mp (hK (K.orderEmbOfFin_mem hKcard i))
  let point (i : Fin k) := Classical.choose (witness i)
  have point_mem (i : Fin k) : point i ∈ U := (Classical.choose_spec (witness i)).1
  have point_square (i : Fin k) : ((T (point i)) 0)^2 = order i :=
    (Classical.choose_spec (witness i)).2
  let get (n : ℕ) := if h : n < k then point ⟨n, h⟩ else point ⟨0, hk⟩
  let t (n : ℕ) := (T (get n)) 0
  have get_mem (n : ℕ) (hn : n < k) : get n ∈ U := by
    simpa only [get, dif_pos hn] using point_mem ⟨n, hn⟩
  have increasing {i j : ℕ} (hij : i < j) (hj : j < k) : (t i)^2 < (t j)^2 := by
    have hi := hij.trans hj
    simp only [t, get, dif_pos hi, dif_pos hj, point_square]
    exact order.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨j, hj⟩ from hij)
  have hone : ∀ i < k, 1 ≤ (t i)^2 := fun i hi => hupper (get i) (get_mem i hi)
  obtain ⟨s, hs, hbounded, score_rainbow⟩ := solve (fun i => (t i)^2) increasing hone
  have hFinite := of_decide_eq_true (List.all_eq_true.mp finite_index_certificate s hs)
  obtain ⟨hfive, _, htriples⟩ := hFinite
  have triangle_bounded (n : ℕ) (hn : n ∈ triplesOf s) : n%7 < k := by
    have hTriangle : triangleIndices n ∈ (fiveIndices s).powersetCard 3 := by
      rw [← htriples]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨n, hn, rfl⟩)
    exact hbounded _ ((Finset.mem_powersetCard.mp hTriangle).1 (by simp [triangleIndices]))
  have hRainbow := normalized_radii_of_scores increasing hone hs triangle_bounded score_rainbow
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

/-- Of `2*k-1` points on a unit-product level without opposition, at least `k`
are on the same side of the threshold after a possible exchange of coordinates. -/
theorem on_unit_product_with_selector {Z : Finset Plane} {T : Plane → Plane} {scale : ℝ} {k : ℕ}
    (hk : 0 < k) (solve : NormalizedScoreSelector k)
    (hcard : 2*k-1 ≤ Z.card) (hscale : 0 < scale)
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
  have hside : k ≤ upper.card ∨ k ≤ lower.card := by omega
  rcases hside with hUp | hLow
  · have hUpper : upper ⊆ Z := Finset.filter_subset _ _
    obtain ⟨Y, hY, hN, hR⟩ := select_above_one hk solve hUp hscale hdist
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
    obtain ⟨Y, hY, hN, hR⟩ := select_above_one hk solve hLow hscale hSdist hSunit hSopp hSupper
    exact ⟨Y, fun p hp => hLower (hY hp), hN, hR⟩

/-- Thirteen points mapped to a unit-product level without opposition give five with distinct radii. -/
theorem thirteen_on_unit_product {Z : Finset Plane} {T : Plane → Plane} {scale : ℝ}
    (hcard : 13 ≤ Z.card) (hscale : 0 < scale)
    (hdist : ∀ p q, dist (T p) (T q) = scale * dist p q)
    (hunit : ∀ p ∈ Z, (T p) 0 * (T p) 1 = 1)
    (hopp : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      ¬ ((T p) 0 + (T q) 0 = 0 ∧ (T p) 1 + (T q) 1 = 0)) :
    ∃ Y ⊆ Z, Y.card = 5 ∧ hasDistinctCircumradii Y :=
  on_unit_product_with_selector (by decide : 0 < 7) seven_score_selector hcard hscale hdist hunit hopp

end RichHyperbola

#print axioms RichHyperbola.thirteen_on_unit_product

