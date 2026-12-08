import Mathlib

namespace Erdos402

/-- The largest of the integral quotients appearing in Graham's problem. -/
def maximumQuotient (A : Finset ℕ) : ℕ :=
  (A ×ˢ A).sup (fun x => x.1 / x.1.gcd x.2)

def divisorsIn (A : Finset ℕ) (pivot : ℕ) : Finset ℕ :=
  A.filter (fun a => a ∣ pivot)

def multiplesIn (A : Finset ℕ) (pivot : ℕ) : Finset ℕ :=
  A.filter (fun a => pivot ∣ a)

private theorem quotient_pos {a b : ℕ} (ha : a ≠ 0) (hba : b ∣ a) : 0 < a / b := by
  apply Nat.pos_of_ne_zero
  intro hz
  exact ha (by simpa only [hz, Nat.zero_mul] using (Nat.div_mul_cancel hba).symm)

private theorem exists_ge_card_of_positive_injOn {s : Finset ℕ} (hs : s.Nonempty)
    (f : ℕ → ℕ) (hpos : ∀ a ∈ s, 0 < f a) (hinj : Set.InjOn f ↑s) :
    ∃ a ∈ s, s.card ≤ f a := by
  by_contra! h
  have hsub : s.image f ⊆ Finset.Icc 1 (s.card - 1) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hf := hpos a ha
    have hfa := h a ha
    exact Finset.mem_Icc.mpr ⟨hf, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  have hp := Finset.card_pos.mpr hs
  omega

private theorem complement_injOn {pivot : ℕ} (hp : pivot ≠ 0) :
    Set.InjOn (fun a : ℕ => pivot / a) {a | a ∣ pivot} := by
  intro a ha b hb hab
  change pivot / a = pivot / b at hab
  apply mul_left_cancel₀ (ne_of_gt (quotient_pos hp ha))
  calc
    pivot / a * a = pivot := Nat.div_mul_cancel ha
    _ = pivot / b * b := (Nat.div_mul_cancel hb).symm
    _ = pivot / a * b := by rw [hab]

private theorem divide_injOn (pivot : ℕ) :
    Set.InjOn (fun a : ℕ => a / pivot) {a | pivot ∣ a} := by
  intro a ha b hb hab
  change a / pivot = b / pivot at hab
  calc
    a = a / pivot * pivot := (Nat.div_mul_cancel ha).symm
    _ = b / pivot * pivot := by rw [hab]
    _ = b := Nat.div_mul_cancel hb

private theorem cross_quotient {a pivot b : ℕ} (ha : a ≠ 0) (hap : a ∣ pivot)
    (hpb : pivot ∣ b) : b / b.gcd a = (b / pivot) * (pivot / a) := by
  have hab := hap.trans hpb
  have hgcd : b.gcd a = a :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hab dvd_rfl)
  rw [hgcd]
  apply mul_right_cancel₀ ha
  calc
    b / a * a = b := Nat.div_mul_cancel hab
    _ = (b / pivot) * pivot := (Nat.div_mul_cancel hpb).symm
    _ = ((b / pivot) * (pivot / a)) * a := by
      rw [Nat.mul_assoc, Nat.div_mul_cancel hap]

/-- A quotient between the two sides of a pivot is at least the product of their sizes.
    Elements incomparable with the pivot do not affect this bound. -/
theorem exists_quotient_ge_divisor_multiple_product (A : Finset ℕ) {pivot : ℕ}
    (hp : pivot ∈ A) (hzero : 0 ∉ A) :
    ∃ a ∈ A, ∃ b ∈ A, (divisorsIn A pivot).card * (multiplesIn A pivot).card ≤
      a / a.gcd b := by
  have hpzero : pivot ≠ 0 := fun h => hzero (h ▸ hp)
  have hpD : pivot ∈ divisorsIn A pivot := Finset.mem_filter.mpr ⟨hp, dvd_rfl⟩
  have hpU : pivot ∈ multiplesIn A pivot := Finset.mem_filter.mpr ⟨hp, dvd_rfl⟩
  obtain ⟨b, hb, hD⟩ := exists_ge_card_of_positive_injOn ⟨pivot, hpD⟩ (fun a => pivot / a)
    (fun a ha => quotient_pos hpzero (Finset.mem_filter.mp ha).2)
    (fun a ha b hb h => complement_injOn hpzero (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 h)
  obtain ⟨a, ha, hU⟩ := exists_ge_card_of_positive_injOn ⟨pivot, hpU⟩ (fun a => a / pivot)
    (fun a ha => quotient_pos (fun h => hzero (h ▸ (Finset.mem_filter.mp ha).1))
      (Finset.mem_filter.mp ha).2)
    (fun a ha b hb h => divide_injOn pivot (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h)
  obtain ⟨haA, hpa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbA, hbp⟩ := Finset.mem_filter.mp hb
  refine ⟨a, haA, b, hbA, ?_⟩
  rw [cross_quotient (fun h => hzero (h ▸ hbA)) hbp hpa, Nat.mul_comm (a / pivot) (pivot / b)]
  exact Nat.mul_le_mul hD hU

private theorem card_divisors_add_card_multiples (A : Finset ℕ) {pivot : ℕ}
    (hp : pivot ∈ A) (hcomp : ∀ a ∈ A, a ∣ pivot ∨ pivot ∣ a) :
    (divisorsIn A pivot).card + (multiplesIn A pivot).card = A.card + 1 := by
  have hu : divisorsIn A pivot ∪ multiplesIn A pivot = A := by
    ext x
    simp only [Finset.mem_union, divisorsIn, multiplesIn, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      exact (hcomp x h).elim (fun hd => Or.inl ⟨h, hd⟩) (fun hd => Or.inr ⟨h, hd⟩)
  have hi : divisorsIn A pivot ∩ multiplesIn A pivot = {pivot} := by
    ext x
    simp only [Finset.mem_inter, divisorsIn, multiplesIn, Finset.mem_filter,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hd⟩, ⟨_, hm⟩⟩
      exact Nat.dvd_antisymm hd hm
    · rintro rfl
      exact ⟨⟨hp, dvd_rfl⟩, ⟨hp, dvd_rfl⟩⟩
  simpa only [hu, hi, Finset.card_singleton] using
    (Finset.card_union_add_card_inter (divisorsIn A pivot) (multiplesIn A pivot)).symm

private theorem card_product_eq_add (A : Finset ℕ) {pivot : ℕ}
    (hp : pivot ∈ A) (hcomp : ∀ a ∈ A, a ∣ pivot ∨ pivot ∣ a) :
    (divisorsIn A pivot).card * (multiplesIn A pivot).card =
      A.card + ((divisorsIn A pivot).card - 1) * ((multiplesIn A pivot).card - 1) := by
  let d := (divisorsIn A pivot).card
  let m := (multiplesIn A pivot).card
  have hD : 0 < d := Finset.card_pos.mpr ⟨pivot, Finset.mem_filter.mpr ⟨hp, dvd_rfl⟩⟩
  have hM : 0 < m := Finset.card_pos.mpr ⟨pivot, Finset.mem_filter.mpr ⟨hp, dvd_rfl⟩⟩
  have hadd : d + m = A.card + 1 := card_divisors_add_card_multiples A hp hcomp
  have hD' : (d - 1) + 1 = d := by omega
  have hM' : (m - 1) + 1 = m := by omega
  change d * m = A.card + (d - 1) * (m - 1)
  have hprod : d * m + 1 = d + m + (d - 1) * (m - 1) := calc
    _ = ((d - 1) + 1) * ((m - 1) + 1) + 1 := by rw [hD', hM']
    _ = ((d - 1) + 1) + ((m - 1) + 1) + (d - 1) * (m - 1) := by ring
    _ = _ := by rw [hD', hM']
  omega

/-- Graham's bound for any positive finite set with a divisibility-comparable pivot. -/
theorem graham_bound_of_comparable_pivot (A : Finset ℕ) {pivot : ℕ} (hp : pivot ∈ A)
    (hzero : 0 ∉ A) (hcomp : ∀ a ∈ A, a ∣ pivot ∨ pivot ∣ a) :
    ∃ a ∈ A, ∃ b ∈ A, (a.gcd b : ℚ) ≤ (a / A.card : ℚ) := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_quotient_ge_divisor_multiple_product A hp hzero
  rw [card_product_eq_add A hp hcomp] at hab
  have hquot : A.card ≤ a / a.gcd b := (Nat.le_add_right _ _).trans hab
  have hmul : A.card * a.gcd b ≤ a := by
    calc
      _ ≤ (a / a.gcd b) * a.gcd b := Nat.mul_le_mul_right _ hquot
      _ = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  refine ⟨a, ha, b, hb, (le_div_iff₀ ?_).mpr ?_⟩
  · exact_mod_cast Finset.card_pos.mpr (show A.Nonempty from ⟨pivot, hp⟩)
  · exact_mod_cast (show a.gcd b * A.card ≤ a by simpa [Nat.mul_comm] using hmul)

private theorem quotient_le_maximum {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) : a / a.gcd b ≤ maximumQuotient A :=
  Finset.le_sup (s := A ×ˢ A) (f := fun x => x.1 / x.1.gcd x.2)
    (show (a, b) ∈ A ×ˢ A from Finset.mem_product.mpr ⟨ha, hb⟩)

/-- At equality a comparable pivot is a common divisor or a common multiple. -/
theorem comparable_pivot_extreme_at_equality (A : Finset ℕ) {pivot : ℕ} (hp : pivot ∈ A)
    (hzero : 0 ∉ A) (hcomp : ∀ a ∈ A, a ∣ pivot ∨ pivot ∣ a)
    (heq : maximumQuotient A = A.card) :
    (∀ a ∈ A, pivot ∣ a) ∨ (∀ a ∈ A, a ∣ pivot) := by
  obtain ⟨a, ha, b, hb, hcross⟩ := exists_quotient_ge_divisor_multiple_product A hp hzero
  have hle := quotient_le_maximum ha hb
  rw [heq] at hle
  rw [card_product_eq_add A hp hcomp] at hcross
  have hz : ((divisorsIn A pivot).card - 1) * ((multiplesIn A pivot).card - 1) = 0 := by
    omega
  have hpD : pivot ∈ divisorsIn A pivot := Finset.mem_filter.mpr ⟨hp, dvd_rfl⟩
  have hpM : pivot ∈ multiplesIn A pivot := Finset.mem_filter.mpr ⟨hp, dvd_rfl⟩
  rcases Nat.mul_eq_zero.mp hz with hD | hM
  · have hDp := Finset.card_pos.mpr (show (divisorsIn A pivot).Nonempty from ⟨pivot, hpD⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (divisorsIn A pivot).card = 1 by omega)
    have hpx : pivot = x := by simpa [hx] using hpD
    left
    intro y hy
    rcases hcomp y hy with hd | hd
    · have hDy : y ∈ divisorsIn A pivot := Finset.mem_filter.mpr ⟨hy, hd⟩
      have hyx : y = x := by simpa [hx] using hDy
      simpa [hyx, hpx] using (dvd_rfl : x ∣ x)
    · exact hd
  · have hMp := Finset.card_pos.mpr (show (multiplesIn A pivot).Nonempty from ⟨pivot, hpM⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (multiplesIn A pivot).card = 1 by omega)
    have hpx : pivot = x := by simpa [hx] using hpM
    right
    intro y hy
    rcases hcomp y hy with hd | hd
    · exact hd
    · have hMy : y ∈ multiplesIn A pivot := Finset.mem_filter.mpr ⟨hy, hd⟩
      have hyx : y = x := by simpa [hx] using hMy
      simpa [hyx, hpx] using (dvd_rfl : x ∣ x)

private theorem maximum_le_card_of_graham_condition (A : Finset ℕ)
    (hne : A.Nonempty) (hzero : 0 ∉ A)
    (hbound : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    maximumQuotient A ≤ A.card := by
  apply Finset.sup_le
  intro ab hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hcard : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hg : 0 < ab.1.gcd ab.2 :=
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (fun h => hzero (h ▸ ha)))
  have hq := (div_le_iff₀ hcard).mp (hbound ab.1 ha ab.2 hb)
  have ht : ab.1 ≤ ab.1.gcd ab.2 * A.card := by exact_mod_cast hq
  apply le_of_mul_le_mul_right _ hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.mul_comm A.card]
  exact ht

private theorem quotientImage_eq_interval {A : Finset ℕ} (f : ℕ → ℕ)
    (h : ∀ a ∈ A, 0 < f a ∧ f a ≤ A.card) (hinj : Set.InjOn f ↑A) :
    A.image f = Finset.Icc 1 A.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr (h a ha)
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega

private theorem complement_complement {a pivot : ℕ} (hp : pivot ≠ 0) (ha : a ∣ pivot) :
    pivot / (pivot / a) = a := by
  have hq : pivot / a ∣ pivot := ⟨a, (Nat.div_mul_cancel ha).symm⟩
  apply mul_right_cancel₀ (ne_of_gt (quotient_pos hp ha))
  calc
    pivot / (pivot / a) * (pivot / a) = pivot := Nat.div_mul_cancel hq
    _ = (pivot / a) * a := (Nat.div_mul_cancel ha).symm
    _ = a * (pivot / a) := Nat.mul_comm _ _

private theorem normalized_common_divisor_case (A : Finset ℕ) {pivot : ℕ}
    (hp : pivot ∈ A) (hzero : 0 ∉ A) (hnorm : A.gcd id = 1)
    (hdiv : ∀ a ∈ A, pivot ∣ a) (hbound : maximumQuotient A ≤ A.card) :
    A = Finset.Icc 1 A.card := by
  have hg : pivot ∣ A.gcd id := Finset.dvd_gcd hdiv
  rw [hnorm] at hg
  have hpone : pivot = 1 := Nat.dvd_antisymm hg (one_dvd _)
  subst pivot
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have hq := (quotient_le_maximum ha hp).trans hbound
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => hzero (h ▸ ha))
    exact Finset.mem_Icc.mpr ⟨ha0, by simpa using hq⟩
  · rw [Nat.card_Icc]
    omega

private theorem normalized_common_multiple_case (A : Finset ℕ) {pivot : ℕ}
    (hp : pivot ∈ A) (hzero : 0 ∉ A) (hnorm : A.gcd id = 1)
    (hdiv : ∀ a ∈ A, a ∣ pivot) (hbound : maximumQuotient A ≤ A.card) :
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) := by
  have hp0 : pivot ≠ 0 := fun h => hzero (h ▸ hp)
  have hImage : A.image (pivot / ·) = Finset.Icc 1 A.card := by
    apply quotientImage_eq_interval
    · intro a ha
      have hgg : pivot.gcd a = a :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd (hdiv a ha) dvd_rfl)
      have hq := (quotient_le_maximum hp ha).trans hbound
      exact ⟨quotient_pos hp0 (hdiv a ha), by simpa only [hgg] using hq⟩
    · intro a ha b hb hab
      exact complement_injOn hp0 (hdiv a ha) (hdiv b hb) hab
  let L := (Finset.Icc 1 A.card).lcm id
  have hL : L ∣ pivot := by
    apply Finset.lcm_dvd
    intro j hj
    rw [← hImage] at hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨a, (Nat.div_mul_cancel (hdiv a ha)).symm⟩
  obtain ⟨k, hk⟩ := hL
  have hkgcd : k ∣ A.gcd id := by
    apply Finset.dvd_gcd
    intro a ha
    have hqa : pivot / a ∈ Finset.Icc 1 A.card := by
      rw [← hImage]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hqL : pivot / a ∣ L := Finset.dvd_lcm hqa
    obtain ⟨t, ht⟩ := hqL
    refine ⟨t, ?_⟩
    change a = k * t
    apply mul_left_cancel₀ (ne_of_gt (quotient_pos hp0 (hdiv a ha)))
    calc
      pivot / a * a = pivot := Nat.div_mul_cancel (hdiv a ha)
      _ = L * k := hk
      _ = (pivot / a * t) * k := by rw [ht]
      _ = pivot / a * (k * t) := by ring
  rw [hnorm] at hkgcd
  have hkone : k = 1 := Nat.dvd_antisymm hkgcd (one_dvd _)
  have hpL : pivot = L := by simpa [hkone] using hk
  change A = (Finset.Icc 1 A.card).image (L / ·)
  rw [← hpL, ← hImage]
  ext a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨pivot / a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      complement_complement hp0 (hdiv a ha)⟩
  · intro ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    simpa only [complement_complement hp0 (hdiv b hb)] using hb

/-- The exact normalized equality classification for sets with a comparable pivot.
    The exceptional set in the general classification has no such pivot. -/
theorem normalized_equality_of_comparable_pivot (A : Finset ℕ) {pivot : ℕ}
    (hp : pivot ∈ A) (hzero : 0 ∉ A) (hnorm : A.gcd id = 1)
    (hcomp : ∀ a ∈ A, a ∣ pivot ∨ pivot ∣ a)
    (hbound : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
      A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) := by
  have hle := maximum_le_card_of_graham_condition A ⟨pivot, hp⟩ hzero hbound
  obtain ⟨a, ha, b, hb, hab⟩ := exists_quotient_ge_divisor_multiple_product A hp hzero
  rw [card_product_eq_add A hp hcomp] at hab
  have hge : A.card ≤ maximumQuotient A :=
    ((Nat.le_add_right _ _).trans hab).trans (quotient_le_maximum ha hb)
  exact (comparable_pivot_extreme_at_equality A hp hzero hcomp (Nat.le_antisymm hle hge)).elim
    (fun h => Or.inl (normalized_common_divisor_case A hp hzero hnorm h hle))
    (fun h => Or.inr (normalized_common_multiple_case A hp hzero hnorm h hle))

end Erdos402

#print axioms Erdos402.exists_quotient_ge_divisor_multiple_product
#print axioms Erdos402.graham_bound_of_comparable_pivot
#print axioms Erdos402.comparable_pivot_extreme_at_equality
#print axioms Erdos402.normalized_equality_of_comparable_pivot
