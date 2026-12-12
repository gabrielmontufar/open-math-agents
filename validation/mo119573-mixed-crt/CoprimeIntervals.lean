import Mathlib

/-!
# Clustering multiples of pairwise coprime moduli

A mixed-radix expansion makes each possible layer of multiples
independent of one digit. The Chinese remainder theorem then puts
all the moduli in a common interval with few occupied positions.
-/

open scoped BigOperators

noncomputable section

namespace MO119573

abbrev Digits {L : ℕ} (B : Fin L → ℕ) := ∀ i : Fin L, Fin (B i)

def place {L : ℕ} (B : Fin L → ℕ) (i : Fin L) : ℕ :=
  ∏ j : Fin L, if j < i then B j else 1

def value {L : ℕ} (B : Fin L → ℕ) (d : Digits B) : ℕ :=
  ∑ i : Fin L, (d i).val * place B i

private theorem place_zero {L : ℕ} (B : Fin (L + 1) → ℕ) : place B 0 = 1 := by
  simp [place]

private theorem place_succ {L : ℕ} (B : Fin (L + 1) → ℕ) (i : Fin L) :
    place B i.succ = B 0 * place (fun j => B j.succ) i := by
  rw [place, Fin.prod_univ_succ]
  simp [place]

/-- Every integer below the product of the bases has a mixed-radix expansion.
The bases are allowed to equal one. -/
theorem exists_digits {L : ℕ} (B : Fin L → ℕ) (hb : ∀ j, 0 < B j)
    (u : ℕ) (hu : u < ∏ j, B j) : ∃ d : Digits B, value B d = u := by
  induction L generalizing u with
  | zero =>
    have hlt : u < 1 := by simpa using hu
    have hzero : u = 0 := by omega
    exact ⟨fun i => Fin.elim0 i, by simp [value, hzero]⟩
  | succ L ih =>
    let T : Fin L → ℕ := fun j => B j.succ
    have hu' : u / B 0 < ∏ j, T j := by
      apply (Nat.div_lt_iff_lt_mul (hb 0)).2
      simpa [Fin.prod_univ_succ, T, mul_comm] using hu
    obtain ⟨tail, htail⟩ := ih T (fun i => hb i.succ) (u / B 0) hu'
    let head : Fin (B 0) := ⟨u % B 0, Nat.mod_lt _ (hb 0)⟩
    let d : Digits B := Fin.cases (motive := fun j => Fin (B j)) head tail
    refine ⟨d, ?_⟩
    change value B d = u
    calc
      value B d = u % B 0 + B 0 * value T tail := by
        rw [value, Fin.sum_univ_succ]
        simp only [d, Fin.cases_zero, Fin.cases_succ, place_zero, place_succ,
          T, head, mul_one, value, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = u := by rw [htail, Nat.mod_add_div]

private def mass {L : ℕ} (B : Fin L → ℕ) (d : Digits B) (i : Fin L) : ℤ :=
  ((d i).val : ℤ) * (place B i : ℤ)

private theorem mass_nonneg {L : ℕ} (B : Fin L → ℕ) (d : Digits B) (i : Fin L) :
    0 ≤ mass B d i := by
  unfold mass
  positivity

private theorem sum_mass {L : ℕ} (B : Fin L → ℕ) (d : Digits B) :
    ∑ i, mass B d i = (value B d : ℤ) := by
  simp [mass, value]

def weight {L : ℕ} (B : Fin L → ℕ) (d : Digits B) : ℤ :=
  ∑ i : Fin L, (i.val : ℤ) * mass B d i

theorem weight_bounds {L : ℕ} (B : Fin L → ℕ) (d : Digits B) :
    0 ≤ weight B d ∧ weight B d ≤ ((L : ℤ) - 1) * (value B d : ℤ) := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (mass_nonneg B d i))
  · calc
      weight B d ≤ ∑ i : Fin L, ((L : ℤ) - 1) * mass B d i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (by have h := i.isLt; omega) (mass_nonneg B d i)
      _ = ((L : ℤ) - 1) * (value B d : ℤ) := by rw [← Finset.mul_sum, sum_mass]

def projection {L : ℕ} (B : Fin L → ℕ) (j : Fin L) (d : Digits B) : ℤ :=
  ∑ i : Fin L, ((j.val : ℤ) - (i.val : ℤ)) * mass B d i

theorem projection_identity {L : ℕ} (B : Fin L → ℕ) (j : Fin L) (d : Digits B) :
    projection B j d = (j.val : ℤ) * (value B d : ℤ) - weight B d := by
  rw [projection, weight, ← sum_mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem projection_update {L : ℕ} (B : Fin L → ℕ) (j : Fin L)
    (d : Digits B) (d' : Fin (B j)) :
    projection B j (Function.update d j d') = projection B j d := by
  unfold projection
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp
  · simp [mass, Function.update_of_ne h]

/-- The number of independently variable digit tuples after erasing digit j. -/
def layerBudget {L : ℕ} (B : Fin L → ℕ) (j : Fin L) : ℕ :=
  ∏ i ∈ Finset.univ.erase j, B i

private def zeroDigit {L : ℕ} (B : Fin L → ℕ) (hb : ∀ i, 0 < B i) (i : Fin L) :
    Fin (B i) := ⟨0, hb i⟩

private def digitBox {L : ℕ} (B : Fin L → ℕ) (hb : ∀ i, 0 < B i) (j : Fin L) :
    Finset (Digits B) :=
  Fintype.piFinset (fun i => if i = j then {zeroDigit B hb i} else Finset.univ)

private theorem card_digitBox {L : ℕ} (B : Fin L → ℕ) (hb : ∀ i, 0 < B i) (j : Fin L) :
    (digitBox B hb j).card = layerBudget B j := by
  rw [digitBox, Fintype.card_piFinset]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [if_pos (rfl : j = j), if_true, Finset.card_singleton, mul_one, layerBudget]
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]

private theorem update_mem_digitBox {L : ℕ} (B : Fin L → ℕ) (hb : ∀ i, 0 < B i)
    (j : Fin L) (d : Digits B) : Function.update d j (zeroDigit B hb j) ∈ digitBox B hb j := by
  apply Fintype.mem_piFinset.2
  intro i
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

private def layer {L : ℕ} (B : Fin L → ℕ) (hb : ∀ i, 0 < B i)
    (x A P : ℤ) (j : Fin L) : Finset ℤ :=
  (digitBox B hb j).image (fun d => x + A + (j.val : ℤ) * P + projection B j d)

theorem layer_card_bound {L : ℕ} (B : Fin L → ℕ) (hb : ∀ i, 0 < B i)
    (x A P : ℤ) (j : Fin L) : (layer B hb x A P j).card ≤ layerBudget B j := by
  rw [← card_digitBox B hb j]
  exact Finset.card_image_le

private theorem projection_mem_layer {L : ℕ} (B : Fin L → ℕ) (hb : ∀ i, 0 < B i)
    (x A P : ℤ) (j : Fin L) (d : Digits B) :
    x + A + (j.val : ℤ) * P + projection B j d ∈ layer B hb x A P j := by
  apply Finset.mem_image.2
  refine ⟨Function.update d j (zeroDigit B hb j), update_mem_digitBox B hb j d, ?_⟩
  rw [projection_update]

private theorem indices_in_interval (H P L A u W j : ℤ)
    (hP : 0 < P) (hu : 0 ≤ u) (hA : A = H - L * P + 1) (hAP : A ≤ P)
    (hW₀ : 0 ≤ W) (hW : W ≤ (L - 1) * u)
    (hin : 0 < A - W + j * (P + u) ∧ A - W + j * (P + u) ≤ H) :
    0 ≤ j ∧ j < L := by
  have hpu : 0 ≤ P + u := by omega
  constructor
  · by_contra! h
    have ht := mul_le_mul_of_nonneg_right (by omega : j ≤ -1) hpu
    simp only [neg_mul, one_mul] at ht
    omega
  · by_contra! h
    have ht := mul_le_mul_of_nonneg_right h hpu
    rw [mul_add] at ht
    rw [sub_mul, one_mul] at hW
    omega

private theorem chinese_remainder_int (S : Finset ℕ) (r : ℕ → ℤ)
    (hn : ∀ p ∈ S, p ≠ 0) (hcop : Set.Pairwise (↑S : Set ℕ) Nat.Coprime) :
    ∃ x : ℕ, x < ∏ p ∈ S, p ∧ ∀ p ∈ S, (x : ℤ) ≡ r p [ZMOD (p : ℤ)] := by
  let a (p : ℕ) : ℕ := (r p % (p : ℤ)).toNat
  let x := Nat.chineseRemainderOfFinset a id S hn hcop
  refine ⟨x, Nat.chineseRemainderOfFinset_lt_prod a id hn hcop, ?_⟩
  intro p hp
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hn p hp
  have ha : (a p : ℤ) = r p % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp')
  have hc := Int.natCast_modEq_iff.mpr (x.2 p hp)
  rw [ha] at hc
  exact hc.trans (Int.mod_modEq _ _)

/-- The positions in an integer interval occupied by at least one modulus. -/
def occupied (S : Finset ℕ) (x : ℤ) (H : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Ioc x (x + (H : ℤ))).filter (fun y => ∃ p ∈ S, (p : ℤ) ∣ y)

private theorem occupied_subset_layers (P H L : ℕ) (hP : 0 < P)
    (hlast : H < (L + 1) * P) (B : Fin L → ℕ) (hb : ∀ i, 0 < B i)
    (S : Finset ℕ) (hlo : ∀ p ∈ S, P ≤ p) (x : ℕ)
    (d : ℕ → Digits B) (hd : ∀ p ∈ S, value B (d p) = p - P)
    (A : ℤ) (hA : A = (H : ℤ) - (L : ℤ) * (P : ℤ) + 1)
    (hmod : ∀ p ∈ S, (x : ℤ) ≡ -(A - weight B (d p)) [ZMOD (p : ℤ)]) :
    occupied S x H ⊆ Finset.univ.biUnion (layer B hb x A P) := by
  classical
  have hlt : (H : ℤ) < ((L : ℤ) + 1) * (P : ℤ) := by exact_mod_cast hlast
  have hAP : A ≤ (P : ℤ) := by
    rw [add_mul, one_mul] at hlt
    omega
  intro y hy
  obtain ⟨hyI, p, hp, hdiv⟩ := Finset.mem_filter.1 hy
  obtain ⟨hylo, hyhi⟩ := Finset.mem_Ioc.1 hyI
  have hchange := (Int.modEq_zero_iff_dvd.mpr hdiv).sub (hmod p hp)
  rw [zero_sub, neg_neg] at hchange
  obtain ⟨j, hj⟩ := Int.modEq_iff_add_fac.mp hchange.symm
  have hpC : (P : ℤ) + ((p - P : ℕ) : ℤ) = (p : ℤ) := by
    exact_mod_cast Nat.add_sub_of_le (hlo p hp)
  have hweight₀ := (weight_bounds B (d p)).1
  have hweight := (weight_bounds B (d p)).2
  rw [hd p hp] at hweight
  have hin : 0 < A - weight B (d p) + j * ((P : ℤ) + ((p - P : ℕ) : ℤ)) ∧
      A - weight B (d p) + j * ((P : ℤ) + ((p - P : ℕ) : ℤ)) ≤ (H : ℤ) := by
    rw [hpC, mul_comm j, ← hj]
    exact ⟨by omega, by omega⟩
  obtain ⟨hj₀, hjL⟩ := indices_in_interval H P L A (↑(p - P : ℕ))
    (weight B (d p)) j (by exact_mod_cast hP) (Int.natCast_nonneg _) hA hAP hweight₀ hweight hin
  have hjC : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
  let k : Fin L := ⟨j.toNat, by omega⟩
  have hkC : (k.val : ℤ) = j := hjC
  have hyForm : y = (x : ℤ) + A + (k.val : ℤ) * (P : ℤ) + projection B k (d p) := by
    rw [projection_identity, hd p hp, hkC]
    rw [← hpC] at hj
    linarith only [hj]
  apply Finset.mem_biUnion.2
  refine ⟨k, Finset.mem_univ _, ?_⟩
  rw [hyForm]
  exact projection_mem_layer B hb x A P k (d p)

/-- A canonical CRT representative produces an interval whose occupied
positions are bounded by the sum of the mixed-radix layer budgets.
The number of layers must be the quotient of H by the lower modulus bound. -/
theorem exists_mixed_radix_interval (P H : ℕ) (hP : 0 < P)
    (B : Fin (H / P) → ℕ) (hb : ∀ i, 0 < B i) (S : Finset ℕ)
    (hcop : Set.Pairwise (↑S : Set ℕ) Nat.Coprime)
    (hlo : ∀ p ∈ S, P ≤ p) (hspan : ∀ p ∈ S, p - P < ∏ i, B i) :
    ∃ x : ℕ, x < ∏ p ∈ S, p ∧ (occupied S x H).card ≤ ∑ j, layerBudget B j := by
  classical
  let L := H / P
  have hlast : H < (L + 1) * P := (Nat.div_lt_iff_lt_mul hP).1 (Nat.lt_succ_self _)
  have hex (p : ℕ) (hp : p ∈ S) := exists_digits B hb (p - P) (hspan p hp)
  let d (p : ℕ) : Digits B :=
    if hp : p ∈ S then Classical.choose (hex p hp) else zeroDigit B hb
  have hd (p : ℕ) (hp : p ∈ S) : value B (d p) = p - P := by
    simpa [d, hp] using Classical.choose_spec (hex p hp)
  let A : ℤ := (H : ℤ) - (L : ℤ) * (P : ℤ) + 1
  obtain ⟨x, hx, hm⟩ := chinese_remainder_int S (fun p => -(A - weight B (d p)))
    (fun p hp => by have h := hlo p hp; omega) hcop
  refine ⟨x, hx, ?_⟩
  calc
    (occupied S x H).card ≤ (Finset.univ.biUnion (layer B hb x A P)).card :=
      Finset.card_le_card (occupied_subset_layers P H L hP hlast B hb S hlo x d hd A rfl hm)
    _ ≤ ∑ j, (layer B hb x A P j).card := Finset.card_biUnion_le
    _ ≤ ∑ j, layerBudget B j := Finset.sum_le_sum (fun j _ => layer_card_bound B hb x A P j)

theorem uniform_layer_budget (L B : ℕ) :
    (∑ j : Fin L, layerBudget (fun _ => B) j) = L * B ^ (L - 1) := by
  simp [layerBudget, Finset.prod_const, Finset.card_erase_of_mem]

theorem occupied_empty_of_short (P H : ℕ) (hHP : H < P) (S : Finset ℕ)
    (hlo : ∀ p ∈ S, P ≤ p) : occupied S 0 H = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro y hy
  obtain ⟨hyI, p, hp, hdiv⟩ := Finset.mem_filter.1 hy
  obtain ⟨hylo, hyhi⟩ := Finset.mem_Ioc.1 hyI
  have hpY : (p : ℤ) ≤ y := Int.le_of_dvd hylo hdiv
  have hPp : (P : ℤ) ≤ (p : ℤ) := by exact_mod_cast hlo p hp
  have hH : (H : ℤ) < (P : ℤ) := by exact_mod_cast hHP
  omega

/-- The ordinary base B construction. It also covers H < P, where the
resulting budget is zero. -/
theorem exists_uniform_interval (P H D B : ℕ) (hP : 0 < P) (hB : 0 < B)
    (S : Finset ℕ) (hcop : Set.Pairwise (↑S : Set ℕ) Nat.Coprime)
    (hlo : ∀ p ∈ S, P ≤ p) (hhi : ∀ p ∈ S, p ≤ P + D)
    (hcapacity : P ≤ H → D + 1 ≤ B ^ (H / P)) :
    ∃ x : ℕ, x < ∏ p ∈ S, p ∧ (occupied S x H).card ≤ (H / P) * B ^ (H / P - 1) := by
  by_cases hHP : H < P
  · refine ⟨0, Finset.prod_pos (fun p hp => hP.trans_le (hlo p hp)), ?_⟩
    simp [occupied_empty_of_short P H hHP S hlo]
  · have hcap := hcapacity (le_of_not_gt hHP)
    obtain ⟨x, hx, hcard⟩ := exists_mixed_radix_interval P H hP (fun _ => B)
      (fun _ => hB) S hcop hlo
      (fun p hp => by
        have hh := hhi p hp
        have hh' : p - P < B ^ (H / P) := by omega
        simpa using hh')
    exact ⟨x, hx, by simpa only [uniform_layer_budget] using hcard⟩

def multiplesIn (p : ℕ) (x : ℤ) (H : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Ioc x (x + (H : ℤ))).filter (fun y => (p : ℤ) ∣ y)

private theorem multiplesIn_subset_occupied (S : Finset ℕ) (p : ℕ) (hp : p ∈ S)
    (x : ℤ) (H : ℕ) : multiplesIn p x H ⊆ occupied S x H := by
  classical
  intro y hy
  obtain ⟨hyI, hdvd⟩ := Finset.mem_filter.1 hy
  exact Finset.mem_filter.2 ⟨hyI, p, hp, hdvd⟩

/-- Every integer interval of length H contains at least floor(H/p)
multiples of each positive modulus p. -/
theorem multiplesIn_card_lower (p H : ℕ) (hp : 0 < p) (x : ℤ) :
    H / p ≤ (multiplesIn p x H).card := by
  let q := x / (p : ℤ)
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  have hq₀ : q * (p : ℤ) ≤ x := Int.ediv_mul_le x hp'.ne'
  have hq₁ : x < (q + 1) * (p : ℤ) := Int.lt_ediv_add_one_mul_self x hp'
  have hsize : ((H / p : ℕ) : ℤ) * (p : ℤ) ≤ (H : ℤ) := by
    exact_mod_cast Nat.div_mul_le_self H p
  let y (i : Fin (H / p)) : ℤ := (q + (i.val : ℤ) + 1) * (p : ℤ)
  have hy (i : Fin (H / p)) : y i ∈ multiplesIn p x H := by
    apply Finset.mem_filter.2
    constructor
    · apply Finset.mem_Ioc.2
      constructor
      · exact hq₁.trans_le (mul_le_mul_of_nonneg_right (by omega) hp'.le)
      · have hi : (i.val : ℤ) + 1 ≤ ((H / p : ℕ) : ℤ) := by have := i.isLt; omega
        calc
          y i ≤ (q + ((H / p : ℕ) : ℤ)) * (p : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) hp'.le
          _ ≤ x + (H : ℤ) := by rw [add_mul]; omega
    · exact dvd_mul_left _ _
  let f (i : Fin (H / p)) : ↥(multiplesIn p x H) := ⟨y i, hy i⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have hval : y i = y j := congrArg Subtype.val h
    have hq : q + (i.val : ℤ) + 1 = q + (j.val : ℤ) + 1 := mul_right_cancel₀ hp'.ne' hval
    omega
  simpa using Fintype.card_le_of_injective f hf

private theorem separation_of_common_multiples {p q : ℕ} (hcop : Nat.Coprime p q)
    {a b : ℤ} (hab : a < b) (hpa : (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b)
    (hqa : (q : ℤ) ∣ a) (hqb : (q : ℤ) ∣ b) :
    ((p * q : ℕ) : ℤ) ≤ b - a := by
  let δ := (b - a).toNat
  have hδ : (δ : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hpδ : p ∣ δ := Int.natCast_dvd_natCast.1 (by rw [hδ]; exact dvd_sub hpb hpa)
  have hqδ : q ∣ δ := Int.natCast_dvd_natCast.1 (by rw [hδ]; exact dvd_sub hqb hqa)
  have hpos : 0 < δ := by omega
  have hle : p * q ≤ δ := Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd hpδ hqδ)
  exact (show ((p * q : ℕ) : ℤ) ≤ (δ : ℤ) by exact_mod_cast hle).trans_eq hδ

/-- If no two distinct positions in the interval can be common multiples
of two moduli, each modulus contributes disjoint unordered pairs. -/
theorem occupied_pair_bound (S : Finset ℕ) (x : ℤ) (H : ℕ)
    (hcop : Set.Pairwise (↑S : Set ℕ) Nat.Coprime)
    (hgap : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → H < p * q) :
    (∑ p ∈ S, ((multiplesIn p x H).card).choose 2) ≤ ((occupied S x H).card).choose 2 := by
  classical
  let pairs (p : ℕ) := (multiplesIn p x H).powersetCard 2
  have hdisj : (↑S : Set ℕ).PairwiseDisjoint pairs := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.2
    intro s hps hqs
    obtain ⟨hps, hc⟩ := Finset.mem_powersetCard.1 hps
    have hqs := (Finset.mem_powersetCard.1 hqs).1
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hpa := Finset.mem_filter.1 (hps (by simp : a ∈ ({a, b} : Finset ℤ)))
    have hpb := Finset.mem_filter.1 (hps (by simp : b ∈ ({a, b} : Finset ℤ)))
    have hqa := Finset.mem_filter.1 (hqs (by simp : a ∈ ({a, b} : Finset ℤ)))
    have hqb := Finset.mem_filter.1 (hqs (by simp : b ∈ ({a, b} : Finset ℤ)))
    obtain ⟨ha₀, haH⟩ := Finset.mem_Ioc.1 hpa.1
    obtain ⟨hb₀, hbH⟩ := Finset.mem_Ioc.1 hpb.1
    have hH : (H : ℤ) < ((p * q : ℕ) : ℤ) := by exact_mod_cast hgap p hp q hq hpq
    rcases lt_or_gt_of_ne hab with h | h
    · have hh := separation_of_common_multiples (hcop hp hq hpq) h hpa.2 hpb.2 hqa.2 hqb.2
      omega
    · have hh := separation_of_common_multiples (hcop hp hq hpq) h hpb.2 hpa.2 hqb.2 hqa.2
      omega
  have hcover : S.biUnion pairs ⊆ (occupied S x H).powersetCard 2 := by
    intro s hs
    obtain ⟨p, hp, hps⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hps
    exact Finset.mem_powersetCard.2 ⟨hsub.trans (multiplesIn_subset_occupied S p hp x H), hcard⟩
  simpa only [Finset.card_biUnion hdisj, pairs, Finset.card_powersetCard] using
    Finset.card_le_card hcover

theorem occupied_pair_lower_bound (S : Finset ℕ) (x : ℤ) (H : ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (↑S : Set ℕ) Nat.Coprime)
    (hgap : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → H < p * q) :
    (∑ p ∈ S, (H / p).choose 2) ≤ ((occupied S x H).card).choose 2 := by
  calc
    (∑ p ∈ S, (H / p).choose 2) ≤ ∑ p ∈ S, ((multiplesIn p x H).card).choose 2 :=
      Finset.sum_le_sum (fun p hp => Nat.choose_le_choose 2 (multiplesIn_card_lower p H (hpos p hp) x))
    _ ≤ _ := occupied_pair_bound S x H hcop hgap

/-- If each modulus lies in [P,H] and H < 2P, all the moduli can be
made to occupy exactly one position. -/
theorem exists_single_occupied (P H : ℕ) (hP : 0 < P) (hPH : P ≤ H) (hH : H < 2 * P)
    (S : Finset ℕ) (hne : S.Nonempty) (hcop : Set.Pairwise (↑S : Set ℕ) Nat.Coprime)
    (hlo : ∀ p ∈ S, P ≤ p) (hhi : ∀ p ∈ S, p ≤ H) :
    ∃ x : ℕ, x < ∏ p ∈ S, p ∧ (occupied S x H).card = 1 := by
  have hLlt : H / P < 2 := (Nat.div_lt_iff_lt_mul hP).2 hH
  have hL₀ : H / P ≠ 0 := by
    intro hz
    have hh := (Nat.div_lt_iff_lt_mul hP).1 (show H / P < 1 by omega)
    omega
  have hL : H / P = 1 := le_antisymm (Nat.lt_succ_iff.mp hLlt) (Nat.pos_of_ne_zero hL₀)
  obtain ⟨x, hx, hcard⟩ := exists_uniform_interval P H H (H + 1) hP (by omega) S hcop hlo
    (fun p hp => (hhi p hp).trans (by omega)) (fun _ => by simp [hL])
  obtain ⟨p, hp⟩ := hne
  have hp₀ : 0 < p := hP.trans_le (hlo p hp)
  have hpn : 1 ≤ H / p := by
    by_contra! hz
    have hh := (Nat.div_lt_iff_lt_mul hp₀).1 hz
    have := hhi p hp
    omega
  have hbound := hpn.trans ((multiplesIn_card_lower p H hp₀ x).trans
    (Finset.card_le_card (multiplesIn_subset_occupied S p hp x H)))
  refine ⟨x, hx, le_antisymm ?_ hbound⟩
  simpa [hL] using hcard

#print axioms exists_digits
#print axioms weight_bounds
#print axioms projection_identity
#print axioms layer_card_bound
#print axioms exists_mixed_radix_interval
#print axioms uniform_layer_budget
#print axioms occupied_empty_of_short
#print axioms exists_uniform_interval
#print axioms multiplesIn_card_lower
#print axioms occupied_pair_bound
#print axioms occupied_pair_lower_bound
#print axioms exists_single_occupied

end MO119573
