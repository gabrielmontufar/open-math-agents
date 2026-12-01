import OMAReductions.R_oeis_a096021_R1
import Mathlib

/-! The order class number and primitive counts give a finite bound in each residue.
The remaining computation only needs those bounded ranges. -/

namespace OMA.R_oeis_a096021_R1_H2_R1

open OMA.S_oeis_a096021

private def limitForResidue (m : ℕ) : ℕ :=
  match m % 8 with
  | 1 => 352753
  | 2 => 310018
  | 3 => 662803
  | 5 => 282613
  | 6 => 288502
  | _ => 0

/-- The class-number census bounds the search in each eligible residue. -/
def H1 : Prop := ∀ m : ℕ, ¬ 4 ∣ m → m % 8 ≠ 7 → 1 ≤ r m → r m ≤ 30 →
  m ≤ limitForResidue m

/-- The finite search supplies the extremal bound for each representation count. -/
def H2 : Prop := ∀ m : ℕ, m ≤ limitForResidue m → ¬ 4 ∣ m → 1 ≤ r m → r m ≤ 30 →
  m ≤ vals.getD (r m - 1) 0

section

private theorem square_residue (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [pow_two, Nat.mul_mod]
  have hx : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hx with h | h | h | h | h | h | h | h <;> norm_num [h]

private theorem no_seven {m : ℕ} (hpositive : 1 ≤ r m) : m % 8 ≠ 7 := by
  intro hseven
  unfold r at hpositive
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpositive
  obtain ⟨_, _, _, heq⟩ := Finset.mem_filter.mp ht
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  have h := congrArg (fun n : ℕ => n % 8) heq
  change (a ^ 2 + b ^ 2 + c ^ 2) % 8 = m % 8 at h
  rw [Nat.add_mod (a ^ 2 + b ^ 2) (c ^ 2) 8, Nat.add_mod (a ^ 2) (b ^ 2) 8, hseven] at h
  rcases square_residue a with ha | ha | ha <;> rcases square_residue b with hb | hb | hb <;>
    rcases square_residue c with hc | hc | hc <;> norm_num [ha, hb, hc] at h

end

theorem main : H1 → H2 → OMA.R_oeis_a096021_R1.H2 := by
  intro bound finite n hn hn30 m hm
  change ¬ 4 ∣ m ∧ r m = n at hm
  rcases hm with ⟨notFour, rfl⟩
  exact finite m (bound m notFour (no_seven hn) hn hn30) notFour hn hn30

end OMA.R_oeis_a096021_R1_H2_R1

namespace OMA.A096021Packed

open scoped BigOperators

private def moment (weight : ℕ → ℕ) (power n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (weight i) ^ power

private def pairs (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, weight j * moment weight 1 j

private def triples (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, weight k * pairs weight k

private theorem moment_succ (weight : ℕ → ℕ) (power n : ℕ) :
    moment weight power (n + 1) = moment weight power n + weight n ^ power := by
  simp only [moment, Finset.sum_range_succ]

private theorem pairs_succ (weight : ℕ → ℕ) (n : ℕ) :
    pairs weight (n + 1) = pairs weight n + weight n * moment weight 1 n := by
  simp only [pairs, Finset.sum_range_succ]

private theorem triples_succ (weight : ℕ → ℕ) (n : ℕ) :
    triples weight (n + 1) = triples weight n + weight n * pairs weight n := by
  simp only [triples, Finset.sum_range_succ]

private theorem square_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 2 = moment weight 2 n + 2 * pairs weight n := by
  induction n with
  | zero => simp [moment, pairs]
  | succ n ih =>
    rw [moment_succ weight 1, moment_succ weight 2, pairs_succ, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 2 =
          moment weight 1 n ^ 2 + 2 * (weight n * moment weight 1 n) +
            weight n ^ 2 := by ring
      _ = _ := by rw [ih]; ring

private theorem cube_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 3 + 2 * moment weight 3 n =
      3 * moment weight 1 n * moment weight 2 n + 6 * triples weight n := by
  induction n with
  | zero => simp [moment, triples]
  | succ n ih =>
    rw [moment_succ weight 1, moment_succ weight 2, moment_succ weight 3,
      triples_succ, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 3 + 2 * (moment weight 3 n + weight n ^ 3) =
          (moment weight 1 n ^ 3 + 2 * moment weight 3 n) +
            3 * weight n * moment weight 1 n ^ 2 +
            3 * weight n ^ 2 * moment weight 1 n + 3 * weight n ^ 3 := by ring
      _ = _ := by rw [ih, square_moment weight n]; ring

/-- Store a block of square monomials relative to its least exponent. -/
private def squareBlock (multiplier bound : ℕ) : ℕ → ℕ → ℕ
  | 0, first => if first < bound then 1 else 0
  | depth + 1, first =>
    let middle := first + 2 ^ depth
    let offset := 24 * multiplier * ((middle + 1) ^ 2 - (first + 1) ^ 2)
    squareBlock multiplier bound depth first +
      (squareBlock multiplier bound depth middle <<< offset)

private def squareSeries (multiplier : ℕ) : ℕ :=
  squareBlock multiplier 814 10 0 <<< (24 * multiplier)

private def consecutiveSlots (first step count : ℕ) : ℕ :=
  let stride := 24 * step
  ((((1 : ℕ) <<< (stride * count)) - 1) /
    (((1 : ℕ) <<< stride) - 1)) <<< (24 * first)

private def residueBounds : List (ℕ × ℕ) :=
  [(1, 352753), (2, 310018), (3, 662803), (5, 282613), (6, 288502)]

private def forbiddenSlots (maximum : ℕ) : ℕ :=
  residueBounds.foldl (fun mask (residue, limit) =>
    let lower := maximum + 1
    let first := lower + (residue + 8 - lower % 8) % 8
    if first ≤ limit then
      mask ||| (consecutiveSlots first 8 ((limit - first) / 8 + 1) <<< 23)
    else mask) 0

private def checkIndex (numerator repeated index : ℕ) : Bool :=
  let target := 6 * (index + 1)
  let guard := 2 ^ (23 : ℕ)
  let atLeast := numerator + (guard - target) * repeated
  let strictlyAbove := numerator + (guard - target - 1) * repeated
  ((atLeast ^^^ strictlyAbove) &&&
    forbiddenSlots (OMA.S_oeis_a096021.vals.getD index 0)) == 0

private def checkAll : Bool :=
  let s1 := squareSeries 1
  let s2 := squareSeries 2
  let s3 := squareSeries 3
  let numerator := s1 ^ 3 + 2 * s3 - 3 * s1 * s2
  let repeated := consecutiveSlots 0 1 662804
  (List.range 30).all (checkIndex numerator repeated)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked_masks : checkAll = true := by decide +kernel

end OMA.A096021Packed

namespace OMA.A096021Packed

open scoped BigOperators

private def packDigits (base : ℕ) (digit : ℕ → ℕ) (length : ℕ) : ℕ :=
  ∑ i ∈ Finset.range length, digit i * base ^ i

private theorem packDigits_succ (base : ℕ) (digit : ℕ → ℕ) (length : ℕ) :
    packDigits base digit (length + 1) =
      digit 0 + base * packDigits base (fun i => digit (i + 1)) length := by
  unfold packDigits
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm (digit 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ']
  ring

private theorem extract_digit (base : ℕ) (basePositive : 0 < base)
    (digit : ℕ → ℕ) (length index : ℕ) (within : index < length)
    (small : ∀ j < length, digit j < base) :
    (packDigits base digit length / base ^ index) % base = digit index := by
  induction length generalizing digit index with
  | zero => omega
  | succ length ih =>
    have firstSmall := small 0 (Nat.zero_lt_succ _)
    rw [packDigits_succ]
    cases index with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt firstSmall
    | succ index =>
      have remove :
          (digit 0 + base * packDigits base (fun i => digit (i + 1)) length) / base =
            packDigits base (fun i => digit (i + 1)) length := by
        rw [Nat.add_mul_div_left _ _ basePositive, Nat.div_eq_of_lt firstSmall, zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, remove]
      exact ih (fun i => digit (i + 1)) index (by omega) (fun i hi => small (i + 1) (by omega))

private theorem packDigits_add (base : ℕ) (f g : ℕ → ℕ) (length : ℕ) :
    packDigits base (fun i => f i + g i) length =
      packDigits base f length + packDigits base g length := by
  simp only [packDigits, add_mul, Finset.sum_add_distrib]

private theorem packDigits_mul (base multiplier : ℕ) (digit : ℕ → ℕ) (length : ℕ) :
    packDigits base (fun i => multiplier * digit i) length =
      multiplier * packDigits base digit length := by
  simp only [packDigits, Finset.mul_sum, mul_assoc]

private theorem get_slot_bit (x i : ℕ) :
    (x / (2 ^ 24 : ℕ) ^ i % 2 ^ 24).testBit 23 = x.testBit (24 * i + 23) := by
  rw [show (2 ^ 24 : ℕ) ^ i = 2 ^ (24 * i) by rw [pow_mul]]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [Nat.add_comm]

private theorem mask_ne_zero (a b mask i : ℕ)
    (slotA : a / (2 ^ 24 : ℕ) ^ i % 2 ^ 24 = 2 ^ 23)
    (slotB : b / (2 ^ 24 : ℕ) ^ i % 2 ^ 24 = 2 ^ 23 - 1)
    (marked : mask.testBit (24 * i + 23) = true) :
    ((a ^^^ b) &&& mask) ≠ 0 := by
  have aBit : a.testBit (24 * i + 23) = true := by
    rw [← get_slot_bit a i, slotA]
    decide
  have bBit : b.testBit (24 * i + 23) = false := by
    rw [← get_slot_bit b i, slotB]
    decide
  intro hzero
  have bit := congrArg (fun x : ℕ => x.testBit (24 * i + 23)) hzero
  simp [Nat.testBit_and, Nat.testBit_xor, aBit, bBit, marked] at bit

private theorem power_geometric (q length : ℕ) (positive : 0 < q) :
    q ^ length = (q - 1) * (∑ i ∈ Finset.range length, q ^ i) + 1 := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hq : q = 1 + (q - 1) := by omega
    calc
      q ^ length * q = q ^ length * (1 + (q - 1)) :=
        congrArg (q ^ length * ·) hq
      _ = q ^ length + (q - 1) * q ^ length := by ring
      _ = ((q - 1) * (∑ i ∈ Finset.range length, q ^ i) + 1) +
          (q - 1) * q ^ length :=
        congrArg (· + (q - 1) * q ^ length) ih
      _ = _ := by ring

private theorem geometric_quotient (q length : ℕ) (large : 1 < q) :
    (q ^ length - 1) / (q - 1) = ∑ i ∈ Finset.range length, q ^ i := by
  apply Nat.div_eq_of_eq_mul_right (show 0 < q - 1 by omega)
  rw [power_geometric q length (by omega), Nat.add_sub_cancel]

private theorem consecutiveSlots_eq_sum (first step count : ℕ) (stepPositive : 0 < step) :
    consecutiveSlots first step count =
      ∑ j ∈ Finset.range count, (2 ^ 24 : ℕ) ^ (first + step * j) := by
  have growth : 1 < (2 : ℕ) ^ (24 * step) := by
    exact one_lt_pow₀ (by decide) (by omega)
  simp only [consecutiveSlots, Nat.shiftLeft_eq, one_mul]
  rw [pow_mul, geometric_quotient _ _ growth, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 ^ (24 * step * j) : ℕ)]
  congr 1
  simp [Nat.mul_assoc]

private theorem squareBlock_eq_sum (multiplier bound depth first : ℕ) :
    squareBlock multiplier bound depth first =
      ∑ j ∈ Finset.range (2 ^ depth),
        if first + j < bound then
          (2 : ℕ) ^ (24 * multiplier * ((first + j + 1) ^ 2 - (first + 1) ^ 2))
        else 0 := by
  induction depth generalizing first with
  | zero => simp [squareBlock]
  | succ depth ih =>
    rw [squareBlock, ih first, ih (first + 2 ^ depth)]
    rw [show (2 : ℕ) ^ (depth + 1) = 2 ^ depth + 2 ^ depth by rw [pow_succ]; omega,
      Finset.sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [← add_assoc]
    by_cases inside : first + 2 ^ depth + j < bound
    · simp only [if_pos inside]
      have low : (first + 1) ^ 2 ≤ (first + 2 ^ depth + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have high : (first + 2 ^ depth + 1) ^ 2 ≤ (first + 2 ^ depth + j + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have offset :
          ((first + 2 ^ depth + j + 1) ^ 2 - (first + 2 ^ depth + 1) ^ 2) +
              ((first + 2 ^ depth + 1) ^ 2 - (first + 1) ^ 2) =
            (first + 2 ^ depth + j + 1) ^ 2 - (first + 1) ^ 2 := by omega
      rw [← pow_add, ← Nat.mul_add, offset]
    · simp [inside, ← add_assoc]

private theorem squareSeries_eq_moment (multiplier : ℕ) :
    squareSeries multiplier =
      moment (fun i => (2 ^ 24 : ℕ) ^ ((i + 1) ^ 2)) multiplier 814 := by
  simp only [squareSeries, squareBlock_eq_sum, Nat.shiftLeft_eq, Finset.sum_mul,
    zero_add, one_pow, moment]
  have hfilter : (Finset.range (2 ^ 10)).filter (fun j => j < 814) = Finset.range 814 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    norm_num <;> omega
  calc
    _ = ∑ j ∈ Finset.range (2 ^ 10),
        if j < 814 then ((2 ^ 24 : ℕ) ^ ((j + 1) ^ 2)) ^ multiplier else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases inside : j < 814
      · simp only [if_pos inside]
        have low : 1 ≤ (j + 1) ^ 2 := by
          simpa only [one_pow] using Nat.pow_le_pow_left (show 1 ≤ j + 1 by omega) 2
        have exponent :
            24 * multiplier * ((j + 1) ^ 2 - 1) + 24 * multiplier =
              24 * ((j + 1) ^ 2 * multiplier) := by
          calc
            _ = 24 * multiplier * (((j + 1) ^ 2 - 1) + 1) := by ring
            _ = _ := by rw [Nat.sub_add_cancel low]; ring
        rw [← pow_add, exponent, pow_mul, pow_mul]
      · simp [inside]
    _ = _ := by rw [← Finset.sum_filter, hfilter]

end OMA.A096021Packed

namespace OMA.A096021Packed

open scoped BigOperators

private abbrev TripleIndex := Σ _ : ℕ, Σ _ : ℕ, ℕ

/-- The indices of a strictly increasing triple, stored in reverse order. -/
private def tripleIndices : Finset TripleIndex :=
  (Finset.range 814).sigma (fun k => (Finset.range k).sigma (fun j => Finset.range j))

private def squaredTotal (t : TripleIndex) : ℕ :=
  (t.2.2 + 1) ^ 2 + (t.2.1 + 1) ^ 2 + (t.1 + 1) ^ 2

private def fiberCount (m : ℕ) : ℕ :=
  (tripleIndices.filter (fun t => squaredTotal t = m)).card

private abbrev length : ℕ := 3 * 814 ^ 2 + 1

private theorem mem_tripleIndices (t : TripleIndex) :
    t ∈ tripleIndices ↔ t.1 < 814 ∧ t.2.1 < t.1 ∧ t.2.2 < t.2.1 := by
  simp only [tripleIndices, Finset.mem_sigma, Finset.mem_range]

private theorem total_lt_length (t : TripleIndex) (ht : t ∈ tripleIndices) :
    squaredTotal t < length := by
  obtain ⟨hk, hj, hi⟩ := (mem_tripleIndices t).mp ht
  have hc : (t.1 + 1) ^ 2 ≤ 814 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hb : (t.2.1 + 1) ^ 2 ≤ 814 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ha : (t.2.2 + 1) ^ 2 ≤ 814 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp [squaredTotal, length]
  omega

private theorem fiberCount_le (m : ℕ) : fiberCount m ≤ 814 ^ 2 := by
  have hcard : ((Finset.range 814) ×ˢ (Finset.range 814)).card = 814 ^ 2 := by
    simp [Finset.card_product, pow_two]
  rw [← hcard, fiberCount]
  refine Finset.card_le_card_of_injOn (fun t : TripleIndex => (t.1, t.2.1)) ?_ ?_
  · intro t ht
    obtain ⟨hk, hj, _⟩ := (mem_tripleIndices t).mp (Finset.mem_filter.mp ht).1
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hk, hj.trans hk⟩
  · rintro ⟨k, j, i⟩ ht ⟨k', j', i'⟩ hu heq
    have hk : k = k' := congrArg Prod.fst heq
    have hj : j = j' := congrArg Prod.snd heq
    subst k'
    subst j'
    have ht' := (Finset.mem_filter.mp ht).2
    have hu' := (Finset.mem_filter.mp hu).2
    dsimp [squaredTotal] at ht' hu'
    have hi : i = i' := by
      rcases lt_trichotomy i i' with lt | eq | gt
      · have h : (i + 1) ^ 2 < (i' + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
      · exact eq
      · have h : (i' + 1) ^ 2 < (i + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
    subst i'
    rfl

private theorem fiberCount_eq_r {m : ℕ} (hm : m ≤ 662803) :
    fiberCount m = OMA.S_oeis_a096021.r m := by
  unfold fiberCount OMA.S_oeis_a096021.r
  refine Finset.card_bij (fun t _ => (t.2.2 + 1, t.2.1 + 1, t.1 + 1)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨inside, total⟩ := Finset.mem_filter.mp ht
    obtain ⟨hk, hj, hi⟩ := (mem_tripleIndices t).mp inside
    have hc := Nat.le_mul_self (t.1 + 1)
    rw [← pow_two] at hc
    dsimp [squaredTotal] at total
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      by omega, by omega, total⟩
  · rintro ⟨k, j, i⟩ _ ⟨k', j', i'⟩ _ heq
    have hi : i + 1 = i' + 1 := congrArg Prod.fst heq
    have hj : j + 1 = j' + 1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) heq
    have hk : k + 1 = k' + 1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) heq
    have hi' : i = i' := by omega
    have hj' : j = j' := by omega
    have hk' : k = k' := by omega
    subst i'
    subst j'
    subst k'
    rfl
  · rintro ⟨a, b, c⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
    obtain ⟨⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩, hab, hbc, total⟩ := hz
    have bound : c ≤ 814 := by
      by_contra! large
      have larger : 815 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    refine ⟨⟨c - 1, b - 1, a - 1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_tripleIndices, squaredTotal]
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]
      exact ⟨⟨by omega, by omega, by omega⟩, total⟩
    · change (a - 1 + 1, b - 1 + 1, c - 1 + 1) = (a, b, c)
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]

private theorem fiber_weight_sum :
    packDigits (2 ^ 24) fiberCount length =
      ∑ t ∈ tripleIndices, (2 ^ 24 : ℕ) ^ squaredTotal t := by
  have maps : ∀ t ∈ tripleIndices, squaredTotal t ∈ Finset.range length :=
    fun t ht => Finset.mem_range.mpr (total_lt_length t ht)
  unfold packDigits
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun t => (2 ^ 24 : ℕ) ^ squaredTotal t)]
  apply Finset.sum_congr rfl
  intro m hm
  calc
    fiberCount m * (2 ^ 24 : ℕ) ^ m =
        ∑ _t ∈ tripleIndices.filter (fun t => squaredTotal t = m), (2 ^ 24 : ℕ) ^ m := by
      simp [fiberCount, nsmul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]

private theorem triple_weight_sum :
    (∑ t ∈ tripleIndices, (2 ^ 24 : ℕ) ^ squaredTotal t) =
      triples (fun i => (2 ^ 24 : ℕ) ^ ((i + 1) ^ 2)) 814 := by
  simp only [tripleIndices, Finset.sum_sigma, triples, pairs, moment, pow_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  simp [squaredTotal, pow_add, mul_comm, mul_left_comm, mul_assoc]

private def packedNumber : ℕ :=
  squareSeries 1 ^ 3 + 2 * squareSeries 3 - 3 * squareSeries 1 * squareSeries 2

private theorem packedNumber_eq_digits :
    packedNumber = packDigits (2 ^ 24) (fun m => 6 * fiberCount m) length := by
  rw [packDigits_mul, fiber_weight_sum, triple_weight_sum, packedNumber,
    squareSeries_eq_moment 1, squareSeries_eq_moment 2, squareSeries_eq_moment 3]
  rw [cube_moment, Nat.add_sub_cancel_left]

end OMA.A096021Packed
