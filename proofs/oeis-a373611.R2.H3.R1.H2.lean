import OMAReductions.R_oeis_a373611_R2_H3_R1

/-!
The finite part of the class 1 modulo 9 is covered by square-modulus windows
and by explicit progressions on four intervening intervals. Each row certifies
a consecutive range of quotients in a fixed residue class. The certificates
are ordinary Lean data and are checked by kernel reduction.
-/

namespace NonagonalFinite

open OMA.S_oeis_a373611 PracticalNonagonal

private theorem multiplySmall {m q : ℕ} (base : IsPractical m)
    (positive : 0 < q) (small : q ≤ m + 1) : IsPractical (m * q) := by
  have hs : m ≤ ∑ d ∈ m.divisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors_self m base.1.ne')
  exact practical_mul base positive (by omega)

private abbrev seedCount : ℕ := 10
private def seed (j : Fin seedCount) : ℕ := ![168, 252, 504, 576, 882, 1008, 1152, 1764, 2304, 3528] j
private def capacity (j : Fin seedCount) : ℕ := ![480, 728, 1560, 1651, 2223, 3224, 3315, 5187, 6643, 11115] j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem seed_valid (j : Fin seedCount) :
    IsPractical (seed j) ∧ capacity j ≤ ∑ d ∈ (seed j).divisors, d := by
  fin_cases j
  · change IsPractical 168 ∧ 480 ≤ ∑ d ∈ (168 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 24) (q := 7)
        (multiplySmall (m := 8) (q := 3)
        (practical_two_pow 3) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (168 : ℕ) = 2 ^ 3 * (3 ^ 1 * (7 ^ 1)) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 3 : ℕ).Coprime (3 ^ 1 * (7 ^ 1)) by decide)]
      rw [Nat.Coprime.sum_divisors_mul (show (3 ^ 1 : ℕ).Coprime (7 ^ 1) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide +kernel
  · change IsPractical 252 ∧ 728 ≤ ∑ d ∈ (252 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 36) (q := 7)
        (multiplySmall (m := 12) (q := 3)
        (multiplySmall (m := 4) (q := 3)
        (practical_two_pow 2) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (252 : ℕ) = 2 ^ 2 * (3 ^ 2 * (7 ^ 1)) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 2 : ℕ).Coprime (3 ^ 2 * (7 ^ 1)) by decide)]
      rw [Nat.Coprime.sum_divisors_mul (show (3 ^ 2 : ℕ).Coprime (7 ^ 1) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide +kernel
  · change IsPractical 504 ∧ 1560 ≤ ∑ d ∈ (504 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 72) (q := 7)
        (multiplySmall (m := 24) (q := 3)
        (multiplySmall (m := 8) (q := 3)
        (practical_two_pow 3) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (504 : ℕ) = 2 ^ 3 * (3 ^ 2 * (7 ^ 1)) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 3 : ℕ).Coprime (3 ^ 2 * (7 ^ 1)) by decide)]
      rw [Nat.Coprime.sum_divisors_mul (show (3 ^ 2 : ℕ).Coprime (7 ^ 1) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide +kernel
  · change IsPractical 576 ∧ 1651 ≤ ∑ d ∈ (576 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 192) (q := 3)
        (multiplySmall (m := 64) (q := 3)
        (practical_two_pow 6) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (576 : ℕ) = 2 ^ 6 * (3 ^ 2) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 6 : ℕ).Coprime (3 ^ 2) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      decide +kernel
  · change IsPractical 882 ∧ 2223 ≤ ∑ d ∈ (882 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 126) (q := 7)
        (multiplySmall (m := 18) (q := 7)
        (multiplySmall (m := 6) (q := 3)
        (multiplySmall (m := 2) (q := 3)
        (practical_two_pow 1) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (882 : ℕ) = 2 ^ 1 * (3 ^ 2 * (7 ^ 2)) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 1 : ℕ).Coprime (3 ^ 2 * (7 ^ 2)) by decide)]
      rw [Nat.Coprime.sum_divisors_mul (show (3 ^ 2 : ℕ).Coprime (7 ^ 2) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide +kernel
  · change IsPractical 1008 ∧ 3224 ≤ ∑ d ∈ (1008 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 144) (q := 7)
        (multiplySmall (m := 48) (q := 3)
        (multiplySmall (m := 16) (q := 3)
        (practical_two_pow 4) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (1008 : ℕ) = 2 ^ 4 * (3 ^ 2 * (7 ^ 1)) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 4 : ℕ).Coprime (3 ^ 2 * (7 ^ 1)) by decide)]
      rw [Nat.Coprime.sum_divisors_mul (show (3 ^ 2 : ℕ).Coprime (7 ^ 1) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide +kernel
  · change IsPractical 1152 ∧ 3315 ≤ ∑ d ∈ (1152 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 384) (q := 3)
        (multiplySmall (m := 128) (q := 3)
        (practical_two_pow 7) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (1152 : ℕ) = 2 ^ 7 * (3 ^ 2) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 7 : ℕ).Coprime (3 ^ 2) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      decide +kernel
  · change IsPractical 1764 ∧ 5187 ≤ ∑ d ∈ (1764 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 252) (q := 7)
        (multiplySmall (m := 36) (q := 7)
        (multiplySmall (m := 12) (q := 3)
        (multiplySmall (m := 4) (q := 3)
        (practical_two_pow 2) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (1764 : ℕ) = 2 ^ 2 * (3 ^ 2 * (7 ^ 2)) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 2 : ℕ).Coprime (3 ^ 2 * (7 ^ 2)) by decide)]
      rw [Nat.Coprime.sum_divisors_mul (show (3 ^ 2 : ℕ).Coprime (7 ^ 2) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide +kernel
  · change IsPractical 2304 ∧ 6643 ≤ ∑ d ∈ (2304 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 768) (q := 3)
        (multiplySmall (m := 256) (q := 3)
        (practical_two_pow 8) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (2304 : ℕ) = 2 ^ 8 * (3 ^ 2) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 8 : ℕ).Coprime (3 ^ 2) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      decide +kernel
  · change IsPractical 3528 ∧ 11115 ≤ ∑ d ∈ (3528 : ℕ).divisors, d
    constructor
    · exact multiplySmall (m := 504) (q := 7)
        (multiplySmall (m := 72) (q := 7)
        (multiplySmall (m := 24) (q := 3)
        (multiplySmall (m := 8) (q := 3)
        (practical_two_pow 3) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
    · rw [show (3528 : ℕ) = 2 ^ 3 * (3 ^ 2 * (7 ^ 2)) by decide]
      rw [Nat.Coprime.sum_divisors_mul (show (2 ^ 3 : ℕ).Coprime (3 ^ 2 * (7 ^ 2)) by decide)]
      rw [Nat.Coprime.sum_divisors_mul (show (3 ^ 2 : ℕ).Coprime (7 ^ 2) by decide)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide +kernel

private theorem practicalRemainder {m n i : ℕ} (practical : IsPractical m)
    (below : polygonal i < n) (divides : m ∣ n - polygonal i)
    (bound : n - polygonal i ≤ m * (∑ d ∈ m.divisors, d)) :
    IsRepresentable n := by
  obtain ⟨y, equality⟩ := divides
  have positive : 0 < y := by
    cases y with
    | zero =>
      simp at equality
      omega
    | succ y => exact Nat.succ_pos _
  have productBound : m * y ≤ m * (∑ d ∈ m.divisors, d) := by
    exact equality ▸ bound
  have small := Nat.le_of_mul_le_mul_left productBound practical.1
  exact ⟨m * y, i, practical_mul practical positive (by omega), by omega⟩

private theorem squareWindow (a b : ℕ) (j : Fin seedCount) (n : ℕ)
    (seedShape : seed j = 9 * (2 ^ a * 7 ^ b))
    (classNine : n % 9 = 1)
    (lower : 14 * (3 * (2 ^ a * 7 ^ b)) ^ 2 ≤ n)
    (upper : n ≤ seed j * capacity j) :
    IsRepresentable n := by
  let t := 2 ^ a * 7 ^ b
  have tPositive : 0 < t := by dsimp [t]; positivity
  have cop : t.Coprime 3 :=
    (((by decide : Nat.Coprime 3 2).pow_right a).mul_right
      ((by decide : Nat.Coprime 3 7).pow_right b)).symm
  obtain ⟨u, hu⟩ := root_two a n
  obtain ⟨v, hv⟩ := root_seven b n
  let : NeZero (2 ^ a * 7 ^ b) := ⟨tPositive.ne'⟩
  obtain ⟨z, _, hz⟩ := combine_roots (2 ^ a) (7 ^ b) u v n
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 7)) hu hv
  let x := Nat.chineseRemainder cop z 2
  have short : (x : ℕ) < 3 * t := by
    simpa only [Nat.mul_comm] using
      Nat.chineseRemainder_lt_mul cop z 2 tPositive.ne' (by decide : (3 : ℕ) ≠ 0)
  have ht : (x : ℕ) * (14 * x - 5) ≡ n [MOD t] := by
    have eq : ((x : ℕ) : ZMod t) = (z : ZMod t) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr x.property.1
    have hpoly : (x : ℕ) * (14 * x - 5) ≡ z * (14 * z - 5) [MOD t] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [cast_index t x, cast_index t z, eq]
    exact hpoly.trans hz
  have xr : (x : ℕ) % 3 = 2 := x.property.2
  have h9 : (x : ℕ) * (14 * x - 5) ≡ n [MOD 9] := by
    have residues : (x : ℕ) % 9 = 2 ∨ (x : ℕ) % 9 = 5 ∨ (x : ℕ) % 9 = 8 := by omega
    have norm : ((x : ℕ) : ZMod 9) = (((x : ℕ) % 9 : ℕ) : ZMod 9) := by
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      change (x : ℕ) % 9 = ((x : ℕ) % 9) % 9
      simp
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_index 9 x, norm]
    have nEq : (n : ZMod 9) = 1 := by
      change (n : ZMod 9) = ((1 : ℕ) : ZMod 9)
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      change n % 9 = 1
      exact classNine
    rw [nEq]
    rcases residues with h | h | h <;> rw [h] <;> decide
  have full : (x : ℕ) * (14 * x - 5) ≡ n [MOD seed j] := by
    have h := (Nat.modEq_and_modEq_iff_modEq_mul
      (cop.pow_right 2)).mp ⟨ht, h9⟩
    change (x : ℕ) * (14 * x - 5) ≡ n [MOD t * 9] at h
    rw [seedShape, Nat.mul_comm 9]
    exact h
  have hsquare := Nat.pow_lt_pow_left short (by decide : 2 ≠ 0)
  have hsub := Nat.mul_le_mul_left (x : ℕ) (Nat.sub_le (14 * x) 5)
  have polySmall : polygonal (2 * (x : ℕ)) < n := by
    rw [even_index]
    change 14 * (3 * t) ^ 2 ≤ n at lower
    nlinarith only [hsquare, hsub, lower]
  have divides : seed j ∣ n - polygonal (2 * (x : ℕ)) := by
    rw [even_index] at polySmall ⊢
    exact (Nat.modEq_iff_dvd' polySmall.le).mp full
  obtain ⟨practical, sumBound⟩ := seed_valid j
  have rangeBound := Nat.mul_le_mul_left (seed j) sumBound
  exact practicalRemainder practical polySmall divides (by omega)

-- The first field is the final quotient of the interval.
private abbrev Piece := ℕ × Fin seedCount × ℕ

private def valueAt (period residue quotient : ℕ) : ℕ :=
  9 * (period * quotient + residue) + 1

private def checkPiece (period residue start : ℕ) (piece : Piece) : Bool :=
  let (finish, j, i) := piece
  decide (start ≤ finish ∧
    seed j ∣ 9 * period ∧
    polygonal i + seed j ≤ valueAt period residue start ∧
    valueAt period residue finish ≤ polygonal i + seed j * capacity j ∧
    seed j ∣ valueAt period residue start - polygonal i)

private theorem piece_sound (period residue start finish : ℕ) (j : Fin seedCount)
    (i q : ℕ) (checked : checkPiece period residue start (finish, j, i) = true)
    (lower : start ≤ q) (upper : q ≤ finish) :
    IsRepresentable (valueAt period residue q) := by
  have checks : start ≤ finish ∧
      seed j ∣ 9 * period ∧
      polygonal i + seed j ≤ valueAt period residue start ∧
      valueAt period residue finish ≤ polygonal i + seed j * capacity j ∧
      seed j ∣ valueAt period residue start - polygonal i :=
    of_decide_eq_true checked
  rcases checks with ⟨_, stepDiv, startBound, finishBound, startDiv⟩
  obtain ⟨practical, sumBound⟩ := seed_valid j
  have increasing : Monotone (valueAt period residue) := by
    intro a b h
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left 9 (Nat.add_le_add_right (Nat.mul_le_mul_left period h) residue)) 1
  have startLe := increasing lower
  have finishGe := increasing upper
  have stepEq : valueAt period residue q =
      valueAt period residue start + (9 * period) * (q - start) := by
    have startAdd : start + (q - start) = q := Nat.add_sub_of_le lower
    conv_lhs => rw [← startAdd]
    unfold valueAt
    ring
  have tailEq : valueAt period residue q - polygonal i =
      (valueAt period residue start - polygonal i) + (9 * period) * (q - start) := by
    have := practical.1
    omega
  have divides : seed j ∣ valueAt period residue q - polygonal i := by
    rw [tailEq]
    exact dvd_add startDiv (dvd_mul_of_dvd_left stepDiv _)
  have sumGe := Nat.mul_le_mul_left (seed j) sumBound
  have basePositive := practical.1
  exact practicalRemainder practical (by omega) divides (by omega)

private def checkRow (period residue last start : ℕ) : List Piece → Bool
  | [] => decide (last < start)
  | item :: rest =>
    checkPiece period residue start item &&
      checkRow period residue last (item.1 + 1) rest

private theorem row_sound (period residue last q : ℕ) (row : List Piece) :
    ∀ start, checkRow period residue last start row = true →
      start ≤ q → q ≤ last → IsRepresentable (valueAt period residue q) := by
  induction row with
  | nil =>
    intro start valid lo hi
    have impossible : last < start := of_decide_eq_true valid
    omega
  | cons item rest ih =>
    intro start valid lo hi
    have parts := Bool.and_eq_true_iff.mp
      (show (checkPiece period residue start item &&
        checkRow period residue last (item.1 + 1) rest) = true from valid)
    rcases item with ⟨finish, j, i⟩
    by_cases short : q ≤ finish
    · exact piece_sound period residue start finish j i q parts.1 lo short
    · exact ih (finish + 1) parts.2 (by omega) hi

private def startFor (period low r : ℕ) : ℕ :=
  low / period + if r < low % period then 1 else 0

private def endFor (period high r : ℕ) : ℕ :=
  high / period - if high % period < r then 1 else 0

private theorem start_le (p low k : ℕ) (h : low ≤ k) :
    startFor p low (k % p) ≤ k / p := by
  have order : low / p ≤ k / p := Nat.div_le_div_right h
  have hlow := Nat.mod_add_div low p
  have hk := Nat.mod_add_div k p
  unfold startFor
  split_ifs with smaller
  · have distinct : low / p ≠ k / p := by
      intro eq
      rw [eq] at hlow
      omega
    omega
  · omega

private theorem end_ge (p high k : ℕ) (h : k ≤ high) :
    k / p ≤ endFor p high (k % p) := by
  have order : k / p ≤ high / p := Nat.div_le_div_right h
  have hhigh := Nat.mod_add_div high p
  have hk := Nat.mod_add_div k p
  unfold endFor
  split_ifs with smaller
  · have distinct : k / p ≠ high / p := by
      intro eq
      rw [eq] at hk
      omega
    omega
  · omega

private def checkRows (period low high r : ℕ) : List (List Piece) → Bool
  | [] => decide (period ≤ r)
  | row :: rest =>
    checkRow period r (endFor period high r) (startFor period low r) row &&
      checkRows period low high (r + 1) rest

private theorem rows_sound {period low high k : ℕ} (positive : 0 < period)
    (lower : low ≤ k) (upper : k ≤ high) (rows : List (List Piece)) :
    ∀ r, checkRows period low high r rows = true → r ≤ k % period →
      IsRepresentable (9 * k + 1) := by
  induction rows with
  | nil =>
    intro r done active
    have endReached : period ≤ r := of_decide_eq_true done
    have less := Nat.mod_lt k positive
    omega
  | cons row rest ih =>
    intro r checked active
    have parts := Bool.and_eq_true_iff.mp
      (show (checkRow period r (endFor period high r) (startFor period low r) row &&
        checkRows period low high (r + 1) rest) = true from checked)
    by_cases current : k % period = r
    · have lo : startFor period low r ≤ k / period := current ▸ start_le period low k lower
      have hi : k / period ≤ endFor period high r := current ▸ end_ge period high k upper
      have valid := row_sound period r (endFor period high r) (k / period) row
        (startFor period low r) parts.1 lo hi
      have eq : period * (k / period) + r = k := by
        rw [Nat.add_comm, ← current, Nat.mod_add_div]
      simpa only [valueAt, eq] using valid
    · exact ih (r + 1) parts.2 (by omega)

private def rows1 : List (List Piece) := [
  [(783, 1, 274)],
  [(783, 2, 199)],
  [(783, 2, 229)],
  [(783, 1, 259)],
  [(783, 1, 289)],
  [(783, 2, 4)],
  [(783, 1, 286)],
  [(783, 2, 64)],
  [(783, 2, 178)],
  [(783, 1, 271)],
  [(783, 1, 301)],
  [(783, 2, 184)],
  [(783, 1, 298)],
  [(783, 2, 223)],
  [(783, 1, 253)],
  [(783, 0, 304)],
  [(783, 1, 250)],
  [(783, 2, 7)],
  [(783, 2, 37)],
  [(783, 1, 256)],
  [(783, 1, 265)],
  [(783, 1, 295)],
  [(783, 1, 262)],
  [(783, 2, 19)],
  [(783, 2, 49)],
  [(783, 1, 247)],
  [(783, 1, 277)],
  [(783, 2, 139)],
  [(783, 1, 274)],
  [(783, 2, 31)],
  [(783, 2, 61)],
  [(783, 1, 259)],
  [(783, 1, 289)],
  [(783, 2, 151)],
  [(783, 1, 286)],
  [(783, 2, 43)],
  [(783, 2, 10)],
  [(783, 1, 271)],
  [(783, 0, 301)],
  [(783, 2, 16)],
  [(783, 1, 298)],
  [(783, 2, 55)],
  [(783, 1, 253)],
  [(783, 1, 283)],
  [(783, 1, 250)],
  [(783, 2, 175)],
  [(783, 2, 205)],
  [(783, 1, 256)],
  [(783, 1, 265)],
  [(783, 1, 295)],
  [(783, 1, 262)],
  [(783, 2, 40)],
  [(783, 2, 154)],
  [(783, 1, 247)],
  [(783, 1, 277)],
  [(783, 2, 160)]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem rows1_valid : checkRows 56 36201 43903 0 rows1 = true := by
  decide +kernel

private def rows2 : List (List Piece) := [
  [(2100, 3, 274)],
  [(2100, 3, 487)],
  [(2100, 3, 277)],
  [(2100, 3, 427)],
  [(2100, 3, 457)],
  [(2100, 3, 388)],
  [(2100, 3, 502)],
  [(2100, 3, 403)],
  [(2100, 3, 514)],
  [(2100, 3, 439)],
  [(2100, 3, 421)],
  [(2100, 3, 280)],
  [(2100, 3, 442)],
  [(2100, 3, 436)],
  [(2100, 3, 301)],
  [(2100, 3, 304)],
  [(2100, 3, 289)],
  [(2100, 3, 391)],
  [(2100, 3, 478)],
  [(2100, 3, 328)],
  [(2100, 3, 298)],
  [(2100, 3, 484)],
  [(2100, 3, 445)],
  [(2100, 3, 307)],
  [(2100, 3, 433)],
  [(2100, 3, 316)],
  [(2100, 3, 325)],
  [(2100, 3, 283)],
  [(2100, 3, 505)],
  [(2100, 3, 511)],
  [(2100, 3, 454)],
  [(2100, 3, 400)],
  [(2100, 3, 466)],
  [(2100, 3, 295)],
  [(2100, 3, 469)],
  [(2100, 3, 424)],
  [(2100, 3, 394)],
  [(2100, 3, 463)],
  [(2100, 3, 310)],
  [(2100, 3, 448)],
  [(2100, 3, 322)],
  [(2100, 3, 412)],
  [(2100, 3, 430)],
  [(2100, 3, 472)],
  [(2100, 3, 409)],
  [(2100, 3, 415)],
  [(2100, 3, 493)],
  [(2100, 3, 496)],
  [(2100, 3, 481)],
  [(2100, 3, 460)],
  [(2100, 3, 286)],
  [(2100, 3, 520)],
  [(2100, 3, 490)],
  [(2100, 3, 292)],
  [(2100, 3, 406)],
  [(2100, 3, 499)],
  [(2099, 3, 418)],
  [(2099, 3, 508)],
  [(2099, 3, 517)],
  [(2099, 3, 475)],
  [(2099, 3, 313)],
  [(2099, 3, 319)],
  [(2099, 3, 397)],
  [(2099, 3, 451)]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem rows2_valid : checkRows 64 105664 134455 0 rows2 = true := by
  decide +kernel

private def rows3 : List (List Piece) := [
  [(4201, 6, 658)],
  [(4201, 6, 556)],
  [(4201, 6, 661)],
  [(4201, 6, 1000)],
  [(4201, 6, 586)],
  [(4201, 6, 655)],
  [(4201, 6, 541)],
  [(4201, 6, 640)],
  [(4201, 6, 898)],
  [(4201, 6, 604)],
  [(4201, 6, 622)],
  [(4201, 6, 664)],
  [(4201, 6, 601)],
  [(4201, 6, 607)],
  [(4201, 6, 685)],
  [(3697, 6, 355), (4201, 3, 1072)],
  [(3730, 6, 370), (4201, 3, 1057)],
  [(4201, 6, 652)],
  [(4201, 6, 949)],
  [(3647, 6, 331), (4201, 3, 1096)],
  [(3710, 6, 361), (4201, 3, 1066)],
  [(4201, 6, 559)],
  [(4201, 6, 598)],
  [(4201, 6, 691)],
  [(4201, 6, 610)],
  [(4201, 6, 700)],
  [(3653, 6, 334), (4201, 3, 1093)],
  [(4201, 6, 667)],
  [(4201, 6, 889)],
  [(4201, 6, 916)],
  [(4201, 6, 973)],
  [(4201, 6, 1027)],
  [(4201, 6, 577)],
  [(4201, 6, 679)],
  [(4201, 6, 958)],
  [(4201, 6, 1003)],
  [(4201, 6, 649)],
  [(4201, 6, 964)],
  [(3684, 6, 349), (4201, 3, 1078)],
  [(4201, 6, 595)],
  [(3659, 6, 337), (4201, 3, 1090)],
  [(4201, 6, 631)],
  [(4201, 6, 613)],
  [(4201, 6, 571)],
  [(4201, 6, 1018)],
  [(4201, 6, 1012)],
  [(4201, 6, 934)],
  [(4201, 6, 931)],
  [(4201, 6, 562)],
  [(4201, 6, 583)],
  [(4201, 6, 670)],
  [(4201, 6, 907)],
  [(4201, 6, 937)],
  [(3723, 6, 367), (4201, 3, 1060)],
  [(4201, 6, 637)],
  [(4201, 6, 928)],
  [(4201, 6, 625)],
  [(4201, 6, 892)],
  [(4201, 6, 901)],
  [(4201, 6, 952)],
  [(4201, 6, 697)],
  [(3665, 6, 340), (4201, 3, 1087)],
  [(4201, 6, 646)],
  [(4201, 6, 592)],
  [(4201, 6, 1042)],
  [(4201, 6, 940)],
  [(3757, 6, 382), (4201, 6, 1045)],
  [(4201, 6, 616)],
  [(4201, 6, 970)],
  [(4201, 6, 1039)],
  [(4201, 6, 925)],
  [(4201, 6, 1024)],
  [(4201, 6, 913)],
  [(4201, 6, 988)],
  [(4201, 6, 1006)],
  [(3750, 6, 379), (4201, 6, 1048)],
  [(4201, 6, 985)],
  [(4201, 6, 991)],
  [(3703, 6, 358), (4201, 3, 1069)],
  [(4201, 6, 688)],
  [(4201, 6, 673)],
  [(4201, 6, 1036)],
  [(4201, 6, 565)],
  [(4201, 6, 712)],
  [(4201, 6, 682)],
  [(4201, 6, 943)],
  [(4201, 6, 982)],
  [(3690, 6, 352), (4201, 3, 1075)],
  [(4201, 6, 994)],
  [(3671, 6, 343), (4201, 3, 1084)],
  [(4201, 6, 709)],
  [(3743, 6, 376), (4201, 6, 1051)],
  [(4201, 6, 922)],
  [(4201, 6, 895)],
  [(4201, 6, 589)],
  [(4201, 6, 643)],
  [(4200, 6, 961)],
  [(3716, 6, 364), (4200, 3, 1063)],
  [(4200, 6, 574)],
  [(4200, 6, 619)],
  [(4200, 6, 1033)],
  [(4200, 6, 580)],
  [(4200, 6, 694)],
  [(4200, 6, 979)],
  [(4200, 6, 706)],
  [(4200, 6, 1015)],
  [(4200, 6, 997)],
  [(4200, 6, 955)],
  [(4200, 6, 634)],
  [(4200, 6, 628)],
  [(4200, 6, 550)],
  [(4200, 6, 547)],
  [(4200, 6, 946)],
  [(4200, 6, 967)],
  [(3736, 6, 373), (4200, 6, 1054)],
  [(4200, 6, 904)],
  [(4200, 6, 553)],
  [(4200, 6, 676)],
  [(4200, 6, 1021)],
  [(4200, 6, 544)],
  [(4200, 6, 1009)],
  [(4200, 6, 919)],
  [(4200, 6, 910)],
  [(4200, 6, 568)],
  [(3677, 6, 346), (4200, 3, 1081)],
  [(4200, 6, 703)],
  [(4200, 6, 1030)],
  [(4200, 6, 976)]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem rows3_valid : checkRows 128 424320 537823 0 rows3 = true := by
  decide +kernel

private def rows4 : List (List Piece) := [
  [(8403, 8, 1537)],
  [(8403, 8, 1639)],
  [(8403, 8, 1534)],
  [(8403, 8, 1195)],
  [(8403, 8, 1609)],
  [(8403, 8, 1540)],
  [(8403, 8, 1654)],
  [(8403, 8, 1408)],
  [(8403, 8, 1297)],
  [(8403, 8, 1372)],
  [(8403, 8, 1573)],
  [(8403, 8, 1531)],
  [(8403, 8, 1594)],
  [(8403, 8, 1588)],
  [(8403, 8, 1510)],
  [(8403, 8, 1840)],
  [(8403, 8, 1138)],
  [(8403, 8, 1543)],
  [(8403, 8, 1246)],
  [(8403, 8, 1864)],
  [(8403, 8, 1129)],
  [(8403, 8, 1636)],
  [(8403, 8, 1366)],
  [(8403, 8, 1459)],
  [(8403, 8, 1378)],
  [(8403, 8, 1468)],
  [(8403, 8, 1861)],
  [(8403, 8, 1528)],
  [(8403, 8, 1657)],
  [(8403, 8, 1684)],
  [(8403, 8, 1222)],
  [(8403, 8, 1168)],
  [(8403, 8, 1618)],
  [(8403, 8, 1447)],
  [(8403, 8, 1237)],
  [(8403, 8, 1192)],
  [(8403, 8, 1546)],
  [(8403, 8, 1732)],
  [(8403, 8, 1078)],
  [(8403, 8, 1600)],
  [(8403, 8, 1858)],
  [(8403, 8, 1564)],
  [(8403, 8, 1582)],
  [(8403, 8, 1339)],
  [(8403, 8, 1177)],
  [(8403, 8, 1780)],
  [(8403, 8, 1261)],
  [(8403, 8, 1699)],
  [(8403, 8, 1633)],
  [(8403, 8, 1351)],
  [(8403, 8, 1525)],
  [(8403, 8, 1675)],
  [(8403, 8, 1705)],
  [(8403, 8, 1828)],
  [(8403, 8, 1405)],
  [(8403, 8, 1267)],
  [(8403, 8, 1393)],
  [(8403, 8, 1660)],
  [(8403, 8, 1294)],
  [(8403, 8, 1720)],
  [(8403, 8, 1498)],
  [(8403, 8, 1855)],
  [(8403, 8, 1549)],
  [(8403, 8, 1360)],
  [(8403, 8, 1153)],
  [(8403, 8, 1255)],
  [(8403, 8, 1813)],
  [(8403, 8, 1384)],
  [(8403, 8, 1225)],
  [(8403, 8, 1807)],
  [(8403, 8, 1693)],
  [(8403, 8, 1792)],
  [(8403, 8, 1282)],
  [(8403, 8, 1756)],
  [(8403, 8, 1189)],
  [(8403, 8, 1147)],
  [(8403, 8, 1753)],
  [(8403, 8, 1759)],
  [(8403, 8, 1837)],
  [(8403, 8, 1507)],
  [(8403, 8, 1522)],
  [(8403, 8, 1159)],
  [(8403, 8, 1630)],
  [(8403, 8, 1483)],
  [(8403, 8, 1450)],
  [(8403, 8, 1711)],
  [(8403, 8, 1750)],
  [(8403, 8, 1120)],
  [(8403, 8, 1762)],
  [(8403, 8, 1852)],
  [(8403, 8, 1477)],
  [(8403, 8, 1819)],
  [(8403, 8, 1273)],
  [(8403, 8, 1663)],
  [(8403, 8, 1606)],
  [(8403, 8, 1552)],
  [(8403, 8, 1729)],
  [(8403, 8, 1132)],
  [(8403, 8, 1342)],
  [(8403, 8, 1576)],
  [(8403, 8, 1801)],
  [(8403, 8, 1615)],
  [(8403, 8, 1462)],
  [(8403, 8, 1747)],
  [(8403, 8, 1489)],
  [(8403, 8, 1783)],
  [(8403, 8, 1765)],
  [(8403, 8, 1240)],
  [(8403, 8, 1402)],
  [(8403, 8, 1567)],
  [(8403, 8, 1318)],
  [(8403, 8, 1315)],
  [(8403, 8, 1249)],
  [(8403, 8, 1228)],
  [(8403, 8, 1141)],
  [(8403, 8, 1291)],
  [(8403, 8, 1321)],
  [(8403, 8, 1519)],
  [(8403, 8, 1174)],
  [(8403, 8, 1312)],
  [(8403, 8, 1186)],
  [(8403, 8, 1687)],
  [(8403, 8, 1678)],
  [(8403, 8, 1627)],
  [(8403, 8, 1849)],
  [(8403, 8, 1471)],
  [(8403, 8, 1165)],
  [(8403, 8, 1744)],
  [(8402, 8, 1426)],
  [(8402, 8, 1324)],
  [(8402, 8, 1429)],
  [(8402, 8, 1768)],
  [(8402, 8, 1354)],
  [(8402, 8, 1423)],
  [(8402, 8, 1309)],
  [(8402, 8, 1555)],
  [(8402, 8, 1666)],
  [(8402, 8, 1591)],
  [(8402, 8, 1390)],
  [(8402, 8, 1432)],
  [(8402, 8, 1369)],
  [(8402, 8, 1375)],
  [(8402, 8, 1453)],
  [(8402, 8, 1123)],
  [(8402, 8, 1825)],
  [(8402, 8, 1420)],
  [(8402, 8, 1717)],
  [(8402, 8, 1096)],
  [(8402, 8, 1834)],
  [(8402, 8, 1327)],
  [(8402, 8, 1597)],
  [(8402, 8, 1504)],
  [(8402, 8, 1585)],
  [(8402, 8, 1495)],
  [(8402, 8, 1093)],
  [(8402, 8, 1435)],
  [(8402, 8, 1306)],
  [(8402, 8, 1279)],
  [(8402, 8, 1741)],
  [(8402, 8, 1795)],
  [(8402, 8, 1345)],
  [(8402, 8, 1516)],
  [(8402, 8, 1726)],
  [(8402, 8, 1771)],
  [(8402, 8, 1417)],
  [(8402, 8, 1231)],
  [(8402, 8, 1846)],
  [(8402, 8, 1363)],
  [(8402, 8, 1090)],
  [(8402, 8, 1399)],
  [(8402, 8, 1381)],
  [(8402, 8, 1624)],
  [(8402, 8, 1786)],
  [(8402, 8, 1183)],
  [(8402, 8, 1702)],
  [(8402, 8, 1264)],
  [(8402, 8, 1330)],
  [(8402, 8, 1612)],
  [(8402, 8, 1438)],
  [(8402, 8, 1288)],
  [(8402, 8, 1258)],
  [(8402, 8, 1135)],
  [(8402, 8, 1558)],
  [(8402, 8, 1696)],
  [(8402, 8, 1570)],
  [(8402, 8, 1303)],
  [(8402, 8, 1669)],
  [(8402, 8, 1243)],
  [(8402, 8, 1465)],
  [(8402, 8, 1087)],
  [(8402, 8, 1414)],
  [(8402, 8, 1603)],
  [(8402, 8, 1810)],
  [(8402, 8, 1708)],
  [(8402, 8, 1150)],
  [(8402, 8, 1579)],
  [(8402, 8, 1738)],
  [(8402, 8, 1156)],
  [(8402, 8, 1270)],
  [(8402, 8, 1171)],
  [(8402, 8, 1681)],
  [(8402, 8, 1207)],
  [(8402, 8, 1774)],
  [(8402, 8, 1816)],
  [(8402, 8, 1210)],
  [(8402, 8, 1204)],
  [(8402, 8, 1126)],
  [(8402, 8, 1456)],
  [(8402, 8, 1441)],
  [(8402, 8, 1804)],
  [(8402, 8, 1333)],
  [(8402, 8, 1480)],
  [(8402, 8, 1513)],
  [(8402, 8, 1252)],
  [(8402, 8, 1213)],
  [(8402, 8, 1843)],
  [(8402, 8, 1201)],
  [(8402, 8, 1084)],
  [(8402, 8, 1486)],
  [(8402, 8, 1144)],
  [(8402, 8, 1690)],
  [(8402, 8, 1300)],
  [(8402, 8, 1357)],
  [(8402, 8, 1411)],
  [(8402, 8, 1234)],
  [(8402, 8, 1831)],
  [(8402, 8, 1621)],
  [(8402, 8, 1387)],
  [(8402, 8, 1162)],
  [(8402, 8, 1348)],
  [(8402, 8, 1501)],
  [(8402, 8, 1216)],
  [(8402, 8, 1474)],
  [(8402, 8, 1180)],
  [(8402, 8, 1198)],
  [(8402, 8, 1723)],
  [(8402, 8, 1561)],
  [(8402, 8, 1396)],
  [(8402, 8, 1645)],
  [(8402, 8, 1648)],
  [(8402, 8, 1714)],
  [(8402, 8, 1735)],
  [(8402, 8, 1822)],
  [(8402, 8, 1672)],
  [(8402, 8, 1642)],
  [(8402, 8, 1444)],
  [(8402, 8, 1789)],
  [(8402, 8, 1651)],
  [(8402, 8, 1777)],
  [(8402, 8, 1276)],
  [(8402, 8, 1285)],
  [(8402, 8, 1336)],
  [(8402, 8, 1081)],
  [(8402, 8, 1492)],
  [(8402, 8, 1798)],
  [(8402, 8, 1219)]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem rows4_valid : checkRows 256 1700608 2151295 0 rows4 = true := by
  decide +kernel

private theorem covered (k : ℕ) (lower : 36201 ≤ k) (upper : k ≤ 3670015) :
    IsRepresentable (9 * k + 1) := by
  by_cases cap : k ≤ 43903
  · exact rows_sound (period := 56) (low := 36201) (high := 43903)
      (by decide) (by omega) (by omega) rows1 0 rows1_valid (Nat.zero_le _)
  by_cases cap : k ≤ 87359
  · refine squareWindow 3 1 2 (9 * k + 1)
      (by decide +kernel) (by omega) ?_ ?_
    · change 395136 ≤ 9 * k + 1
      omega
    · change 9 * k + 1 ≤ 786240
      omega
  by_cases cap : k ≤ 105663
  · refine squareWindow 6 0 3 (9 * k + 1)
      (by decide +kernel) (by omega) ?_ ?_
    · change 516096 ≤ 9 * k + 1
      omega
    · change 9 * k + 1 ≤ 950976
      omega
  by_cases cap : k ≤ 134455
  · exact rows_sound (period := 64) (low := 105664) (high := 134455)
      (by decide) (by omega) (by omega) rows2 0 rows2_valid (Nat.zero_le _)
  by_cases cap : k ≤ 217853
  · refine squareWindow 1 2 4 (9 * k + 1)
      (by decide +kernel) (by omega) ?_ ?_
    · change 1210104 ≤ 9 * k + 1
      omega
    · change 9 * k + 1 ≤ 1960686
      omega
  by_cases cap : k ≤ 361087
  · refine squareWindow 4 1 5 (9 * k + 1)
      (by decide +kernel) (by omega) ?_ ?_
    · change 1580544 ≤ 9 * k + 1
      omega
    · change 9 * k + 1 ≤ 3249792
      omega
  by_cases cap : k ≤ 424319
  · refine squareWindow 7 0 6 (9 * k + 1)
      (by decide +kernel) (by omega) ?_ ?_
    · change 2064384 ≤ 9 * k + 1
      omega
    · change 9 * k + 1 ≤ 3818880
      omega
  by_cases cap : k ≤ 537823
  · exact rows_sound (period := 128) (low := 424320) (high := 537823)
      (by decide) (by omega) (by omega) rows3 0 rows3_valid (Nat.zero_le _)
  by_cases cap : k ≤ 1016651
  · refine squareWindow 2 2 7 (9 * k + 1)
      (by decide +kernel) (by omega) ?_ ?_
    · change 4840416 ≤ 9 * k + 1
      omega
    · change 9 * k + 1 ≤ 9149868
      omega
  by_cases cap : k ≤ 1700607
  · refine squareWindow 8 0 8 (9 * k + 1)
      (by decide +kernel) (by omega) ?_ ?_
    · change 8257536 ≤ 9 * k + 1
      omega
    · change 9 * k + 1 ≤ 15305472
      omega
  by_cases cap : k ≤ 2151295
  · exact rows_sound (period := 256) (low := 1700608) (high := 2151295)
      (by decide) (by omega) (by omega) rows4 0 rows4_valid (Nat.zero_le _)
  refine squareWindow 3 2 9 (9 * k + 1)
    (by decide +kernel) (by omega) ?_ ?_
  · change 19361664 ≤ 9 * k + 1
    omega
  · change 9 * k + 1 ≤ 39213720
    omega

end NonagonalFinite

theorem OMA.solution : OMA.R_oeis_a373611_R2_H3_R1.H2 := by
  intro n lower upper nine _ _ _
  have nEq : n = 9 * (n / 9) + 1 := by omega
  rw [nEq]
  exact NonagonalFinite.covered (n / 9) (by omega) (by omega)

