import OMAReductions.R_arxiv_2603_17434_R3

/-!
For the simultaneous divisor set of Cherukupally, a pair of interior members
cannot sum to the modulus. Reflection therefore sends every interior member
to a different square root of unity outside the divisor set. This proves the
desired inequality whenever there are at most four square roots of unity.
For multiples of eight, a second reflection and the half-period translation
group the roots into sets of four. Outside the two endpoints, simultaneous
divisibility selects at most one root from each such set.
-/

namespace OMA.R_arxiv_2603_17434_R3_H2_R2

open OMA.S_arxiv_2603_17434

/-- The remaining odd composite moduli have more than four square roots. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 2 = 1 →
    4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card → (setA n).card ≤ 3

/-- The remaining even composite moduli have more than four square roots,
and if divisible by eight then they have more than eight square roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 2 = 0 →
    4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card →
    (¬ 8 ∣ n ∨ 8 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card) →
    (setA n).card ≤ 3

section

private theorem dvd_square_sub_one_iff {d x : ℕ} (hx : 1 ≤ x) :
    (d : ℤ) ∣ (x : ℤ) ^ 2 - 1 ↔ d ∣ x ^ 2 - 1 := by
  have hxPow : 0 < x ^ 2 := pow_pos (by omega) _
  have hcast : ((x ^ 2 - 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - 1 := by
    simp only [Nat.cast_sub (show 1 ≤ x ^ 2 by omega), Nat.cast_pow, Nat.cast_one]
  rw [← hcast]
  exact Int.natCast_dvd_natCast

private theorem no_interior_pair {n a b : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : n = a + b) (hna : n ∣ a ^ 2 - 1) (hnb : n ∣ b ^ 2 - 1)
    (han : a ∣ n ^ 2 - 1) (hbn : b ∣ n ^ 2 - 1) : False := by
  obtain ⟨k, hk⟩ := hna
  obtain ⟨l, hl⟩ := hnb
  have hBezout : a * (a - k) - b * k = 1 := by
    linear_combination hk + k * hn
  let u := a ^ 2 + b ^ 2 - 1
  have haU : a ∣ u := by
    obtain ⟨s, hs⟩ := han
    refine ⟨s - 2 * b, ?_⟩
    dsimp [u]
    linear_combination hs - (n + a + b) * hn
  have hbU : b ∣ u := by
    obtain ⟨s, hs⟩ := hbn
    refine ⟨s - 2 * a, ?_⟩
    dsimp [u]
    linear_combination hs - (n + a + b) * hn
  obtain ⟨s, hs⟩ := haU
  obtain ⟨r, hr⟩ := hbU
  let t := (a - k) * r - k * s
  have hu : u = (a * b) * t := by
    change u = (a * b) * ((a - k) * r - k * s)
    calc
      u = u * (a * (a - k) - b * k) := by rw [hBezout, mul_one]
      _ = (a * (a - k)) * u - (b * k) * u := by ring
      _ = (a * (a - k)) * (b * r) - (b * k) * (a * s) := by
        linear_combination (a * (a - k)) * hr - (b * k) * hs
      _ = _ := by ring
  have hab : 0 < a * b := mul_pos (by omega) (by omega)
  have hu_pos : 0 < u := by
    dsimp [u]
    have haa := mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)
    nlinarith only [haa, sq_nonneg b]
  have ht_pos : 0 < t := by
    by_contra! h
    have ht := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hab) h
    omega
  have hlarge : 2 * u < n * (a * b) := by
    dsimp [u]
    have h1 := mul_nonneg (show 0 ≤ b - 2 by omega) (sq_nonneg a)
    have h2 := mul_nonneg (show 0 ≤ a - 2 by omega) (sq_nonneg b)
    nlinarith only [h1, h2, congrArg (fun x : ℤ => x * (a * b)) hn]
  have ht_upper : 2 * t < n := by
    by_contra! h
    have hp := mul_nonneg (show 0 ≤ 2 * t - n by omega) (le_of_lt hab)
    nlinarith only [hp, hu, hlarge]
  have hp : a * b + 1 = n * (a - k) := by
    linear_combination -hk - a * hn
  have hq : u - 1 = n * (k + l) := by
    dsimp [u]
    linear_combination hk + hl
  let w := t * (a - k) - (k + l)
  have hw : t + 1 = n * w := by
    change t + 1 = n * (t * (a - k) - (k + l))
    linear_combination t * hp - hq + hu
  have hw_pos : 0 < w := by
    by_contra! h
    have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n by omega) h
    omega
  have ht_lower : n ≤ t + 1 := by
    have hprod := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ w - 1 by omega)
    nlinarith only [hw, hprod]
  omega

private theorem member_conditions {n a : ℕ} (h : a ∈ setA n) :
    1 ≤ a ∧ a < n ∧ n ∣ a ^ 2 - 1 ∧ a ∣ n ^ 2 - 1 := by
  obtain ⟨hIco, hdiv⟩ := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_Ico.mp hIco).1, (Finset.mem_Ico.mp hIco).2, hdiv⟩

private theorem reflected_dvd {n a : ℕ} (ha : 1 ≤ a) (han : a < n)
    (h : n ∣ a ^ 2 - 1) : n ∣ (n - a) ^ 2 - 1 := by
  have hb : 1 ≤ n - a := by omega
  have hn : n = a + (n - a) := by omega
  have hnInt : (n : ℤ) = (a : ℤ) + ((n - a : ℕ) : ℤ) := by exact_mod_cast hn
  obtain ⟨k, hk⟩ := (dvd_square_sub_one_iff ha).mpr h
  apply (dvd_square_sub_one_iff hb).mp
  refine ⟨k + (((n - a : ℕ) : ℤ) - (a : ℤ)), ?_⟩
  linear_combination hk - (((n - a : ℕ) : ℤ) - (a : ℤ)) * hnInt

private theorem card_bound (n : ℕ) (hn : 1 < n) :
    2 * (setA n).card ≤ ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card + 2 := by
  classical
  let roots := (Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1
  let inside := ((setA n).erase 1).erase (n - 1)
  let reflected := inside.image (fun a => n - a)
  have hin {a : ℕ} (ha : a ∈ inside) :
      a ∈ setA n ∧ a ≠ 1 ∧ a ≠ n - 1 := by
    have h := Finset.mem_erase.mp ha
    have h' := Finset.mem_erase.mp h.2
    exact ⟨h'.2, h'.1, h.1⟩
  have hAroots : setA n ⊆ roots := by
    intro a ha
    obtain ⟨h1, hlt, hdvd, _⟩ := member_conditions ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, hlt⟩, hdvd⟩
  have hRroots : reflected ⊆ roots := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨h1, hlt, hdvd, _⟩ := member_conditions (hin ha).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      reflected_dvd h1 hlt hdvd⟩
  have hDisjoint : Disjoint (setA n) reflected := by
    apply Finset.disjoint_left.mpr
    intro b hb hbr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbr
    obtain ⟨haA, ha1, haN⟩ := hin ha
    obtain ⟨ha_ge, ha_lt, hna, han⟩ := member_conditions haA
    obtain ⟨hb_ge, _, hnb, hbn⟩ := member_conditions hb
    have h2a : 2 ≤ a := by omega
    have h2b : 2 ≤ n - a := by omega
    have hsum : n = a + (n - a) := by omega
    exact no_interior_pair (by exact_mod_cast h2a) (by exact_mod_cast h2b)
      (by exact_mod_cast hsum) ((dvd_square_sub_one_iff ha_ge).mpr hna)
      ((dvd_square_sub_one_iff hb_ge).mpr hnb)
      ((dvd_square_sub_one_iff (le_of_lt hn)).mpr han)
      ((dvd_square_sub_one_iff (le_of_lt hn)).mpr hbn)
  have hInjective : Set.InjOn (fun a : ℕ => n - a) (↑inside : Set ℕ) := by
    intro a ha b hb heq
    have ha_lt := (member_conditions (hin ha).1).2.1
    have hb_lt := (member_conditions (hin hb).1).2.1
    change n - a = n - b at heq
    omega
  have hCard : reflected.card = inside.card := Finset.card_image_of_injOn hInjective
  have hCover : setA n ⊆ insert 1 (insert (n - 1) inside) := by
    intro a ha
    by_cases h1 : a = 1
    · simp [h1]
    by_cases hLast : a = n - 1
    · simp [hLast]
    simp [inside, ha, h1, hLast]
  have hDrop : (setA n).card ≤ inside.card + 2 := by
    have h0 := Finset.card_le_card hCover
    have h1 := Finset.card_insert_le 1 (insert (n - 1) inside)
    have h2 := Finset.card_insert_le (n - 1) inside
    omega
  have hUnion : (setA n ∪ reflected).card ≤ roots.card :=
    Finset.card_le_card (Finset.union_subset hAroots hRroots)
  rw [Finset.card_union_of_disjoint hDisjoint, hCard] at hUnion
  change 2 * (setA n).card ≤ roots.card + 2
  omega

private theorem quotient_from_bezout {a b x y c u : ℤ}
    (h : a * x + b * y = c) (ha : a ∣ u) (hb : b ∣ u) :
    ∃ t : ℤ, c * u = a * b * t := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨r, hr⟩ := hb
  refine ⟨x * r + y * s, ?_⟩
  linear_combination (a * x) * hr + (b * y) * hs - u * h

private theorem residue_lower_bound {t n r q : ℤ}
    (ht : 0 < t) (hn : 0 < n) (hr : r < n) (he : t = r + n * q) : r ≤ t := by
  by_contra! h
  have hq : q < 0 := by
    by_contra! hq
    nlinarith only [he, h, mul_nonneg hn.le hq]
  have hprod := mul_nonneg hn.le (show 0 ≤ -1 - q by omega)
  nlinarith only [hprod, he, ht, hr]

private theorem odd_root {n m a : ℤ} (h8 : n = 8 * m) (h : n ∣ a ^ 2 - 1) : a % 2 = 1 := by
  by_contra! hOdd
  let x := a / 2
  have hx : a = 2 * x := by dsimp [x]; omega
  obtain ⟨q, hq⟩ := h
  have hEven : 1 = 2 * (2 * x ^ 2 - 4 * m * q) := by
    linear_combination -hq + (a + 2 * x) * hx - q * h8
  omega

private theorem one_or_large_root {n a : ℤ} (hn : 56 ≤ n) (ha : 1 ≤ a)
    (haOdd : a % 2 = 1) (h : n ∣ a ^ 2 - 1) : a = 1 ∨ 9 ≤ a := by
  by_contra! haSmall
  have hCases : a = 3 ∨ a = 5 ∨ a = 7 := by omega
  have hPos : 0 < a ^ 2 - 1 := by
    have hSquare := mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)
    nlinarith only [hSquare]
  have hLe := Int.le_of_dvd hPos h
  rcases hCases with rfl | rfl | rfl <;> norm_num at hLe <;> omega

private theorem no_half_neighbor_of_one {n b : ℤ} (hb : 3 < b)
    (hRelation : n = 2 * b - 2 ∨ n = 2 * b + 2) (hdvd : b ∣ n ^ 2 - 1) : False := by
  obtain ⟨q, hq⟩ := hdvd
  have h : b ∣ 3 := by
    rcases hRelation with hRelation | hRelation
    · refine ⟨q - 4 * b + 8, ?_⟩
      linear_combination hq - (n + 2 * b - 2) * hRelation
    · refine ⟨q - 4 * b - 8, ?_⟩
      linear_combination hq - (n + 2 * b + 2) * hRelation
  exact (not_le_of_gt hb) (Int.le_of_dvd (by norm_num) h)

private theorem quotient_bound {ab u t c : ℤ} (hab : 0 < ab)
    (hquot : u = ab * t) (hu : 0 < u) (hUpper : u < c * ab) : 0 < t ∧ t < c := by
  constructor
  · by_contra! ht
    have h := mul_nonpos_of_nonneg_of_nonpos hab.le ht
    omega
  · by_contra! ht
    have h := mul_nonneg hab.le (show 0 ≤ t - c by omega)
    nlinarith only [hquot, hUpper, h]

private theorem residue_of_lower_or_shift_quotient {n ab r c u t d v z : ℤ}
    (hAB : ab = r + n * d) (hRoot : r ^ 2 = 1 + n * z) (hU : u = 7 + n * v)
    (hBase : 7 * r = c + 3 * n) (hquot : u = ab * t) :
    t = c + n * (3 + v * r - t * (d * r + z)) := by
  have hABR : ab * r = 1 + n * (d * r + z) := by
    linear_combination r * hAB + hRoot
  have hUR : u * r = c + n * (3 + v * r) := by
    linear_combination r * hU + hBase
  linear_combination hUR - r * hquot - t * hABR

/-- Two admissible roots cannot differ by half the modulus or sum to half the modulus. -/
private theorem no_lower_or_shift_pair {n m a b : ℤ} (hm : 7 ≤ m) (h8 : n = 8 * m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hRelation : b = 4 * m + a ∨ b = 4 * m - a)
    (hna : n ∣ a ^ 2 - 1) (hnb : n ∣ b ^ 2 - 1)
    (han : a ∣ n ^ 2 - 1) (hbn : b ∣ n ^ 2 - 1) : False := by
  have hn : 56 ≤ n := by omega
  have haOdd := odd_root h8 hna
  have hbOdd := odd_root h8 hnb
  rcases one_or_large_root hn ha haOdd hna with haOne | haLarge
  · apply no_half_neighbor_of_one (b := b) (by rcases hRelation <;> omega) _ hbn
    rcases hRelation with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases one_or_large_root hn hb hbOdd hnb with hbOne | hbLarge
  · apply no_half_neighbor_of_one (b := a) (by rcases hRelation <;> omega) _ han
    exact Or.inr (by rcases hRelation <;> omega)
  obtain ⟨k, hk⟩ := hna
  obtain ⟨l, hl⟩ := hnb
  obtain ⟨s, hs⟩ := han
  obtain ⟨w, hw⟩ := hbn
  let u := 4 * a ^ 2 + 4 * b ^ 2 - 1
  have hab : 0 < a * b := mul_pos (by omega) (by omega)
  have hu : 0 < u := by
    dsimp [u]
    have hmin := mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)
    nlinarith only [hmin, sq_nonneg b]
  let x := a / 2
  have hx : a = 2 * x + 1 := by dsimp [x]; omega
  let v := 4 * (k + l)
  have hUResidue : u = 7 + n * v := by
    dsimp [u, v]
    linear_combination 4 * hk + 4 * hl
  obtain ⟨r, d, z, c, t, hAB, hRoot, hBase, hquot, hc, hUpper⟩ :
      ∃ r d z c t : ℤ, a * b = r + n * d ∧ r ^ 2 = 1 + n * z ∧
        7 * r = c + 3 * n ∧ u = a * b * t ∧ c < n ∧ u < c * (a * b) := by
    rcases hRelation with hShift | hSum
    · have he : n = 2 * (b - a) := by omega
      have haU : a ∣ u := by
        refine ⟨s + 8 * b, ?_⟩
        dsimp [u]
        linear_combination hs - (n + 2 * (b - a)) * he
      have hbU : b ∣ u := by
        refine ⟨w + 8 * a, ?_⟩
        dsimp [u]
        linear_combination hw - (n + 2 * (b - a)) * he
      have hBezout : a * (a + 2 * k) + b * (-2 * k) = 1 := by
        linear_combination hk + k * he
      obtain ⟨t, ht⟩ := quotient_from_bezout hBezout haU hbU
      refine ⟨4 * m + 1, k + x, 2 * m + 1, 4 * m + 7, t, ?_, ?_, by omega,
        by simpa only [one_mul] using ht, by omega, ?_⟩
      · linear_combination a * hShift + hk + 4 * m * hx - x * h8
      · linear_combination -(2 * m + 1) * h8
      · dsimp [u]
        have haCoeff : 0 ≤ (4 * m - 1) * a - 16 * m := by
          have h := mul_nonneg (show 0 ≤ 4 * m - 1 by omega) (show 0 ≤ a - 9 by omega)
          nlinarith only [h, hm]
        have hCoeff := mul_nonneg haCoeff (show 0 ≤ b by omega)
        have hSquare := mul_nonneg (show 0 ≤ b - a by omega) (show 0 ≤ a by omega)
        have hShiftSquare := congrArg (fun y : ℤ => 4 * b * y) hShift
        nlinarith only [hCoeff, hSquare, hShiftSquare]
    · have he : n = 2 * (a + b) := by omega
      have haU : a ∣ u := by
        refine ⟨s - 8 * b, ?_⟩
        dsimp [u]
        linear_combination hs - (n + 2 * (a + b)) * he
      have hbU : b ∣ u := by
        refine ⟨w - 8 * a, ?_⟩
        dsimp [u]
        linear_combination hw - (n + 2 * (a + b)) * he
      have hBezout : a * (a - 2 * k) + b * (-2 * k) = 1 := by
        linear_combination hk + k * he
      obtain ⟨t, ht⟩ := quotient_from_bezout hBezout haU hbU
      refine ⟨4 * m - 1, x - k, 2 * m - 1, 4 * m - 7, t, ?_, ?_, by omega,
        by simpa only [one_mul] using ht, by omega, ?_⟩
      · linear_combination a * hSum - hk + 4 * m * hx - x * h8
      · linear_combination -(2 * m - 1) * h8
      · dsimp [u]
        have haSquare := mul_nonneg (show 0 ≤ b - 9 by omega) (sq_nonneg a)
        have hbSquare := mul_nonneg (show 0 ≤ a - 9 by omega) (sq_nonneg b)
        have hCoeff := mul_nonneg (show 0 ≤ 20 * m - 63 by omega) hab.le
        have hLinear := congrArg (fun y : ℤ => 4 * (a * b) * y) (show a + b = 4 * m by omega)
        nlinarith only [haSquare, hbSquare, hCoeff, hLinear]
  obtain ⟨htPos, htUpper⟩ := quotient_bound hab hquot hu hUpper
  have htResidue := residue_of_lower_or_shift_quotient hAB hRoot hUResidue hBase hquot
  exact (not_le_of_gt htUpper) (residue_lower_bound htPos (by omega) hc htResidue)

-- This is the upper-half pair in the four-element orbit under sign and half-period shift.
private theorem no_upper_pair {n m a b : ℤ} (hm : 7 ≤ m) (h8 : n = 8 * m)
    (ha : 4 * m < a) (hb : 4 * m < b) (haN : a < n) (hbN : b < n)
    (haOdd : a % 2 = 1) (hsum : a + b = 12 * m)
    (hna : n ∣ a ^ 2 - 1) (hnb : n ∣ b ^ 2 - 1)
    (han : a ∣ n ^ 2 - 1) (hbn : b ∣ n ^ 2 - 1) : False := by
  obtain ⟨k, hk⟩ := hna
  obtain ⟨l, hl⟩ := hnb
  have hn : 0 < n := by omega
  have hab : 0 < a * b := mul_pos (by omega) (by omega)
  let u := 4 * a ^ 2 + 4 * b ^ 2 - 9
  have haU : a ∣ u := by
    obtain ⟨s, hs⟩ := han
    refine ⟨9 * s - 8 * b, ?_⟩
    dsimp [u]
    linear_combination 9 * hs + 4 * (a + b + 12 * m) * hsum - 9 * (n + 8 * m) * h8
  have hbU : b ∣ u := by
    obtain ⟨s, hs⟩ := hbn
    refine ⟨9 * s - 8 * a, ?_⟩
    dsimp [u]
    linear_combination 9 * hs + 4 * (a + b + 12 * m) * hsum - 9 * (n + 8 * m) * h8
  have hBezout : a * (3 * a - 2 * k) + b * (-2 * k) = 3 := by
    linear_combination 3 * hk + 3 * k * h8 - 2 * k * hsum
  obtain ⟨t, ht⟩ := quotient_from_bezout hBezout haU hbU
  have hu : 0 < u := by
    dsimp [u]
    have hmin := mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)
    nlinarith only [hmin, sq_nonneg b]
  have htPos : 0 < t := by
    by_contra! h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hab.le h
    omega
  have htUpper : t < 30 := by
    have hshape := mul_pos (show 0 < 2 * b - a by omega) (show 0 < 2 * a - b by omega)
    have hsize : 3 * u < 30 * (a * b) := by
      dsimp [u]
      nlinarith only [hshape]
    by_contra! h
    have hprod := mul_nonneg (show 0 ≤ t - 30 by omega) hab.le
    nlinarith only [ht, hsize, hprod]
  let x := a / 2
  have hx : a = 2 * x + 1 := by dsimp [x]; omega
  let r := 4 * m - 1
  let d := 3 * x + 1 - k
  let v := 4 * (k + l)
  have hAB : a * b = r + n * d := by
    dsimp [r, d]
    linear_combination a * hsum - hk + 12 * m * hx - (3 * x + 1) * h8
  have hUResidue : u = -1 + n * v := by
    dsimp [u, v]
    linear_combination 4 * hk + 4 * hl
  have hRRoot : r ^ 2 = 1 + n * (2 * m - 1) := by
    dsimp [r]
    linear_combination -(2 * m - 1) * h8
  have hABR : a * b * r = 1 + n * (d * r + (2 * m - 1)) := by
    linear_combination r * hAB + hRRoot
  have hUR : 3 * u * r = 4 * m + 3 + n * (3 * v * r - 2) := by
    have hr : r = 4 * m - 1 := rfl
    linear_combination 3 * r * hUResidue - 3 * hr + 2 * h8
  have hTResidue : t = 4 * m + 3 + n * (3 * v * r - 2 - t * (d * r + (2 * m - 1))) := by
    linear_combination hUR - r * ht - t * hABR
  have htLower := residue_lower_bound htPos hn (show 4 * m + 3 < n by omega) hTResidue
  omega

private theorem root_of_signed_shift {m a b q : ℤ}
    (hRelation : b = 4 * m * q + a ∨ b = 4 * m * q - a)
    (hRoot : 8 * m ∣ a ^ 2 - 1) : 8 * m ∣ b ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := hRoot
  rcases hRelation with hs | hs
  · refine ⟨k + 2 * m * q ^ 2 + q * a, ?_⟩
    linear_combination hk + (b + 4 * m * q + a) * hs
  · refine ⟨k + 2 * m * q ^ 2 - q * a, ?_⟩
    linear_combination hk + (b + 4 * m * q - a) * hs

private theorem card_bound_eight_large (m : ℕ) (hm : 7 ≤ m) :
    4 * (setA (8 * m)).card ≤
      ((Finset.Ico 1 (8 * m)).filter fun a => 8 * m ∣ a ^ 2 - 1).card + 4 := by
  classical
  let roots := (Finset.Ico 1 (8 * m)).filter fun a => 8 * m ∣ a ^ 2 - 1
  let chosen := (setA (8 * m)).erase (8 * m - 1)
  let source := chosen.product (Finset.univ : Finset (Fin 4))
  let foldRoot (a : ℕ) : ℕ :=
    if a < 2 * m then a else if a < 4 * m then 4 * m - a else
      if a < 6 * m then a - 4 * m else 8 * m - a
  let decode (r : ℕ) (i : Fin 4) : ℕ :=
    if i.val = 0 then r else if i.val = 1 then 4 * m - r else
      if i.val = 2 then 4 * m + r else 8 * m - r
  let expand (p : ℕ × Fin 4) : ℕ := decode (foldRoot p.1) p.2
  have hEight : ((8 * m : ℕ) : ℤ) = 8 * (m : ℤ) := by norm_cast
  have hLift {a : ℕ} (ha : 1 ≤ a) (hd : 8 * m ∣ a ^ 2 - 1) :
      8 * (m : ℤ) ∣ (a : ℤ) ^ 2 - 1 := by
    simpa only [hEight] using (dvd_square_sub_one_iff ha).mpr hd
  have hFoldBounds {a : ℕ} (ha : 1 ≤ a) (haN : a < 8 * m) (hd : 8 * m ∣ a ^ 2 - 1) :
      1 ≤ foldRoot a ∧ foldRoot a < 2 * m := by
    have haOdd : a % 2 = 1 := by
      exact_mod_cast (odd_root (n := 8 * (m : ℤ)) rfl (hLift ha hd))
    dsimp [foldRoot]
    split_ifs <;> omega
  have hFoldRoot {a : ℕ} (ha : 1 ≤ a) (haN : a < 8 * m) (hd : 8 * m ∣ a ^ 2 - 1) :
      8 * (m : ℤ) ∣ (foldRoot a : ℤ) ^ 2 - 1 := by
    have haRoot := hLift ha hd
    dsimp [foldRoot]
    split_ifs
    · exact haRoot
    · refine root_of_signed_shift (q := 1) (Or.inr ?_) haRoot
      push_cast [Nat.cast_sub (by omega : a ≤ 4 * m)] <;> ring
    · refine root_of_signed_shift (q := -1) (Or.inl ?_) haRoot
      push_cast [Nat.cast_sub (by omega : 4 * m ≤ a)] <;> ring
    · refine root_of_signed_shift (q := 2) (Or.inr ?_) haRoot
      push_cast [Nat.cast_sub (by omega : a ≤ 8 * m)] <;> ring
  have hDecodeBounds {r : ℕ} (hr : 1 ≤ r) (hrM : r < 2 * m) (i : Fin 4) :
      1 ≤ decode r i ∧ decode r i < 8 * m := by
    dsimp [decode]
    split_ifs <;> omega
  have hDecodeRoot {r : ℕ} (hr : 1 ≤ r) (hrM : r < 2 * m) (i : Fin 4)
      (hd : 8 * (m : ℤ) ∣ (r : ℤ) ^ 2 - 1) : 8 * m ∣ (decode r i) ^ 2 - 1 := by
    apply (dvd_square_sub_one_iff (hDecodeBounds hr hrM i).1).mp
    rw [hEight]
    dsimp [decode]
    split_ifs
    · exact hd
    · refine root_of_signed_shift (q := 1) (Or.inr ?_) hd
      push_cast [Nat.cast_sub (by omega : r ≤ 4 * m)] <;> ring
    · refine root_of_signed_shift (q := 1) (Or.inl ?_) hd
      push_cast <;> ring
    · refine root_of_signed_shift (q := 2) (Or.inr ?_) hd
      push_cast [Nat.cast_sub (by omega : r ≤ 8 * m)] <;> ring
  have hDecodeInj {r s : ℕ} {i j : Fin 4}
      (hr : 1 ≤ r) (hrM : r < 2 * m) (hs : 1 ≤ s) (hsM : s < 2 * m)
      (heq : decode r i = decode s j) : r = s ∧ i = j := by
    have hi := i.isLt
    have hj := j.isLt
    have h : r = s ∧ i.val = j.val := by
      dsimp [decode] at heq
      split_ifs at heq <;> (constructor <;> omega)
    exact ⟨h.1, Fin.ext h.2⟩
  have hFoldInj {a b : ℕ} (ha : a ∈ chosen) (hb : b ∈ chosen)
      (heq : foldRoot a = foldRoot b) : a = b := by
    have ha' := Finset.mem_erase.mp ha
    have hb' := Finset.mem_erase.mp hb
    obtain ⟨ha1, haN, hna, han⟩ := member_conditions ha'.2
    obtain ⟨hb1, hbN, hnb, hbn⟩ := member_conditions hb'.2
    have haRoot := (dvd_square_sub_one_iff ha1).mpr hna
    have hbRoot := (dvd_square_sub_one_iff hb1).mpr hnb
    have haDiv := (dvd_square_sub_one_iff (show 1 ≤ 8 * m by omega)).mpr han
    have hbDiv := (dvd_square_sub_one_iff (show 1 ≤ 8 * m by omega)).mpr hbn
    have hCases : a = b ∨ a + b = 8 * m ∨ a + b = 4 * m ∨ a + b = 12 * m ∨
        b = 4 * m + a ∨ a = 4 * m + b := by
      dsimp [foldRoot] at heq
      split_ifs at heq <;> omega
    rcases hCases with hEqual | hSum | hLower | hUpper | hShift | hShift
    · exact hEqual
    all_goals exfalso
    · exact no_interior_pair (by omega) (by omega) (by omega) haRoot hbRoot haDiv hbDiv
    · exact no_lower_or_shift_pair (by exact_mod_cast hm) hEight (by omega) (by omega)
        (Or.inr (by omega)) haRoot hbRoot haDiv hbDiv
    · exact no_upper_pair (by exact_mod_cast hm) hEight (by omega) (by omega)
        (by omega) (by omega) (odd_root hEight haRoot) (by omega) haRoot hbRoot haDiv hbDiv
    · exact no_lower_or_shift_pair (by exact_mod_cast hm) hEight (by omega) (by omega)
        (Or.inl (by omega)) haRoot hbRoot haDiv hbDiv
    · exact no_lower_or_shift_pair (by exact_mod_cast hm) hEight (by omega) (by omega)
        (Or.inl (by omega)) hbRoot haRoot hbDiv haDiv
  have hMap : Set.MapsTo expand (↑source : Set (ℕ × Fin 4)) (↑roots : Set ℕ) := by
    rintro ⟨a, i⟩ hp
    have ha : a ∈ chosen := (Finset.mem_product.mp hp).1
    obtain ⟨ha1, haN, hna, _⟩ := member_conditions (Finset.mem_erase.mp ha).2
    obtain ⟨hr1, hrM⟩ := hFoldBounds ha1 haN hna
    obtain ⟨hb1, hbN⟩ := hDecodeBounds hr1 hrM i
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb1, hbN⟩,
      hDecodeRoot hr1 hrM i (hFoldRoot ha1 haN hna)⟩
  have hInj : Set.InjOn expand (↑source : Set (ℕ × Fin 4)) := by
    rintro ⟨a, i⟩ hap ⟨b, j⟩ hbp heq
    have ha : a ∈ chosen := (Finset.mem_product.mp hap).1
    have hb : b ∈ chosen := (Finset.mem_product.mp hbp).1
    obtain ⟨ha1, haN, hna, _⟩ := member_conditions (Finset.mem_erase.mp ha).2
    obtain ⟨hb1, hbN, hnb, _⟩ := member_conditions (Finset.mem_erase.mp hb).2
    obtain ⟨hra1, hraM⟩ := hFoldBounds ha1 haN hna
    obtain ⟨hrb1, hrbM⟩ := hFoldBounds hb1 hbN hnb
    obtain ⟨hFold, hIndex⟩ := hDecodeInj hra1 hraM hrb1 hrbM heq
    exact Prod.ext (hFoldInj ha hb hFold) hIndex
  have hCount : chosen.card * 4 ≤ roots.card := by
    have hProduct := Finset.card_le_card_of_injOn expand hMap hInj
    change (chosen.product (Finset.univ : Finset (Fin 4))).card ≤ roots.card at hProduct
    rwa [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hProduct
  have hCover : setA (8 * m) ⊆ insert (8 * m - 1) chosen := by
    intro a ha
    by_cases h : a = 8 * m - 1
    · simp [h]
    · simp [chosen, h, ha]
  have hDrop := Finset.card_le_card hCover
  have hInsert := Finset.card_insert_le (8 * m - 1) chosen
  change 4 * (setA (8 * m)).card ≤ roots.card + 4
  omega

private theorem card_bound_eight (m : ℕ) (hm : 2 ≤ m) :
    4 * (setA (8 * m)).card ≤
      ((Finset.Ico 1 (8 * m)).filter fun a => 8 * m ∣ a ^ 2 - 1).card + 4 := by
  by_cases h : 7 ≤ m
  · exact card_bound_eight_large m h
  · interval_cases m <;> decide +kernel


end

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R3.H2 := by
  intro hOdd hEven n hn hp
  by_cases h : 4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card
  · by_cases hParity : n % 2 = 0
    · by_cases hCase : ¬ 8 ∣ n ∨ 8 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card
      · exact hEven n hn hp hParity h hCase
      · push_neg at hCase
        obtain ⟨m, rfl⟩ := hCase.1
        by_cases hSmall : m = 1
        · subst m
          decide +kernel
        · have hm : 2 ≤ m := by omega
          have hbound := card_bound_eight m hm
          omega
    · exact hOdd n hn hp (by omega) h
  · have hbound := card_bound n hn
    omega

end OMA.R_arxiv_2603_17434_R3_H2_R2
