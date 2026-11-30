import OMAReductions.R_arxiv_2603_17434_R3

/-!
For the simultaneous divisor set of Cherukupally, a pair of interior members
cannot sum to the modulus. Reflection therefore sends every interior member
to a different square root of unity outside the divisor set. This proves the
desired inequality whenever there are at most four square roots of unity.
-/

namespace OMA.R_arxiv_2603_17434_R3_H2_R2

open OMA.S_arxiv_2603_17434

/-- The remaining odd composite moduli have more than four square roots. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 2 = 1 →
    4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card → (setA n).card ≤ 3

/-- The remaining even composite moduli have more than four square roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 2 = 0 →
    4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card → (setA n).card ≤ 3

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

end

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R3.H2 := by
  intro hOdd hEven n hn hp
  by_cases h : 4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card
  · by_cases hParity : n % 2 = 0
    · exact hEven n hn hp hParity h
    · exact hOdd n hn hp (by omega) h
  · have hbound := card_bound n hn
    omega

end OMA.R_arxiv_2603_17434_R3_H2_R2
