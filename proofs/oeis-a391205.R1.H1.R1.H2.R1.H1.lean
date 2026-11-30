import OMAReductions.R_oeis_a391205_R1_H1_R1_H2_R1

/-!
Write the base as `B*t-1`, with `B = 10^j`. Modulo `B^3` the first three
binomial terms determine the two decimal digits at the start of the blocks
above `B` and `B^2`. If `12*t < B`, the borrow into the second block is known
for every exponent between 1 and 12. The finite checks concern only `t mod 100`.
-/

open OMA.R_oeis_a391205_R1

private def misses (z : ℤ) : Prop := z % 10 ≠ 7 ∧ z / 10 % 10 ≠ 7

private instance (z : ℤ) : Decidable (misses z) := by
  unfold misses
  infer_instance

private def firstBlock (k : ℕ) (t : ℤ) : ℤ :=
  if k % 2 = 0 then -(k : ℤ) * t else (k : ℤ) * t - 1

private def secondBlock (k : ℕ) (t : ℤ) : ℤ :=
  if k % 2 = 0 then (k.choose 2 : ℤ) * t ^ 2 - 1 else -(k.choose 2 : ℤ) * t ^ 2

private def residues : Finset ℕ := {1, 17, 47, 49, 51, 85, 99}

private theorem firstCheck : ∀ r : Fin 100, r.val % 10 ≠ 0 →
    (∀ k : Fin 15, misses (firstBlock k.val r.val)) → r.val ∈ residues := by
  decide +kernel

private theorem secondCheck : ∀ r : Fin 100, r.val ∈ residues →
    ∃ k : Fin 13, 0 < k.val ∧ ¬ misses (secondBlock k.val r.val) := by
  decide +kernel

private theorem misses_shift (z q : ℤ) : misses (z + 100 * q) ↔ misses z := by
  unfold misses
  omega

private theorem first_shift (k : ℕ) (t q : ℤ) :
    misses (firstBlock k (t + 100 * q)) ↔ misses (firstBlock k t) := by
  by_cases h : k % 2 = 0
  · simp only [firstBlock, if_pos h]
    rw [show -(k : ℤ) * (t + 100 * q) = -(k : ℤ) * t + 100 * (-(k : ℤ) * q) by ring]
    exact misses_shift _ _
  · simp only [firstBlock, if_neg h]
    rw [show (k : ℤ) * (t + 100 * q) - 1 = (k : ℤ) * t - 1 + 100 * ((k : ℤ) * q) by ring]
    exact misses_shift _ _

private theorem second_shift (k : ℕ) (t q : ℤ) :
    misses (secondBlock k (t + 100 * q)) ↔ misses (secondBlock k t) := by
  let c : ℤ := k.choose 2
  let w := q * (2 * t + 100 * q)
  have hsq : (t + 100 * q) ^ 2 = t ^ 2 + 100 * w := by dsimp [w]; ring
  by_cases h : k % 2 = 0
  · simp only [secondBlock, if_pos h, hsq]
    change misses (c * (t ^ 2 + 100 * w) - 1) ↔ misses (c * t ^ 2 - 1)
    rw [show c * (t ^ 2 + 100 * w) - 1 = c * t ^ 2 - 1 + 100 * (c * w) by ring]
    exact misses_shift _ _
  · simp only [secondBlock, if_neg h, hsq]
    change misses (-c * (t ^ 2 + 100 * w)) ↔ misses (-c * t ^ 2)
    rw [show -c * (t ^ 2 + 100 * w) = -c * t ^ 2 + 100 * (-c * w) by ring]
    exact misses_shift _ _

private theorem expansion (x : ℤ) (k : ℕ) :
    ∃ q : ℤ, (x - 1) ^ k = (-1 : ℤ) ^ k * (1 - (k : ℤ) * x + (k.choose 2 : ℤ) * x ^ 2) + x ^ 3 * q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, eq⟩ := ih
    have hc : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]
    refine ⟨(-1 : ℤ) ^ k * (k.choose 2 : ℤ) + q * (x - 1), ?_⟩
    rw [pow_succ (x - 1) k, eq, pow_succ (-1 : ℤ) k, hc, Nat.cast_succ]
    ring

private theorem quotient {y b q r : ℤ} (hb : 0 < b) (hr : 0 ≤ r) (hlt : r < b)
    (h : y = r + b * q) : y / b = q := by
  rw [h, Int.add_mul_ediv_left _ _ (ne_of_gt hb), Int.ediv_eq_zero_of_lt hr hlt, zero_add]

private theorem two_digits {n : ℕ} (j : ℕ) (hn : 7 ∉ Nat.digits 10 n) :
    misses ((n : ℤ) / (10 : ℤ) ^ j) := by
  have h₁ : n / 10 ^ j % 10 ≠ 7 := fun h => hn (mem7 j n h)
  have h₂ : n / 10 ^ j / 10 % 10 ≠ 7 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    exact fun h => hn (mem7 (j + 1) n h)
  unfold misses
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R1_H2_R1.H1 := by
  intro t j hj ht absent
  have ht0 : 0 < t := by omega
  let B : ℤ := (10 : ℤ) ^ j
  have hB : 100 ≤ B := by
    change (10 : ℤ) ^ 2 ≤ (10 : ℤ) ^ j
    gcongr
  have hB0 : 0 < B := by omega
  obtain ⟨K, hK⟩ : (100 : ℤ) ∣ B := by
    refine ⟨(10 : ℤ) ^ (j - 2), ?_⟩
    change (10 : ℤ) ^ j = (10 : ℤ) ^ 2 * (10 : ℤ) ^ (j - 2)
    rw [← pow_add, show 2 + (j - 2) = j by omega]
  have castBase : ((10 ^ j * t - 1 : ℕ) : ℤ) = B * t - 1 := by
    have hp : 0 < (10 : ℕ) ^ j * t := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ 10 ^ j * t)]
    simp [B]
  have avoid (k e : ℕ) (hk : k ≤ 14) :
      misses (((B * (t : ℤ) - 1) ^ k) / (10 : ℤ) ^ e) := by
    simpa only [Nat.cast_pow, castBase] using two_digits e (absent k hk)
  have firstMiss (k : ℕ) (hk : k ≤ 14) : misses (firstBlock k t) := by
    obtain ⟨q, he⟩ := expansion (B * t) k
    have hd := avoid k j hk
    change misses (((B * (t : ℤ) - 1) ^ k) / B) at hd
    let c : ℤ := k.choose 2
    by_cases ev : k % 2 = 0
    · have hneg : (-1 : ℤ) ^ k = 1 := by simp [neg_one_pow_eq_ite, Nat.even_iff, ev]
      let w := c * (t : ℤ) ^ 2 + B * (t : ℤ) ^ 3 * q
      have eq : (B * (t : ℤ) - 1) ^ k = 1 + B * (firstBlock k t + B * w) := by
        rw [he, hneg]
        simp only [firstBlock, if_pos ev]
        dsimp [w, c]
        ring
      rw [quotient hB0 (by norm_num) (by omega) eq, hK] at hd
      rw [show firstBlock k t + 100 * K * w = firstBlock k t + 100 * (K * w) by ring,
        misses_shift] at hd
      exact hd
    · have hneg : (-1 : ℤ) ^ k = -1 := by simp [neg_one_pow_eq_ite, Nat.even_iff, ev]
      let w := -c * (t : ℤ) ^ 2 + B * (t : ℤ) ^ 3 * q
      have eq : (B * (t : ℤ) - 1) ^ k = B - 1 + B * (firstBlock k t + B * w) := by
        rw [he, hneg]
        simp only [firstBlock, if_neg ev]
        dsimp [w, c]
        ring
      rw [quotient hB0 (by omega) (by omega) eq, hK] at hd
      rw [show firstBlock k t + 100 * K * w = firstBlock k t + 100 * (K * w) by ring,
        misses_shift] at hd
      exact hd
  let r : Fin 100 := ⟨t % 100, Nat.mod_lt _ (by decide)⟩
  have htr : (t : ℤ) = (r.val : ℤ) + 100 * (↑(t / 100) : ℤ) := by
    dsimp [r]
    omega
  have hr : r.val ∈ residues := by
    apply firstCheck
    · dsimp [r]; omega
    · intro k
      apply (first_shift k.val r.val (t / 100 : ℕ)).mp
      rw [← htr]
      exact firstMiss k.val (by omega : k.val ≤ 14)
  refine ⟨hr, ?_⟩
  by_contra! far
  have bmod : (10 : ℕ) ^ j ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow j
  have hstrict : 12 * (t : ℤ) < B := by
    have hne : (10 : ℕ) ^ j ≠ 12 * t := by
      intro eq
      change 10 ^ j % 3 = 1 % 3 at bmod
      rw [eq] at bmod
      omega
    have h : 12 * t < (10 : ℕ) ^ j := lt_of_le_of_ne far (Ne.symm hne)
    change 12 * (t : ℤ) < (10 : ℤ) ^ j
    exact_mod_cast h
  obtain ⟨k, hk0, hkbad⟩ := secondCheck r hr
  have hk12 : k.val ≤ 12 := by omega
  have hkt : 0 < (k.val : ℤ) * t := by positivity
  have hktB : (k.val : ℤ) * t < B := by
    calc
      _ ≤ 12 * (t : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk12) (by positivity)
      _ < B := hstrict
  have hd := avoid k.val (j + j) (by omega)
  rw [pow_add] at hd
  change misses (((B * (t : ℤ) - 1) ^ k.val) / (B * B)) at hd
  obtain ⟨q, he⟩ := expansion (B * t) k.val
  have hBB : 0 < B * B := mul_pos hB0 hB0
  have bdlo : B ≤ B * ((k.val : ℤ) * t) := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ (k.val : ℤ) * t by omega) hB0.le
  have bdhi : B * ((k.val : ℤ) * t) < B * B := mul_lt_mul_of_pos_left hktB hB0
  have secondMiss : misses (secondBlock k.val t) := by
    by_cases ev : k.val % 2 = 0
    · have hneg : (-1 : ℤ) ^ k.val = 1 := by simp [neg_one_pow_eq_ite, Nat.even_iff, ev]
      have eq : (B * (t : ℤ) - 1) ^ k.val =
          (B * B - B * ((k.val : ℤ) * t) + 1) +
            B * B * (secondBlock k.val t + B * ((t : ℤ) ^ 3 * q)) := by
        rw [he, hneg]
        simp only [secondBlock, if_pos ev]
        ring
      rw [quotient hBB (by omega) (by omega) eq, hK] at hd
      rw [show secondBlock k.val t + 100 * K * ((t : ℤ) ^ 3 * q) =
        secondBlock k.val t + 100 * (K * ((t : ℤ) ^ 3 * q)) by ring, misses_shift] at hd
      exact hd
    · have hneg : (-1 : ℤ) ^ k.val = -1 := by simp [neg_one_pow_eq_ite, Nat.even_iff, ev]
      have eq : (B * (t : ℤ) - 1) ^ k.val =
          (B * ((k.val : ℤ) * t) - 1) +
            B * B * (secondBlock k.val t + B * ((t : ℤ) ^ 3 * q)) := by
        rw [he, hneg]
        simp only [secondBlock, if_neg ev]
        ring
      rw [quotient hBB (by omega) (by omega) eq, hK] at hd
      rw [show secondBlock k.val t + 100 * K * ((t : ℤ) ^ 3 * q) =
        secondBlock k.val t + 100 * (K * ((t : ℤ) ^ 3 * q)) by ring, misses_shift] at hd
      exact hd
  rw [htr] at secondMiss
  exact hkbad ((second_shift k.val _ _).mp secondMiss)
