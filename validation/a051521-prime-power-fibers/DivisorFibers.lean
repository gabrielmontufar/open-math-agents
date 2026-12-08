import Mathlib

namespace OMA.S_mo_467751

/-- The solution set from the pinned Left to Solve statement `mo-467751`. -/
def solutions (c : ℕ) : Set ℕ := {n | 0 < n ∧ n = c * (Nat.divisors n).card}

private theorem count_divisors_prime_pow_mul {p z : ℕ} (hp : p.Prime) (hz : ¬ p ∣ z)
    (r : ℕ) : (p ^ r * z).divisors.card = (r + 1) * z.divisors.card := by
  have hcop : (p ^ r).Coprime z := (hp.coprime_iff_not_dvd.mpr hz).pow_left r
  rw [hcop.card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem succ_le_pow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : k + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih hp
    omega

private theorem mul_le_pow {p r : ℕ} (hp : 2 ≤ p) (hr : 0 < r) : r * p ≤ p ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [pow_succ]
  exact Nat.mul_le_mul_right p (succ_le_pow hp k)

private theorem exponent_eq_zero {p a b r z : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hz : 0 < z) (hlarge : 2 * (a * b) < p)
    (heq : p ^ r * z = a * (b + r) * z.divisors.card) : r = 0 := by
  by_contra hne
  have hr : 0 < r := Nat.pos_of_ne_zero hne
  have hbound : p ^ r ≤ a * (b + r) := by
    exact le_of_mul_le_mul_right (heq.le.trans (Nat.mul_le_mul_left _ (Nat.card_divisors_le_self z))) hz
  have hsum : b + r ≤ b * (2 * r) := by
    have hbr : r ≤ b * r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ b by omega)
    have hbbr : b ≤ b * r := by simpa using Nat.mul_le_mul_left b (show 1 ≤ r by omega)
    rw [Nat.mul_comm 2 r, ← Nat.mul_assoc, Nat.mul_two]
    omega
  have hlt : a * (b + r) < p ^ r := calc
    a * (b + r) ≤ a * (b * (2 * r)) := Nat.mul_le_mul_left a hsum
    _ = 2 * (a * b) * r := by ring
    _ < p * r := Nat.mul_lt_mul_of_pos_right hlarge hr
    _ = r * p := Nat.mul_comm _ _
    _ ≤ p ^ r := mul_le_pow hp.two_le hr
  exact (not_lt_of_ge hbound) hlt

private theorem prime_not_dvd_solution {p c n : ℕ} (hp : p.Prime) (hlarge : 2 * c < p)
    (hn : n ∈ solutions c) : ¬ p ∣ n := by
  obtain ⟨hnpos, hnrel⟩ := hn
  obtain ⟨r, z, hpz, hfact⟩ := Nat.exists_eq_pow_mul_and_not_dvd (ne_of_gt hnpos) p hp.ne_one
  have hzpos : 0 < z := by
    have hpos : 0 < p ^ r * z := hfact ▸ hnpos
    exact Nat.pos_of_ne_zero (fun h => by simpa [h] using hpos)
  have heq : p ^ r * z = c * (1 + r) * z.divisors.card := by
    calc
      p ^ r * z = n := hfact.symm
      _ = c * n.divisors.card := hnrel
      _ = c * (1 + r) * z.divisors.card := by
        rw [hfact, count_divisors_prime_pow_mul hp hpz]
        ring
  have hr := exponent_eq_zero hp (by decide : 0 < (1 : ℕ)) hzpos (by simpa using hlarge) heq
  simpa [hfact, hr] using hpz

/-- For a sufficiently large prime, removing the prescribed prime power gives a bijection
    between the fibers at `a * p^e` and at `a * (e + 1)`. -/
theorem solutions_mul_prime_pow {a p e : ℕ} (hp : p.Prime) (hlarge : 2 * (a * (e + 1)) < p) :
    solutions (a * p ^ e) = (fun z => p ^ e * z) '' solutions (a * (e + 1)) := by
  ext n
  constructor
  · rintro ⟨hnpos, hnrel⟩
    obtain ⟨m, hnm⟩ : p ^ e ∣ n := ⟨a * n.divisors.card, by
      calc
        n = a * p ^ e * n.divisors.card := hnrel
        _ = p ^ e * (a * n.divisors.card) := by ring⟩
    have hm : m ≠ 0 := by
      intro h
      simpa [hnm, h] using hnpos
    obtain ⟨r, z, hpz, hmz⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
    have hnz : n = p ^ (e + r) * z := by rw [hnm, hmz, pow_add, mul_assoc]
    have hzpos : 0 < z := by
      have hpos : 0 < p ^ (e + r) * z := hnz ▸ hnpos
      exact Nat.pos_of_ne_zero (fun h => by simpa [h] using hpos)
    have heq : p ^ r * z = a * (e + 1 + r) * z.divisors.card := by
      apply mul_left_cancel₀ (pow_ne_zero e hp.ne_zero)
      calc
        p ^ e * (p ^ r * z) = n := by rw [hnm, hmz]
        _ = a * p ^ e * n.divisors.card := hnrel
        _ = p ^ e * (a * (e + 1 + r) * z.divisors.card) := by
          rw [hnz, count_divisors_prime_pow_mul hp hpz]
          ring
    have hr := exponent_eq_zero hp (Nat.succ_pos e) hzpos hlarge heq
    exact ⟨z, ⟨hzpos, by simpa [hr] using heq⟩, by simpa [hr] using hnz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hpz := prime_not_dvd_solution hp hlarge hz
    have hzpos : 0 < z := hz.1
    have hzrel : z = a * (e + 1) * z.divisors.card := hz.2
    refine ⟨Nat.mul_pos (pow_pos hp.pos e) hzpos, ?_⟩
    rw [count_divisors_prime_pow_mul hp hpz]
    calc
      p ^ e * z = p ^ e * (a * (e + 1) * z.divisors.card) := congrArg (p ^ e * ·) hzrel
      _ = a * p ^ e * ((e + 1) * z.divisors.card) := by ring

theorem solutions_ncard_mul_prime_pow {a p e : ℕ} (hp : p.Prime)
    (hlarge : 2 * (a * (e + 1)) < p) :
    (solutions (a * p ^ e)).ncard = (solutions (a * (e + 1))).ncard := by
  rw [solutions_mul_prime_pow hp hlarge]
  exact Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (pow_ne_zero e hp.ne_zero) h)

/-- Any multiplicity realized at an input `c ≥ 2` is realized at arbitrarily large inputs. -/
theorem multiplicity_occurs_unboundedly {c : ℕ} (hc : 2 ≤ c) (B : ℕ) :
    ∃ d > B, (solutions d).ncard = (solutions c).ncard := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 2 * c + 1)
  have hlarge : 2 * (1 * ((c - 1) + 1)) < p := by simp; omega
  have h := solutions_ncard_mul_prime_pow hp hlarge
  have hc' : c - 1 + 1 = c := by omega
  have hep : p ≤ p ^ (c - 1) := calc
    p ≤ (c - 1) * p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ c - 1 by omega)
    _ ≤ _ := mul_le_pow hp.two_le (by omega)
  exact ⟨p ^ (c - 1), by omega, by simpa [hc'] using h⟩

end OMA.S_mo_467751

#print axioms OMA.S_mo_467751.solutions_mul_prime_pow
#print axioms OMA.S_mo_467751.solutions_ncard_mul_prime_pow
#print axioms OMA.S_mo_467751.multiplicity_occurs_unboundedly
