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
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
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
      simp [hnm, h] at hnpos
    obtain ⟨r, z, hpz, hmz⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
    have hnz : n = p ^ (e + r) * z := by rw [hnm, hmz, pow_add, mul_assoc]
    have hzpos : 0 < z := by
      have hpos : 0 < p ^ (e + r) * z := hnz ▸ hnpos
      exact Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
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

open scoped BigOperators

private def lowerDivisorWeight (p : ℕ) : ℕ :=
  if p = 5 then 5 else if p = 7 then 7 else 1

private def upperDivisorWeight (p : ℕ) : ℕ :=
  if p = 2 then 8 else if p = 3 then 3 else if p = 5 ∨ p = 7 then 8 else 1

private theorem cube_growth {p k e : ℕ} (hke : k ≤ e)
    (hstart : (k + 2) ^ 3 ≤ p * (k + 1) ^ 3) : (e + 2) ^ 3 ≤ p * (e + 1) ^ 3 := by
  have hmul : (e + 2) * (k + 1) ≤ (e + 1) * (k + 2) := by nlinarith
  have hpos : 0 < (k + 1) ^ 3 := by positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    (e + 2) ^ 3 * (k + 1) ^ 3 = ((e + 2) * (k + 1)) ^ 3 := by rw [mul_pow]
    _ ≤ ((e + 1) * (k + 2)) ^ 3 := Nat.pow_le_pow_left hmul 3
    _ = (e + 1) ^ 3 * (k + 2) ^ 3 := by rw [mul_pow]
    _ ≤ (e + 1) ^ 3 * (p * (k + 1) ^ 3) := Nat.mul_le_mul_left _ hstart
    _ = p * (e + 1) ^ 3 * (k + 1) ^ 3 := by ring

private theorem weighted_cube_bound {p lo hi k : ℕ}
    (hstart : (k + 2) ^ 3 ≤ p * (k + 1) ^ 3)
    (hseed : ∀ e ≤ k, lo * (e + 1) ^ 3 ≤ hi * p ^ e)
    (e : ℕ) : lo * (e + 1) ^ 3 ≤ hi * p ^ e := by
  induction e with
  | zero => exact hseed 0 (Nat.zero_le k)
  | succ e ih =>
    by_cases hs : e + 1 ≤ k
    · exact hseed (e + 1) hs
    · rw [pow_succ]
      calc
        lo * (e + 1 + 1) ^ 3 ≤ lo * (p * (e + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (cube_growth (by omega) hstart)
        _ = p * (lo * (e + 1) ^ 3) := by ring
        _ ≤ p * (hi * p ^ e) := Nat.mul_le_mul_left _ ih
        _ = hi * (p ^ e * p) := by ring

private theorem prime_pow_divisor_weight_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    lowerDivisorWeight p * (e + 1) ^ 3 ≤ upperDivisorWeight p * p ^ e := by
  by_cases h2 : p = 2
  · subst p
    change 1 * (e + 1) ^ 3 ≤ 8 * 2 ^ e
    exact weighted_cube_bound (k := 3) (by decide) (by intro j hj; interval_cases j <;> decide) e
  by_cases h3 : p = 3
  · subst p
    change 1 * (e + 1) ^ 3 ≤ 3 * 3 ^ e
    exact weighted_cube_bound (k := 2) (by decide) (by intro j hj; interval_cases j <;> decide) e
  by_cases h5 : p = 5
  · subst p
    change 5 * (e + 1) ^ 3 ≤ 8 * 5 ^ e
    exact weighted_cube_bound (k := 1) (by decide) (by intro j hj; interval_cases j <;> decide) e
  by_cases h7 : p = 7
  · subst p
    change 7 * (e + 1) ^ 3 ≤ 8 * 7 ^ e
    exact weighted_cube_bound (k := 1) (by decide) (by intro j hj; interval_cases j <;> decide) e
  have h8 : 8 ≤ p := by
    by_contra! h
    have hp2 := hp.two_le
    interval_cases p <;> contradiction
  have hpow : (e + 1) ^ 3 ≤ p ^ e := calc
    (e + 1) ^ 3 ≤ ((2 : ℕ) ^ e) ^ 3 := Nat.pow_le_pow_left (succ_le_pow (by decide) e) 3
    _ = ((2 : ℕ) ^ 3) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e 3]
    _ ≤ p ^ e := Nat.pow_le_pow_left h8 e
  simpa [lowerDivisorWeight, upperDivisorWeight, h2, h3, h5, h7] using hpow

private theorem factorization_eq_zero_of_not_mem {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  have h' : p ∉ n.factorization.support := by simpa only [Nat.support_factorization] using h
  simpa only [Finsupp.mem_support_iff, not_ne_iff] using h'

private theorem card_divisors_on_superset {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hsub : n.primeFactors ⊆ s) :
    (∏ p ∈ s, (n.factorization p + 1)) = n.divisors.card := by
  rw [Nat.card_divisors hn]
  symm
  apply Finset.prod_subset hsub
  intro p _ hp
  simp [factorization_eq_zero_of_not_mem hp]

/-- A cubic bound for the divisor count with a rational explicit constant. -/
theorem divisor_count_cube_bound {n : ℕ} (hn : n ≠ 0) :
    35 * n.divisors.card ^ 3 ≤ 1536 * n := by
  let small : Finset ℕ := {2, 3, 5, 7}
  let s := n.primeFactors ∪ small
  have hlower : (∏ p ∈ s, lowerDivisorWeight p) = 35 := by
    calc
      _ = ∏ p ∈ small, lowerDivisorWeight p :=
        (Finset.prod_subset (Finset.subset_union_right : small ⊆ s) (by
          intro p _ hp
          have hh : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by simpa [small] using hp
          simp [lowerDivisorWeight, hh.2.2.1, hh.2.2.2])).symm
      _ = 35 := by decide
  have hupper : (∏ p ∈ s, upperDivisorWeight p) = 1536 := by
    calc
      _ = ∏ p ∈ small, upperDivisorWeight p :=
        (Finset.prod_subset (Finset.subset_union_right : small ⊆ s) (by
          intro p _ hp
          have hh : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by simpa [small] using hp
          simp [upperDivisorWeight, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2])).symm
      _ = 1536 := by decide
  have hfactor : (∏ p ∈ s, p ^ n.factorization p) = n := by
    calc
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_subset (Finset.subset_union_left : n.primeFactors ⊆ s) (by
          intro p _ hp
          simp [factorization_eq_zero_of_not_mem hp])).symm
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  have hcard := card_divisors_on_superset hn (Finset.subset_union_left : n.primeFactors ⊆ s)
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · simp [small] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hle : (∏ p ∈ s, lowerDivisorWeight p * (n.factorization p + 1) ^ 3) ≤
      ∏ p ∈ s, upperDivisorWeight p * p ^ n.factorization p :=
    Finset.prod_le_prod' (fun p hp => prime_pow_divisor_weight_bound (hprime p hp) _)
  calc
    35 * n.divisors.card ^ 3 = 35 * (∏ p ∈ s, (n.factorization p + 1)) ^ 3 := by rw [hcard]
    _ ≤ 1536 * n := by
      simpa only [Finset.prod_mul_distrib, Finset.prod_pow, hlower, hupper, hfactor] using hle

theorem divisor_count_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let s := (a * b).primeFactors ∪ a.primeFactors ∪ b.primeFactors
  have habs : (a * b).primeFactors ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have has : a.primeFactors ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hbs : b.primeFactors ⊆ s := Finset.subset_union_right
  calc
    (a * b).divisors.card = ∏ p ∈ s, ((a * b).factorization p + 1) :=
      (card_divisors_on_superset (mul_ne_zero ha hb) habs).symm
    _ ≤ ∏ p ∈ s, ((a.factorization p + 1) * (b.factorization p + 1)) := by
      apply Finset.prod_le_prod'
      intro p _
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
      nlinarith [Nat.zero_le (a.factorization p * b.factorization p)]
    _ = a.divisors.card * b.divisors.card := by
      rw [Finset.prod_mul_distrib, card_divisors_on_superset ha has, card_divisors_on_superset hb hbs]

/-- The finite index bound used in the exact integer verification of the witnesses. -/
theorem solution_index_bound {c n : ℕ} (hn : n ∈ solutions c) :
    35 * n.divisors.card ^ 2 ≤ 1536 * min c (c.divisors.card ^ 3) := by
  obtain ⟨hnpos, hnrel⟩ := hn
  let d := n.divisors.card
  have heq : n = c * d := hnrel
  have hcd : 0 < c * d := heq ▸ hnpos
  have hc : c ≠ 0 := by intro h; simp [h] at hcd
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at hcd
  change 35 * d ^ 2 ≤ 1536 * min c (c.divisors.card ^ 3)
  have hcube : 35 * d ^ 3 ≤ 1536 * n := divisor_count_cube_bound (ne_of_gt hnpos)
  have hfirst : 35 * d ^ 2 ≤ 1536 * c := by
    apply le_of_mul_le_mul_right _ hd
    calc
      35 * d ^ 2 * d = 35 * d ^ 3 := by ring
      _ ≤ 1536 * n := hcube
      _ = 1536 * c * d := by rw [heq, mul_assoc]
  have hdiv : d ≤ c.divisors.card * d.divisors.card := by
    calc
      d = (c * d).divisors.card := congrArg (fun x : ℕ => x.divisors.card) heq
      _ ≤ _ := divisor_count_mul_le hc (ne_of_gt hd)
  have hsecond : 35 * d ^ 2 ≤ 1536 * c.divisors.card ^ 3 := by
    apply le_of_mul_le_mul_right _ hd
    calc
      35 * d ^ 2 * d = 35 * d ^ 3 := by ring
      _ ≤ 35 * (c.divisors.card * d.divisors.card) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdiv 3)
      _ = c.divisors.card ^ 3 * (35 * d.divisors.card ^ 3) := by ring
      _ ≤ c.divisors.card ^ 3 * (1536 * d) :=
        Nat.mul_le_mul_left _ (divisor_count_cube_bound (ne_of_gt hd))
      _ = 1536 * c.divisors.card ^ 3 * d := by ring
  by_cases h : c ≤ c.divisors.card ^ 3
  · simpa [min_eq_left h] using hfirst
  · simpa [min_eq_right (Nat.le_of_not_ge h)] using hsecond

end OMA.S_mo_467751

#print axioms OMA.S_mo_467751.solutions_mul_prime_pow
#print axioms OMA.S_mo_467751.solutions_ncard_mul_prime_pow
#print axioms OMA.S_mo_467751.multiplicity_occurs_unboundedly
#print axioms OMA.S_mo_467751.divisor_count_cube_bound
#print axioms OMA.S_mo_467751.divisor_count_mul_le
#print axioms OMA.S_mo_467751.solution_index_bound
