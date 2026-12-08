import Mathlib

namespace Erdos387

open Filter

private theorem factorial_mul_choose_eq_product (n k : ℕ) :
    k.factorial * n.choose k = ∏ j ∈ Finset.range k, (n - j) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]

private theorem prod_modEq {s : Finset ℕ} {f g : ℕ → ℕ} {m : ℕ}
    (h : ∀ a ∈ s, f a ≡ g a [MOD m]) :
    (∏ a ∈ s, f a) ≡ (∏ a ∈ s, g a) [MOD m] := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Nat.ModEq.refl 1 : 1 ≡ 1 [MOD m])
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem sub_same_modEq {a b j m : ℕ} (h : a ≡ b [MOD m])
    (ha : j ≤ a) (hb : j ≤ b) : a - j ≡ b - j [MOD m] :=
  Nat.ModEq.add_right_cancel' j (by
    simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using h)

/-- Cancelling a term of the descending product characterizes its divisibility. -/
theorem shifted_dvd_choose_iff_factorial {n k i : ℕ} (hn : k ≤ n) (hi : i < k) :
    n - i ∣ n.choose k ↔
      k.factorial ∣ ∏ j ∈ (Finset.range k).erase i, (n - j) := by
  have hni : n - i ≠ 0 := by omega
  have hsplit : (n - i) * (∏ j ∈ (Finset.range k).erase i, (n - j)) =
      k.factorial * n.choose k := by
    rw [Finset.mul_prod_erase (Finset.range k) (fun j => n - j) (Finset.mem_range.mpr hi)]
    exact (factorial_mul_choose_eq_product n k).symm
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ hni
    calc
      _ = k.factorial * n.choose k := hsplit
      _ = (n - i) * (k.factorial * c) := by rw [hc]; ac_rfl
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ k.factorial_ne_zero
    calc
      _ = (n - i) * (∏ j ∈ (Finset.range k).erase i, (n - j)) := hsplit.symm
      _ = k.factorial * ((n - i) * c) := by rw [hc]; ac_rfl

/-- Within the last `k` numerator terms, divisibility depends only on `n mod k!`. -/
theorem shifted_dvd_choose_modEq {n m k i : ℕ} (hn : k ≤ n) (hm : k ≤ m)
    (hi : i < k) (hnm : n ≡ m [MOD k.factorial]) :
    (n - i ∣ n.choose k) ↔ (m - i ∣ m.choose k) := by
  rw [shifted_dvd_choose_iff_factorial hn hi, shifted_dvd_choose_iff_factorial hm hi]
  have h := prod_modEq (s := (Finset.range k).erase i) (f := fun j => n - j)
    (g := fun j => m - j) (m := k.factorial) (by
      intro j hj
      have hj' := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      exact sub_same_modEq hnm (by omega) (by omega))
  exact h.dvd_iff dvd_rfl

/-- The existence of a Schinzel witness for a fixed positive `k` is a finite residue check. -/
theorem schinzel_witness_iff_residue {k : ℕ} (hk : 0 < k) :
    (∃ n : ℕ, ∀ i < k, ¬ (n - i) ∣ n.choose k) ↔
      ∃ r < k.factorial, ∀ i < k, ¬ (k + r - i) ∣ (k + r).choose k := by
  constructor
  · rintro ⟨n, hn⟩
    have hkn : k ≤ n := by
      by_contra! h
      exact hn 0 hk (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)
    let r := (n - k) % k.factorial
    have hnm : k + r ≡ n [MOD k.factorial] := by
      simpa only [r, Nat.add_sub_of_le hkn] using
        (Nat.mod_modEq (n - k) k.factorial).add_left k
    refine ⟨r, Nat.mod_lt _ k.factorial_pos, ?_⟩
    intro i hi hd
    exact hn i hi ((shifted_dvd_choose_modEq (Nat.le_add_right _ _) hkn hi hnm).mp hd)
  · rintro ⟨r, _, hr⟩
    exact ⟨k + r, hr⟩

/-- Offsets outside the last `k` terms are impossible when their `k`th power is smaller
    than the proposed divisor. -/
theorem not_dvd_choose_of_offset_pow_lt {n k i : ℕ} (hi : i ≤ n) (hk : k ≤ i)
    (hgap : i ^ k < n - i) : ¬ (n - i) ∣ n.choose k := by
  intro hd
  have hsource : n - i ∣ ∏ j ∈ Finset.range k, (n - j) := by
    rw [← factorial_mul_choose_eq_product]
    exact hd.trans (dvd_mul_left _ _)
  have hni : n ≡ i [MOD n - i] := ((Nat.modEq_iff_dvd' hi).mpr dvd_rfl).symm
  have hprod := prod_modEq (s := Finset.range k) (f := fun j => n - j) (g := fun j => i - j)
    (m := n - i) (by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact sub_same_modEq hni (by omega) (by omega))
  have htgt : n - i ∣ ∏ j ∈ Finset.range k, (i - j) := (hprod.dvd_iff dvd_rfl).mp hsource
  have hpos : 0 < ∏ j ∈ Finset.range k, (i - j) := by
    apply Finset.prod_pos
    intro j hj
    have hj' := Finset.mem_range.mp hj
    omega
  have hle : (∏ j ∈ Finset.range k, (i - j)) ≤ i ^ k := by
    calc
      _ ≤ ∏ _j ∈ Finset.range k, i := Finset.prod_le_prod' (fun j _ => Nat.sub_le i j)
      _ = _ := by simp
  exact (not_lt_of_ge ((Nat.le_of_dvd hpos htgt).trans hle)) hgap

/-- A single witness excludes near-top divisors throughout its congruence class. -/
theorem divisor_gap_of_congruent_witness {k base n d : ℕ} (hbase : k ≤ base) (hn : k ≤ n)
    (havoid : ∀ i < k, ¬ (base - i) ∣ base.choose k) (hmod : n ≡ base [MOD k.factorial])
    (hd : d ≤ n) (hgap : (n - d) ^ k < d) : ¬ d ∣ n.choose k := by
  let i := n - d
  have hin : i ≤ n := Nat.sub_le _ _
  have hid : n - i = d := by dsimp [i]; omega
  by_cases hi : i < k
  · rw [← hid]
    exact fun h => havoid i hi ((shifted_dvd_choose_modEq hn hbase hi hmod).mp h)
  · simpa only [hid] using
      (not_dvd_choose_of_offset_pow_lt hin (le_of_not_gt hi) (by simpa only [hid] using hgap))

/-- The Schinzel theorem yields, for every sufficiently large non-prime-power `k`,
    a whole residue class of binomial coefficients with a growing gap below `n`. -/
theorem growing_gaps_of_schinzel
    (h : ∀ᶠ k : ℕ in atTop, ¬ IsPrimePow k → ∃ n : ℕ, ∀ i < k, ¬ (n - i) ∣ n.choose k) :
    ∀ᶠ k : ℕ in atTop, ¬ IsPrimePow k →
      ∃ r < k.factorial, ∀ n ≥ k, n ≡ k + r [MOD k.factorial] →
        ∀ d ≤ n, d ∣ n.choose k → d ≤ (n - d) ^ k := by
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with k hk hkpos
  intro hpow
  obtain ⟨r, hr, hav⟩ := schinzel_witness_iff_residue hkpos |>.mp (hk hpow)
  refine ⟨r, hr, ?_⟩
  intro n hn hnmod d hd hdiv
  exact le_of_not_gt (fun hgap =>
    divisor_gap_of_congruent_witness (Nat.le_add_right _ _) hn hav hnmod hd hgap hdiv)

private theorem schinzel_base : ∀ i < 15, ¬ (99215 - i) ∣ (99215 : ℕ).choose 15 := by
  intro i hi
  interval_cases i <;> rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide

/-- Schinzel's example extends to the progression of integers congruent to 99215 modulo 15!. -/
theorem schinzel_progression_gap {n d : ℕ} (hn : 15 ≤ n) (hd : d ≤ n)
    (hmod : n ≡ 99215 [MOD (15 : ℕ).factorial]) (hgap : (n - d) ^ 15 < d) :
    ¬ d ∣ n.choose 15 :=
  divisor_gap_of_congruent_witness (by decide) hn schinzel_base hmod hd hgap

/-- Every fixed-width interval below `n` can be avoided by `n.choose 15` at arbitrarily large `n`. -/
theorem arbitrarily_wide_fixed_divisor_gap (bound width : ℕ) :
    ∃ n ≥ bound, ∀ d ∈ Finset.Ioc (n - width) n, ¬ d ∣ n.choose 15 := by
  let t := max bound (width ^ 15 + width + 1)
  let n := (15 : ℕ).factorial * t + 99215
  have htn : t ≤ n := by
    calc
      t = 1 * t := (one_mul t).symm
      _ ≤ (15 : ℕ).factorial * t := Nat.mul_le_mul_right _ (Nat.factorial_pos _)
      _ ≤ n := Nat.le_add_right _ _
  have hwidth := (le_max_right bound (width ^ 15 + width + 1)).trans htn
  have hn : 15 ≤ n := by dsimp [n]; omega
  refine ⟨n, (le_max_left _ _).trans htn, ?_⟩
  intro d hd
  have ⟨hdlo, hdhi⟩ := Finset.mem_Ioc.mp hd
  have hi : n - d ≤ width := by omega
  have hpow : (n - d) ^ 15 ≤ width ^ 15 := by gcongr
  exact schinzel_progression_gap hn hdhi Nat.ModEq.modulus_mul_add (by omega)

end Erdos387

#print axioms Erdos387.shifted_dvd_choose_iff_factorial
#print axioms Erdos387.shifted_dvd_choose_modEq
#print axioms Erdos387.schinzel_witness_iff_residue
#print axioms Erdos387.not_dvd_choose_of_offset_pow_lt
#print axioms Erdos387.divisor_gap_of_congruent_witness
#print axioms Erdos387.growing_gaps_of_schinzel
#print axioms Erdos387.schinzel_progression_gap
#print axioms Erdos387.arbitrarily_wide_fixed_divisor_gap
