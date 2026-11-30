import OMAReductions.R_oeis_a096021_R1

/-! All tabulated values are 3 modulo 8, so each square has an odd base.
The two smaller bases determine the third. Their bounds follow from
`3a² ≤ m` and `2b² ≤ m - a²`, respectively. -/

open Finset OMA.S_oeis_a096021

private def oddBase (i : ℕ) : ℕ := 2 * i + 1

private def thirdBase (m i j : ℕ) : ℕ :=
  (m - oddBase i ^ 2 - oddBase j ^ 2).sqrt

private def pairs (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (((m / 3).sqrt + 1) / 2)).sigma fun i =>
    (Ico (i + 1) ((((m - oddBase i ^ 2) / 2).sqrt + 1) / 2)).filter fun j =>
      oddBase j < thirdBase m i j ∧
      oddBase i ^ 2 + oddBase j ^ 2 + thirdBase m i j ^ 2 = m

private theorem odd_index_bound {i b : ℕ} :
    i < (b + 1) / 2 ↔ oddBase i ≤ b := by
  unfold oddBase
  omega

private theorem smallest_two_odd {m a b c : ℕ} (hm : m % 8 = 3)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = m) : a % 2 = 1 ∧ b % 2 = 1 := by
  have classify : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 + z ^ 2 = 3 →
      x.val % 2 = 1 ∧ y.val % 2 = 1 := by decide +kernel
  have hcast : (m : ZMod 8) = 3 := by
    apply ZMod.val_injective 8
    rw [ZMod.val_natCast]
    exact hm
  have he := congrArg (fun n : ℕ => (n : ZMod 8)) h
  push_cast at he
  rw [hcast] at he
  simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using
    classify (a : ZMod 8) (b : ZMod 8) (c : ZMod 8) he

private theorem count_pairs {m : ℕ} (hm : m % 8 = 3) : r m = (pairs m).card := by
  symm
  unfold r
  refine card_bij (fun p _ => (oddBase p.1, oddBase p.2, thirdBase m p.1 p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [pairs, mem_sigma, mem_range, mem_filter, mem_Ico] at hp
    obtain ⟨_, ⟨hij, _⟩, hbc, heq⟩ := hp
    have hab : oddBase i < oddBase j := by unfold oddBase; omega
    have ha : 1 ≤ oddBase i := by unfold oddBase; omega
    have hcm : thirdBase m i j ≤ m := by
      have hs := Nat.le_mul_self (thirdBase m i j)
      rw [← pow_two] at hs
      omega
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨ha, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, hcm⟩⟩,
      hab, hbc, heq⟩
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ he
    have hi : oddBase i = oddBase i' := congrArg Prod.fst he
    have hj : oddBase j = oddBase j' := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) he
    unfold oddBase at hi hj
    have h₁ : i = i' := by omega
    have h₂ : j = j' := by omega
    subst i'
    subst j'
    rfl
  · rintro ⟨a, b, c⟩ hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨_, hab, hbc, heq⟩ := hz
    obtain ⟨haOdd, hbOdd⟩ := smallest_two_odd hm heq
    have ha : oddBase (a / 2) = a := by unfold oddBase; omega
    have hb : oddBase (b / 2) = b := by unfold oddBase; omega
    have hc : thirdBase m (a / 2) (b / 2) = c := by
      unfold thirdBase
      rw [ha, hb, show m - a ^ 2 - b ^ 2 = c ^ 2 by omega, Nat.sqrt_eq']
    have hsab : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab.le _
    have hsbc : b ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hbc.le _
    refine ⟨⟨a / 2, b / 2⟩, ?_, ?_⟩
    · simp only [pairs, mem_sigma, mem_range, mem_filter, mem_Ico]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · apply odd_index_bound.mpr
        rw [ha]
        exact Nat.le_sqrt'.mpr (by omega)
      · omega
      · apply odd_index_bound.mpr
        rw [ha, hb]
        exact Nat.le_sqrt'.mpr (by omega)
      · rwa [hb, hc]
      · rwa [ha, hb, hc]
    · change (oddBase (a / 2), oddBase (b / 2), thirdBase m (a / 2) (b / 2)) = (a, b, c)
      rw [ha, hb, hc]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 14000000 in
private theorem table_counts (n : ℕ) (hn₁ : 1 ≤ n) (hn₂ : n ≤ 30) :
    (pairs (vals.getD (n - 1) 0)).card = n := by
  interval_cases n <;> rw [pairs, card_sigma] <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a096021_R1.H1 := by
  intro n hn₁ hn₂
  let m := vals.getD (n - 1) 0
  change ¬ 4 ∣ m ∧ r m = n
  have hm : m % 8 = 3 := by
    dsimp [m]
    interval_cases n <;> decide +kernel
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero]
    omega
  · exact (count_pairs hm).trans (table_counts n hn₁ hn₂)
