import Mathlib

/-!
# Antipodal phases on complete multipartite graphs

A singleton is adjacent to every other vertex. The closed sum at a vertex
of a larger part is its own phase plus the total outside that part.
-/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace MO139906

def UnitPhase (z : ℂ) : Prop := Complex.normSq z = 1

def SignOf (z w : ℂ) : Prop := z = w ∨ z = -w

def RealMultiple (z w : ℂ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ z = (c : ℂ) * w

abbrev Parts {b : ℕ} (k : Fin b → ℕ) := ∀ i : Fin b, Fin (k i + 2) → ℂ

def partSum {b : ℕ} {k : Fin b → ℕ} (v : Parts k) (i : Fin b) : ℂ :=
  ∑ j, v i j

def total {r b : ℕ} {k : Fin b → ℕ} (u : Fin r → ℂ) (v : Parts k) : ℂ :=
  (∑ s, u s) + ∑ i, partSum v i

def Valid {r b : ℕ} {k : Fin b → ℕ} (u : Fin r → ℂ) (v : Parts k) : Prop :=
  (∀ s, UnitPhase (u s) ∧ RealMultiple (total u v) (u s)) ∧
    ∀ i j, UnitPhase (v i j) ∧ RealMultiple (v i j + (total u v - partSum v i)) (v i j)

def Antipodal {r b : ℕ} {k : Fin b → ℕ} (u : Fin r → ℂ) (v : Parts k) : Prop :=
  ∃ z : ℂ, UnitPhase z ∧ (∀ s, SignOf (u s) z) ∧ ∀ i j, SignOf (v i j) z

def ForcesSigns (r b : ℕ) (k : Fin b → ℕ) : Prop :=
  ∀ (u : Fin r → ℂ) (v : Parts k), Valid u v → Antipodal u v

private theorem unit_one : UnitPhase (1 : ℂ) := Complex.normSq_one

private theorem unit_I : UnitPhase Complex.I := Complex.normSq_I

private theorem unit_neg {z : ℂ} (h : UnitPhase z) : UnitPhase (-z) :=
  (Complex.normSq_neg z).trans h

private theorem unit_mul {z w : ℂ} (hz : UnitPhase z) (hw : UnitPhase w) : UnitPhase (z * w) := by
  unfold UnitPhase at *
  rw [Complex.normSq_mul, hz, hw, mul_one]

private theorem unit_ne_zero {z : ℂ} (h : UnitPhase z) : z ≠ 0 := by
  intro hz
  simpa [UnitPhase, hz] using h

theorem common_real_direction {z w : ℂ} (hz : UnitPhase z) (hw : UnitPhase w)
    {c d : ℝ} (hc : c ≠ 0) (h : (c : ℂ) * z = (d : ℂ) * w) : SignOf w z := by
  have hcd := congrArg Complex.normSq h
  change Complex.normSq z = 1 at hz
  change Complex.normSq w = 1 at hw
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    hz, hw, mul_one, mul_one] at hcd
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rcases mul_eq_zero.mp (show (c - d) * (c + d) = 0 by nlinarith) with hd | hd
  · have hcd' : c = d := sub_eq_zero.mp hd
    rw [← hcd'] at h
    exact Or.inl (mul_left_cancel₀ hc' h).symm
  · have hcd' : d = -c := by linarith
    rw [hcd', Complex.ofReal_neg, neg_mul, ← mul_neg] at h
    have hn : z = -w := mul_left_cancel₀ hc' h
    exact Or.inr (by simpa using (congrArg Neg.neg hn).symm)

private theorem singleton_direction {r b : ℕ} {k : Fin b → ℕ} {u : Fin r → ℂ} {v : Parts k}
    (h : Valid u v) (s : Fin r) : ∀ t, SignOf (u t) (u s) := by
  intro t
  obtain ⟨c, hc, hs⟩ := (h.1 s).2
  obtain ⟨d, _, ht⟩ := (h.1 t).2
  exact common_real_direction (h.1 s).1 (h.1 t).1 hc (hs.symm.trans ht)

private theorem odd_sign_sum {r : ℕ} (hr : r % 2 = 1) (u : Fin r → ℂ) (z : ℂ)
    (hu : ∀ s, SignOf (u s) z) : ∃ c : ℝ, c ≠ 0 ∧ (∑ s, u s) = (c : ℂ) * z := by
  let ε (s : Fin r) : ℤ := if u s = z then 1 else -1
  have hε (s : Fin r) : u s = (ε s : ℂ) * z := by
    rcases eq_or_ne (u s) z with hs | hs
    · simp [ε, hs]
    · simp [ε, hs, (hu s).resolve_left hs]
  have hord : (∑ s, ε s) ≠ 0 := by
    have hx (s : Fin r) : (ε s : ZMod 2) = 1 := by
      by_cases hs : u s = z
      · simp [ε, hs]
      · rw [ε, if_neg hs]
        decide
    have hh : (↑(∑ s, ε s) : ZMod 2) = 1 := by
      push_cast
      simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
      have hr' : r = 2 * (r / 2) + 1 := by omega
      have hcast := congrArg (fun n : ℕ => (n : ZMod 2)) hr'
      have htwo : (2 : ZMod 2) = 0 := by decide
      exact hcast.trans (by simp [Nat.cast_add, Nat.cast_mul, htwo])
    exact fun h0 => by simp [h0] at hh
  refine ⟨((∑ s, ε s : ℤ) : ℝ), by exact_mod_cast hord, ?_⟩
  calc
    (∑ s, u s) = ∑ s, (ε s : ℂ) * z := Finset.sum_congr rfl (fun s _ => hε s)
    _ = _ := by rw [← Finset.sum_mul]; push_cast

theorem complete_forces_signs (r : ℕ) (k : Fin 0 → ℕ) : ForcesSigns r 0 k := by
  intro u v h
  cases r with
  | zero => exact ⟨1, unit_one, Fin.elim0, Fin.elim0⟩
  | succ r => exact ⟨u 0, (h.1 0).1, singleton_direction h 0, Fin.elim0⟩

theorem one_part_odd_forces_signs {r : ℕ} (hr : r % 2 = 1) (k : Fin 1 → ℕ) :
    ForcesSigns r 1 k := by
  intro u v h
  have rpos : 0 < r := by omega
  let s : Fin r := ⟨0, rpos⟩
  have hs := singleton_direction h s
  obtain ⟨c, hc, hsum⟩ := odd_sign_sum hr u (u s) hs
  refine ⟨u s, (h.1 s).1, hs, ?_⟩
  intro i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have cout : total u v - partSum v 0 = (c : ℂ) * u s := by
    simp [total, Fin.sum_univ_one, hsum]
  obtain ⟨a, _, ha⟩ := (h.2 (0 : Fin 1) j).2
  apply common_real_direction (h.1 s).1 (h.2 0 j).1 hc (d := a - 1)
  rw [← cout, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, ← ha]
  ring

/-- The first k entries are +1 and the remaining entries are -1. -/
def signVector : (n : ℕ) → ℕ → Fin n → ℂ
  | 0, _, i => Fin.elim0 i
  | n + 1, 0, i => Fin.cons (-1) (signVector n 0) i
  | n + 1, k + 1, i => Fin.cons 1 (signVector n k) i

theorem signVector_sign (n k : ℕ) (i : Fin n) : SignOf (signVector n k i) 1 := by
  induction n generalizing k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases k with
    | zero =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inr rfl
      · simpa [signVector] using ih 0 j
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inl rfl
      · simpa [signVector] using ih k j

theorem signVector_sum (n k : ℕ) (hk : k ≤ n) :
    (∑ i, signVector n k i) = 2 * (k : ℂ) - (n : ℂ) := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by omega
    simp [h]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases k with
    | zero =>
      simp only [signVector, Fin.cons_zero, Fin.cons_succ, ih 0 (Nat.zero_le _), Nat.cast_zero,
        Nat.cast_succ]
      ring
    | succ k =>
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      simp only [signVector, Fin.cons_zero, Fin.cons_succ, ih k hk', Nat.cast_succ]
      ring

private def risingPhase (q : ℝ) : ℂ := ⟨q, Real.sqrt (1 - q ^ 2)⟩

private theorem rising_unit {q : ℝ} (h₁ : -1 ≤ q) (h₂ : q ≤ 1) : UnitPhase (risingPhase q) := by
  have h : 0 ≤ 1 - q ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith)
    (show 0 ≤ 1 + q by linarith)]
  change q * q + Real.sqrt (1 - q ^ 2) * Real.sqrt (1 - q ^ 2) = 1
  nlinarith [Real.sq_sqrt h]

private theorem rising_add_conj (q : ℝ) : risingPhase q + conj (risingPhase q) = ((2 * q : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [risingPhase]; ring
  · simp [risingPhase]

private theorem phase_pair_fill (n p : ℕ) (hp : p ≤ n) {c t : ℝ}
    (hc : 2 * (p : ℝ) - (n : ℝ) = c) (h₁ : -1 ≤ (t - c) / 2) (h₂ : (t - c) / 2 ≤ 1) :
    ∃ v : Fin (n + 2) → ℂ, (∀ j, UnitPhase (v j)) ∧ (∑ j, v j) = (t : ℂ) ∧
      (-1 < (t - c) / 2 → (t - c) / 2 < 1 → 0 < (v 0).im) := by
  let q := (t - c) / 2
  let f := risingPhase q
  let v : Fin (n + 2) → ℂ := Fin.cons f (Fin.cons (conj f) (signVector n p))
  refine ⟨v, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i)
    · exact rising_unit h₁ h₂
    · change UnitPhase (conj f)
      exact (Complex.normSq_conj f).trans (rising_unit h₁ h₂)
    · rcases signVector_sign n p j with h | h
      · change UnitPhase (signVector n p j)
        rw [h]
        exact unit_one
      · change UnitPhase (signVector n p j)
        rw [h]
        exact unit_neg unit_one
  · have hc' : (2 : ℂ) * (p : ℂ) - (n : ℂ) = (c : ℂ) := by exact_mod_cast hc
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, signVector_sum n p hp, hc', ← add_assoc, f,
      rising_add_conj, ← Complex.ofReal_add]
    congr 1
    dsimp [q]
    ring
  · intro h₁' h₂'
    change 0 < Real.sqrt (1 - q ^ 2)
    apply Real.sqrt_pos.2
    nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < 1 + q by linarith)]

/-- A large part realizes any total in [0,2]. The first phase can be
nonreal except at the endpoint two for a part of size two. -/
theorem exists_phase_block (n : ℕ) (t : ℝ) (ht₀ : 0 ≤ t) (ht₂ : t ≤ 2) :
    ∃ v : Fin (n + 2) → ℂ, (∀ j, UnitPhase (v j)) ∧ (∑ j, v j) = (t : ℂ) ∧
      (t < 2 ∨ 0 < n → 0 < (v 0).im) := by
  by_cases he : n % 2 = 0
  · by_cases htop : t = 2 ∧ 0 < n
    · have hN : 2 * (n / 2 + 1) = n + 2 := by omega
      have hR : (2 : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by exact_mod_cast hN
      obtain ⟨v, hv, hsum, hi⟩ := phase_pair_fill n (n / 2 + 1) (by omega)
        (c := 2) (t := t) (by linarith) (by linarith [htop.1]) (by linarith [htop.1])
      exact ⟨v, hv, hsum, fun _ => hi (by linarith [htop.1]) (by linarith [htop.1])⟩
    · have hN : 2 * (n / 2) = n := by omega
      have hR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hN
      obtain ⟨v, hv, hsum, hi⟩ := phase_pair_fill n (n / 2) (by omega)
        (c := 0) (t := t) (by linarith) (by linarith) (by linarith)
      refine ⟨v, hv, hsum, fun h => hi (by linarith) ?_⟩
      have hlt : t < 2 := by
        rcases h with h | hp
        · exact h
        · exact lt_of_le_of_ne ht₂ (fun ht => htop ⟨ht, hp⟩)
      linarith
  · have hN : 2 * ((n + 1) / 2) = n + 1 := by omega
    have hR : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hN
    obtain ⟨v, hv, hsum, hi⟩ := phase_pair_fill n ((n + 1) / 2) (by omega)
      (c := 1) (t := t) (by linarith) (by linarith) (by linarith)
    exact ⟨v, hv, hsum, fun _ => hi (by linarith) (by linarith)⟩

#print axioms common_real_direction
#print axioms complete_forces_signs
#print axioms one_part_odd_forces_signs
#print axioms signVector_sum
#print axioms exists_phase_block

end MO139906
