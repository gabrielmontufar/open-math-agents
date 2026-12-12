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
      · have h : ((-1 : ℤ) : ZMod 2) = 1 := by decide
        simpa [ε, hs] using h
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
    _ = _ := by rw [← Finset.sum_mul]; push_cast <;> rfl

theorem complete_forces_signs (r : ℕ) (k : Fin 0 → ℕ) : ForcesSigns r 0 k := by
  intro u v h
  cases r with
  | zero => exact ⟨1, unit_one, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r => exact ⟨u 0, (h.1 0).1, singleton_direction h 0, fun i => Fin.elim0 i⟩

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
  | n + 1, 0, i => Fin.cases (motive := fun _ => ℂ) (-1) (signVector n 0) i
  | n + 1, k + 1, i => Fin.cases (motive := fun _ => ℂ) 1 (signVector n k) i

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
      simp only [signVector, Fin.cases_zero, Fin.cases_succ, ih 0 (Nat.zero_le _), Nat.cast_zero,
        Nat.cast_succ]
      ring
    | succ k =>
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      simp only [signVector, Fin.cases_zero, Fin.cases_succ, ih k hk', Nat.cast_succ]
      ring

private def risingPhase (q : ℝ) : ℂ := ⟨q, Real.sqrt (1 - q ^ 2)⟩

private theorem rising_unit {q : ℝ} (h₁ : -1 ≤ q) (h₂ : q ≤ 1) : UnitPhase (risingPhase q) := by
  have hp : 0 ≤ (1 - q) * (1 + q) := mul_nonneg (by linarith) (by linarith)
  have h : 0 ≤ 1 - q ^ 2 := by nlinarith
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
    have hq₁ : -1 < q := h₁'
    have hq₂ : q < 1 := h₂'
    have hp : 0 < (1 - q) * (1 + q) := mul_pos (by linarith) (by linarith)
    nlinarith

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

private theorem sign_unit {z : ℂ} (h : SignOf z 1) : UnitPhase z := by
  rcases h with rfl | rfl
  · exact unit_one
  · exact unit_neg unit_one

private theorem real_sign_multiple {z : ℂ} (h : SignOf z 1) {a : ℝ} (ha : a ≠ 0) :
    RealMultiple (a : ℂ) z := by
  rcases h with h | h
  · exact ⟨a, ha, by simp [h]⟩
  · exact ⟨-a, neg_ne_zero.mpr ha, by simp [h]⟩

private theorem self_multiple (z : ℂ) : RealMultiple z z :=
  ⟨1, one_ne_zero, by simp⟩

private theorem real_iff_of_sign {z w : ℂ} (h : SignOf z w) : z.im = 0 ↔ w.im = 0 := by
  rcases h with h | h <;> simp [h]

private theorem not_antipodal_with_singleton {r b : ℕ} {k : Fin b → ℕ}
    (u : Fin r → ℂ) (v : Parts k) (s : Fin r) (i : Fin b) (j : Fin (k i + 2))
    (hu : SignOf (u s) 1) (hv : 0 < (v i j).im) : ¬ Antipodal u v := by
  rintro ⟨z, _, hs, ht⟩
  have hu₀ : (u s).im = 0 := (real_iff_of_sign hu).2 Complex.one_im
  have hz₀ : z.im = 0 := (real_iff_of_sign (hs s)).1 hu₀
  exact hv.ne' ((real_iff_of_sign (ht i j)).2 hz₀)

private theorem negative_sign_total (r e : ℕ) (her : e ≤ r) (hpar : (r - e) % 2 = 0) :
    (∑ j, signVector r ((r - e) / 2) j) = -(e : ℂ) := by
  have hn : 2 * ((r - e) / 2) + e = r := by omega
  have hc : (2 : ℂ) * (((r - e) / 2 : ℕ) : ℂ) + (e : ℂ) = (r : ℂ) := by exact_mod_cast hn
  rw [signVector_sum _ _ (by omega)]
  linear_combination hc

private theorem balanced_sign_total (r : ℕ) (hr : r % 2 = 0) :
    (∑ j, signVector r (r / 2) j) = 0 := by
  simpa using negative_sign_total r 0 (Nat.zero_le r) (by simpa using hr)

private theorem counter_equal_parts {r b : ℕ} (k : Fin b → ℕ) (hr : 0 < r)
    (c t : ℝ) (ht : 0 < t) (ht₂ : t ≤ 2) (hc : (b : ℝ) * t - t = c)
    (u : Fin r → ℂ) (hu : ∀ s, SignOf (u s) 1) (hs : (∑ s, u s) = -(c : ℂ))
    (hactive : ∃ i : Fin b, t < 2 ∨ 0 < k i) : ¬ ForcesSigns r b k := by
  classical
  choose v hv hsum him using (fun i : Fin b => exists_phase_block (k i) t ht.le ht₂)
  have hp (i : Fin b) : partSum v i = (t : ℂ) := hsum i
  have htotal : total u v = (t : ℂ) := by
    unfold total
    rw [hs]
    simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast (show -c + (b : ℝ) * t = t by linarith)
  have hvalid : Valid u v := by
    constructor
    · intro s
      refine ⟨sign_unit (hu s), ?_⟩
      rw [htotal]
      exact real_sign_multiple (hu s) ht.ne'
    · intro i j
      refine ⟨hv i j, ?_⟩
      rw [htotal, hp, sub_self, add_zero]
      exact self_multiple _
  obtain ⟨i, hi⟩ := hactive
  exact fun hF => not_antipodal_with_singleton u v ⟨0, hr⟩ i 0 (hu _) (him i hi) (hF u v hvalid)

/-- One part has nonreal phases of total one half. The rest of the
vertices use balanced signs, with a zero total in each other part. -/
theorem counter_one_active {r b : ℕ} (k : Fin b → ℕ) (hr : 0 < r) (hre : r % 2 = 0)
    (root : Fin b) (he : ∀ i, i ≠ root → (k i + 2) % 2 = 0) : ¬ ForcesSigns r b k := by
  classical
  let t : ℝ := 1 / 2
  choose spin hunit hspin him using (fun i : Fin b =>
    exists_phase_block (k i) t (by norm_num [t]) (by norm_num [t]))
  let u := signVector r (r / 2)
  let v : Parts k := fun i j =>
    if i = root then spin i j else signVector (k i + 2) ((k i + 2) / 2) j
  have hp (i : Fin b) : partSum v i = if i = root then (t : ℂ) else 0 := by
    by_cases hi : i = root
    · simpa [v, partSum, hi] using hspin i
    · simpa [v, partSum, hi] using balanced_sign_total (k i + 2) (he i hi)
  have htotal : total u v = (t : ℂ) := by
    unfold total
    rw [show (∑ s, u s) = 0 from balanced_sign_total r hre, zero_add]
    simp [hp]
  have hvalid : Valid u v := by
    constructor
    · intro s
      have hs := signVector_sign r (r / 2) s
      refine ⟨sign_unit hs, ?_⟩
      rw [htotal]
      exact real_sign_multiple hs (by norm_num [t])
    · intro i j
      by_cases hi : i = root
      · refine ⟨by simpa [v, hi] using hunit i j, ?_⟩
        rw [htotal, hp, if_pos hi, sub_self, add_zero]
        exact self_multiple _
      · have hs : SignOf (v i j) 1 := by
          simpa [v, hi] using signVector_sign (k i + 2) ((k i + 2) / 2) j
        refine ⟨sign_unit hs, ?_⟩
        rw [htotal, hp, if_neg hi, sub_zero]
        rcases hs with h | h
        · exact ⟨3 / 2, by norm_num, by norm_num [h, t]⟩
        · exact ⟨1 / 2, by norm_num, by norm_num [h, t]⟩
  have hnonreal : 0 < (v root 0).im := by
    simpa [v] using him root (Or.inl (show t < 2 by norm_num [t]))
  exact fun hF => not_antipodal_with_singleton u v ⟨0, hr⟩ root 0
    (signVector_sign r (r / 2) _) hnonreal (hF u v hvalid)

theorem two_large_parts_with_singletons {r b : ℕ} (k : Fin b → ℕ)
    (hr : 0 < r) (hb : 2 ≤ b) : ¬ ForcesSigns r b k := by
  let c : ℕ := if r % 2 = 1 then 1 else 2
  have hpos : 0 < c := by dsimp [c]; split <;> omega
  have hle : c ≤ 2 := by dsimp [c]; split <;> omega
  have hcr : c ≤ r := by dsimp [c]; split <;> omega
  have hpar : (r - c) % 2 = 0 := by dsimp [c]; split <;> omega
  let t : ℝ := (c : ℝ) / ((b : ℝ) - 1)
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hcR : (c : ℝ) ≤ 2 := by exact_mod_cast hle
  have hd : 0 < (b : ℝ) - 1 := by linarith
  have ht : 0 < t := div_pos (by exact_mod_cast hpos) hd
  have ht₂ : t ≤ 2 := (div_le_iff₀ hd).2 (by linarith)
  have hc : (b : ℝ) * t - t = c := by
    dsimp [t]
    field_simp [hd.ne'] <;> ring
  let root : Fin b := ⟨0, by omega⟩
  by_cases hactive : ∃ i : Fin b, t < 2 ∨ 0 < k i
  · let u := signVector r ((r - c) / 2)
    exact counter_equal_parts k hr c t ht ht₂ hc u (signVector_sign r ((r - c) / 2))
      (by exact_mod_cast negative_sign_total r c hcr hpar) hactive
  · have htop : t = 2 := le_antisymm ht₂ (le_of_not_gt (fun h => hactive ⟨root, Or.inl h⟩))
    have hc₂ : (c : ℝ) = 2 := by rw [htop] at hc; linarith
    have hcNat : c = 2 := by exact_mod_cast hc₂
    have hre : r % 2 = 0 := by dsimp [c] at hcNat; split at hcNat <;> omega
    refine counter_one_active k hr hre root ?_
    intro i _
    have hi : k i = 0 := by
      by_contra h
      exact hactive ⟨i, Or.inr (Nat.pos_of_ne_zero h)⟩
    simp [hi]

private theorem only_one_large_no_singleton (k : Fin 1 → ℕ) : ¬ ForcesSigns 0 1 k := by
  let u : Fin 0 → ℂ := Fin.elim0
  let v : Parts k := fun _ j => if j = 0 then 1 else Complex.I
  have hvalid : Valid u v := by
    refine ⟨fun s => Fin.elim0 s, ?_⟩
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    refine ⟨?_, ?_⟩
    · by_cases h : j = 0
      · simpa [v, h] using unit_one
      · simpa [v, h] using unit_I
    · have hout : total u v - partSum v 0 = 0 := by simp [total, Fin.sum_univ_one]
      rw [hout, add_zero]
      exact self_multiple _
  let j : Fin (k 0 + 2) := ⟨1, by omega⟩
  have hj : j ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [j] at hv
  intro hF
  obtain ⟨z, _, _, hpart⟩ := hF u v hvalid
  have hz : z.im = 0 := (real_iff_of_sign (hpart 0 0)).1 (by simp [v])
  have hbad : (v 0 j).im = 0 := (real_iff_of_sign (hpart 0 j)).2 hz
  norm_num [v, hj] at hbad

private theorem two_large_no_singletons {b : ℕ} (k : Fin b → ℕ)
    (hb : 2 ≤ b) : ¬ ForcesSigns 0 b k := by
  classical
  let i₀ : Fin b := ⟨0, by omega⟩
  let i₁ : Fin b := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  choose p hunit hp _ using fun i : Fin b => exists_phase_block (k i) 0 (by norm_num) (by norm_num)
  let a (i : Fin b) : ℂ := if i = i₁ then Complex.I else 1
  let v : Parts k := fun i j => a i * (conj (p i 0) * p i j)
  let u : Fin 0 → ℂ := Fin.elim0
  have ha (i) : UnitPhase (a i) := by
    by_cases h : i = i₁
    · simpa [a, h] using unit_I
    · simpa [a, h] using unit_one
  have hp' (i) : partSum v i = 0 := by
    simp only [partSum, v, ← Finset.mul_sum, hp, Complex.ofReal_zero, mul_zero]
  have hbase (i) : v i 0 = a i := by
    have hm : conj (p i 0) * p i 0 = (1 : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, show Complex.normSq (p i 0) = 1 from hunit i 0,
        Complex.ofReal_one]
    simp [v, hm]
  have hvalid : Valid u v := by
    refine ⟨fun s => Fin.elim0 s, fun i j => ⟨?_, ?_⟩⟩
    · exact unit_mul (ha i) (unit_mul
        ((Complex.normSq_conj _).trans (hunit i 0)) (hunit i j))
    · simp only [total, hp', Finset.sum_const_zero, add_zero, sub_zero, Fin.sum_univ_zero]
      exact self_multiple _
  intro hF
  obtain ⟨z, _, _, hpart⟩ := hF u v hvalid
  have hz : z.im = 0 := (real_iff_of_sign (hpart i₀ 0)).1 (by simp [hbase, a, hne])
  have hbad : (v i₁ 0).im = 0 := (real_iff_of_sign (hpart i₁ 0)).2 hz
  norm_num [hbase, a] at hbad

/-- The complete classification in terms of the numbers of singleton
parts and parts of size at least two. -/
theorem multipartite_classification (r b : ℕ) (k : Fin b → ℕ) :
    ForcesSigns r b k ↔ b = 0 ∨ (b = 1 ∧ r % 2 = 1) := by
  constructor
  · intro h
    by_cases hb₀ : b = 0
    · exact Or.inl hb₀
    · by_cases hb₁ : b = 1
      · subst b
        apply Or.inr
        refine ⟨rfl, ?_⟩
        by_contra hr
        by_cases hzero : r = 0
        · subst r
          exact only_one_large_no_singleton k h
        · refine counter_one_active k (Nat.pos_of_ne_zero hzero) (by omega) 0 ?_ h
          intro i hi
          exact (hi (Subsingleton.elim _ _)).elim
      · have hb : 2 ≤ b := by omega
        by_cases hzero : r = 0
        · subst r
          exact (two_large_no_singletons k hb h).elim
        · exact (two_large_parts_with_singletons k (Nat.pos_of_ne_zero hzero) hb h).elim
  · rintro (rfl | ⟨rfl, hr⟩)
    · exact complete_forces_signs r k
    · exact one_part_odd_forces_signs hr k

theorem unitPhase_iff_norm (z : ℂ) : UnitPhase z ↔ ‖z‖ = 1 := by
  unfold UnitPhase
  rw [Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    rcases mul_eq_zero.mp (show (‖z‖ - 1) * (‖z‖ + 1) = 0 by nlinarith) with h' | h'
    · linarith
    · linarith [norm_nonneg z]
  · intro h
    rw [h, one_pow]

abbrev Vertex (r : ℕ) {b : ℕ} (k : Fin b → ℕ) :=
  Fin r ⊕ (Σ i : Fin b, Fin (k i + 2))

def partLabel {r b : ℕ} {k : Fin b → ℕ} : Vertex r k → Fin r ⊕ Fin b
  | .inl s => .inl s
  | .inr x => .inr x.1

/-- The graph whose edges join vertices from distinct parts. -/
def multipartiteGraph (r : ℕ) {b : ℕ} (k : Fin b → ℕ) : SimpleGraph (Vertex r k) where
  Adj x y := partLabel x ≠ partLabel y
  symm := ⟨fun h => Ne.symm h⟩
  loopless := ⟨fun _ => ne_irrefl _⟩

def closedSum {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V → ℂ) (x : V) : ℂ := by
  classical
  exact z x + ∑ y, if G.Adj x y then z y else 0

def GraphForcesSigns {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ z : V → ℂ, (∀ v, UnitPhase (z v) ∧ RealMultiple (closedSum G z v) (z v)) →
    ∃ w : ℂ, UnitPhase w ∧ ∀ v, SignOf (z v) w

def phaseAt {r b : ℕ} {k : Fin b → ℕ} (u : Fin r → ℂ) (v : Parts k) : Vertex r k → ℂ
  | .inl s => u s
  | .inr x => v x.1 x.2

private theorem sum_phaseAt {r b : ℕ} {k : Fin b → ℕ} (u : Fin r → ℂ) (v : Parts k) :
    (∑ x : Vertex r k, phaseAt u v x) = total u v := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] <;> rfl

private theorem closedSum_eq_total_sub_part {r b : ℕ} {k : Fin b → ℕ}
    (u : Fin r → ℂ) (v : Parts k) (x : Vertex r k) :
    closedSum (multipartiteGraph r k) (phaseAt u v) x =
      phaseAt u v x + (total u v -
        ∑ y : Vertex r k, if partLabel y = partLabel x then phaseAt u v y else 0) := by
  classical
  rw [closedSum, ← sum_phaseAt u v, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : partLabel y = partLabel x
  · have hn : ¬ (multipartiteGraph r k).Adj x y := fun hne => hne h.symm
    rw [if_neg hn, if_pos h, sub_self]
  · have ha : (multipartiteGraph r k).Adj x y := Ne.symm h
    rw [if_pos ha, if_neg h, sub_zero]

theorem closedSum_singleton {r b : ℕ} {k : Fin b → ℕ}
    (u : Fin r → ℂ) (v : Parts k) (s : Fin r) :
    closedSum (multipartiteGraph r k) (phaseAt u v) (.inl s) = total u v := by
  classical
  rw [closedSum_eq_total_sub_part]
  have hs : (∑ y : Vertex r k, if partLabel y = partLabel (Sum.inl s : Vertex r k)
      then phaseAt u v y else 0) = u s := by
    rw [Fintype.sum_sum_type]
    simp [partLabel, phaseAt]
  rw [hs]
  change u s + (total u v - u s) = total u v
  ring

theorem closedSum_large {r b : ℕ} {k : Fin b → ℕ}
    (u : Fin r → ℂ) (v : Parts k) (i : Fin b) (j : Fin (k i + 2)) :
    closedSum (multipartiteGraph r k) (phaseAt u v) (.inr ⟨i, j⟩) =
      v i j + (total u v - partSum v i) := by
  classical
  rw [closedSum_eq_total_sub_part]
  have hs : (∑ y : Vertex r k, if partLabel y = partLabel (Sum.inr ⟨i, j⟩ : Vertex r k)
      then phaseAt u v y else 0) = partSum v i := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [partLabel, phaseAt, reduceCtorEq, if_false, Finset.sum_const_zero,
      zero_add, Sum.inr.injEq]
    have hh (l : Fin b) :
        (∑ x : Fin (k l + 2), if l = i then v l x else 0) =
          if l = i then partSum v l else 0 := by
      by_cases h : l = i <;> simp [h, partSum]
    simp_rw [hh]
    simp
  rw [hs] <;> rfl

private theorem valid_iff_graph {r b : ℕ} {k : Fin b → ℕ}
    (u : Fin r → ℂ) (v : Parts k) :
    Valid u v ↔ ∀ x, UnitPhase (phaseAt u v x) ∧
      RealMultiple (closedSum (multipartiteGraph r k) (phaseAt u v) x) (phaseAt u v x) := by
  constructor
  · intro h x
    cases x with
    | inl s => simpa only [phaseAt, closedSum_singleton] using h.1 s
    | inr w => obtain ⟨i, j⟩ := w; simpa only [phaseAt, closedSum_large] using h.2 i j
  · intro h
    constructor
    · intro s
      simpa only [phaseAt, closedSum_singleton] using h (.inl s)
    · intro i j
      simpa only [phaseAt, closedSum_large] using h (.inr ⟨i, j⟩)

private theorem antipodal_iff_graph {r b : ℕ} {k : Fin b → ℕ}
    (u : Fin r → ℂ) (v : Parts k) :
    Antipodal u v ↔ ∃ w : ℂ, UnitPhase w ∧ ∀ x, SignOf (phaseAt u v x) w := by
  constructor
  · rintro ⟨w, hw, hs, hp⟩
    refine ⟨w, hw, ?_⟩
    intro x
    cases x with
    | inl s => exact hs s
    | inr t => exact hp t.1 t.2
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, fun s => h (.inl s), fun i j => h (.inr ⟨i, j⟩)⟩

theorem multipartite_graph_classification (r b : ℕ) (k : Fin b → ℕ) :
    GraphForcesSigns (multipartiteGraph r k) ↔ b = 0 ∨ (b = 1 ∧ r % 2 = 1) := by
  rw [← multipartite_classification r b k]
  constructor
  · intro h u v huv
    exact (antipodal_iff_graph u v).2 (h _ ((valid_iff_graph u v).1 huv))
  · intro h z hz
    let u (s : Fin r) := z (.inl s)
    let v : Parts k := fun i j => z (.inr ⟨i, j⟩)
    have hphase : phaseAt u v = z := by
      funext x
      cases x <;> rfl
    rw [← hphase] at hz ⊢
    exact (antipodal_iff_graph u v).1 (h u v ((valid_iff_graph u v).2 hz))

/-- Deleting a matching of b edges from the complete graph leaves b
parts of size two. The remaining r vertices are singleton parts. -/
theorem deleted_matching_classification (r b : ℕ) :
    GraphForcesSigns (multipartiteGraph r (fun _ : Fin b => 0)) ↔
      b = 0 ∨ (b = 1 ∧ r % 2 = 1) :=
  multipartite_graph_classification r b _

private theorem graphForcesSigns_map {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (e : A ≃ B)
    (he : ∀ x y, H.Adj (e x) (e y) ↔ G.Adj x y)
    (h : GraphForcesSigns G) : GraphForcesSigns H := by
  classical
  intro z hz
  have hclosed (x : A) : closedSum G (z ∘ e) x = closedSum H z (e x) := by
    unfold closedSum
    simp only [Function.comp_apply]
    congr 1
    calc
      (∑ y : A, if G.Adj x y then z (e y) else 0) =
          ∑ y : A, if H.Adj (e x) (e y) then z (e y) else 0 := by simp only [he]
      _ = ∑ y : B, if H.Adj (e x) y then z y else 0 := by
        simpa only [Function.comp_apply] using
          e.sum_comp (fun y => if H.Adj (e x) y then z y else 0)
  have hp (x : A) : UnitPhase ((z ∘ e) x) ∧ RealMultiple (closedSum G (z ∘ e) x) ((z ∘ e) x) := by
    rw [hclosed]
    exact hz (e x)
  obtain ⟨w, hw, hsign⟩ := h _ hp
  exact ⟨w, hw, fun y => by simpa only [Function.comp_apply, e.apply_symm_apply] using hsign (e.symm y)⟩

theorem graphForcesSigns_relabel {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (e : A ≃ B)
    (he : ∀ x y, H.Adj (e x) (e y) ↔ G.Adj x y) :
    GraphForcesSigns G ↔ GraphForcesSigns H := by
  refine ⟨graphForcesSigns_map G H e he, graphForcesSigns_map H G e.symm ?_⟩
  intro x y
  simpa only [e.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm

#print axioms common_real_direction
#print axioms complete_forces_signs
#print axioms one_part_odd_forces_signs
#print axioms signVector_sum
#print axioms exists_phase_block
#print axioms counter_one_active
#print axioms two_large_parts_with_singletons
#print axioms multipartite_classification
#print axioms closedSum_singleton
#print axioms closedSum_large
#print axioms multipartite_graph_classification
#print axioms deleted_matching_classification
#print axioms unitPhase_iff_norm
#print axioms graphForcesSigns_relabel

end MO139906
