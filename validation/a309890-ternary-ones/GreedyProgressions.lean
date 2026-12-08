import Mathlib

namespace OMA.S_mo_338415

/-- This is the original A229037 recurrence from the pinned statement. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ k : Fin (n / 2), (m : ℤ) - a (n - (k + 1)) ≠ (a (n - (k + 1)) : ℤ) - a (n - 2 * (k + 1))}
decreasing_by all_goals omega

/-- A309890 uses the same indexing and forbids only weakly increasing progressions. -/
noncomputable def weak (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ k : Fin (n / 2),
    ¬ (weak (n - 2 * (k + 1)) ≤ weak (n - (k + 1)) ∧
      (m : ℤ) - weak (n - (k + 1)) =
        (weak (n - (k + 1)) : ℤ) - weak (n - 2 * (k + 1)))}
decreasing_by all_goals omega

private theorem exists_large_candidate (b : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : Fin (n / 2), 2 * b (n - (k + 1)) < m := by
  classical
  let f : Fin (n / 2) → ℕ := fun k => 2 * b (n - (k + 1))
  let t := (Finset.univ : Finset (Fin (n / 2))).sup f
  refine ⟨t + 1, by omega, ?_⟩
  intro k
  have hk : f k ≤ t := Finset.le_sup (Finset.mem_univ k)
  change f k < t + 1
  omega

private def weakCandidates (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ k : Fin (n / 2),
    ¬ (weak (n - 2 * (k + 1)) ≤ weak (n - (k + 1)) ∧
      (m : ℤ) - weak (n - (k + 1)) =
        (weak (n - (k + 1)) : ℤ) - weak (n - 2 * (k + 1)))}

private theorem weak_eq_sInf (n : ℕ) : weak n = sInf (weakCandidates n) := by
  rw [weak]
  rfl

private theorem weakCandidates_nonempty (n : ℕ) : (weakCandidates n).Nonempty := by
  obtain ⟨m, hm, hbig⟩ := exists_large_candidate weak n
  refine ⟨m, hm, ?_⟩
  intro k hk
  have h := hbig k
  omega

theorem weak_pos (n : ℕ) : 0 < weak n := by
  rw [weak_eq_sInf]
  exact (Nat.sInf_mem (weakCandidates_nonempty n)).1

/-- A candidate value of 1 is forbidden in the weak variant only by two earlier 1s. -/
theorem weak_one_iff (n : ℕ) : weak n = 1 ↔
    ∀ k : Fin (n / 2), ¬ (weak (n - 2 * (k + 1)) = 1 ∧ weak (n - (k + 1)) = 1) := by
  constructor
  · intro hn k h
    have hmin : weak n ∈ weakCandidates n := by
      rw [weak_eq_sInf]
      exact Nat.sInf_mem (weakCandidates_nonempty n)
    apply hmin.2 k
    obtain ⟨hleft, hmid⟩ := h
    simp [hleft, hmid, hn]
  · intro h
    have hmem : 1 ∈ weakCandidates n := by
      refine ⟨by decide, ?_⟩
      intro k hb
      apply h k
      have hleft := weak_pos (n - 2 * (k + 1))
      have hmid := weak_pos (n - (k + 1))
      have hle := hb.1
      have heq := hb.2
      constructor <;> omega
    have hle : weak n ≤ 1 := by
      rw [weak_eq_sInf]
      exact Nat.sInf_le hmem
    exact Nat.le_antisymm hle (weak_pos n)

/-- A number all of whose ternary digits are 0 or 1. -/
def ternary01 (n : ℕ) : Prop :=
  if h : n = 0 then True else n % 3 ≤ 1 ∧ ternary01 (n / 3)
termination_by n
decreasing_by omega

private theorem ternary01_step (n : ℕ) :
    ternary01 n ↔ n % 3 ≤ 1 ∧ ternary01 (n / 3) := by
  by_cases h : n = 0
  · subst n
    simp [ternary01]
  · conv_lhs => rw [ternary01]
    simp [h]

private theorem ternary01_append {n d : ℕ} (hn : ternary01 n) (hd : d ≤ 1) :
    ternary01 (3 * n + d) := by
  have hdiv : (3 * n + d) / 3 = n := by omega
  exact (ternary01_step _).2 ⟨by omega, by simpa [hdiv] using hn⟩

private theorem ternary01_no_nonconstant_ap (n : ℕ) :
    ∀ i j : ℕ, i ≤ j → j ≤ n → i + n = 2 * j →
      ternary01 i → ternary01 j → ternary01 n → i = j ∧ j = n := by
  refine Nat.strong_induction_on n ?_
  intro n ih i j hij hjn hap hi hj hn
  by_cases hnz : n = 0
  · omega
  have hi' := (ternary01_step i).mp hi
  have hj' := (ternary01_step j).mp hj
  have hn' := (ternary01_step n).mp hn
  have hrems : i % 3 = j % 3 ∧ j % 3 = n % 3 := by
    have him := hi'.1
    have hjm := hj'.1
    have hnm := hn'.1
    have hmod : (i % 3 + n % 3) % 3 = (2 * (j % 3)) % 3 := calc
      _ = (i + n) % 3 := (Nat.add_mod i n 3).symm
      _ = (2 * j) % 3 := congrArg (fun t : ℕ => t % 3) hap
      _ = _ := by simpa only [show 2 % 3 = 2 by decide] using Nat.mul_mod 2 j 3
    have hsum : i % 3 + n % 3 = 2 * (j % 3) := by
      simpa only [Nat.mod_eq_of_lt (by omega : i % 3 + n % 3 < 3),
        Nat.mod_eq_of_lt (by omega : 2 * (j % 3) < 3)] using hmod
    constructor <;> omega
  obtain ⟨hijq, hjnq⟩ := ih (n / 3) (by omega) (i / 3) (j / 3)
    (by omega) (by omega) (by omega) hi'.2 hj'.2 hn'.2
  constructor <;> omega

private theorem ternary01_has_blocker (n : ℕ) :
    ¬ ternary01 n →
      ∃ i j : ℕ, i < j ∧ j < n ∧ i + n = 2 * j ∧ ternary01 i ∧ ternary01 j := by
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  have hnz : n ≠ 0 := by
    intro h
    subst n
    exact hn (by simp [ternary01])
  by_cases hq : ternary01 (n / 3)
  · have hd : n % 3 = 2 := by
      by_contra h
      exact hn ((ternary01_step n).2 ⟨by omega, hq⟩)
    exact ⟨3 * (n / 3), 3 * (n / 3) + 1, by omega, by omega, by omega,
      by simpa using ternary01_append hq (show 0 ≤ 1 by decide),
      ternary01_append hq (show 1 ≤ 1 by decide)⟩
  · obtain ⟨i, j, hij, hjq, hap, hi, hj⟩ := ih (n / 3) (by omega) hq
    let d := n % 3
    let r := d % 2
    let s := (d + 1) / 2
    have hd : d ≤ 2 := by dsimp [d]; omega
    have hr : r ≤ 1 := by dsimp [r]; omega
    have hs : s ≤ 1 := by dsimp [s]; omega
    have hds : r + d = 2 * s := by dsimp [r, s]; omega
    refine ⟨3 * i + r, 3 * j + s, by omega, ?_, ?_,
      ternary01_append hi hr, ternary01_append hj hs⟩
    · dsimp [d] at hd hds
      omega
    · change r + n % 3 = 2 * s at hds
      omega

/-- Exactly the terms whose zero-based index has no ternary 2 are 1 in A309890. -/
theorem weak_one_iff_ternary01 (n : ℕ) : weak n = 1 ↔ ternary01 n := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  constructor
  · intro hw
    by_contra hn
    obtain ⟨i, j, hij, hjn, hap, hi, hj⟩ := ternary01_has_blocker n hn
    let k : Fin (n / 2) := ⟨n - j - 1, by omega⟩
    have hki : n - 2 * (k.val + 1) = i := by dsimp [k]; omega
    have hkj : n - (k.val + 1) = j := by dsimp [k]; omega
    apply (weak_one_iff n).mp hw k
    rw [hki, hkj]
    exact ⟨(ih i (by omega)).mpr hi, (ih j hjn).mpr hj⟩
  · intro hn
    apply (weak_one_iff n).mpr
    intro k hk
    let i := n - 2 * (k.val + 1)
    let j := n - (k.val + 1)
    have hkl := k.isLt
    have hij : i < j := by dsimp [i, j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hap : i + n = 2 * j := by dsimp [i, j]; omega
    have hi := (ih i (by omega)).mp hk.1
    have hj := (ih j hjn).mp hk.2
    have heq := ternary01_no_nonconstant_ap n i j hij.le hjn.le hap hi hj hn
    omega

theorem weak_one_at_power_of_three (k : ℕ) : weak (3 ^ k) = 1 := by
  apply (weak_one_iff_ternary01 _).mpr
  induction k with
  | zero =>
    have h := ternary01_append (n := 0) (d := 1) (by simp [ternary01]) (by decide)
    simpa using h
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm]
    simpa using ternary01_append (d := 0) ih (by decide)

theorem infinite_weak_ones : {n : ℕ | weak n = 1}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨3 ^ (N + 1), weak_one_at_power_of_three (N + 1), ?_⟩
  have h : N + 1 ≤ (3 : ℕ) ^ N := by
    induction N with
    | zero => decide
    | succ N ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul_right 3 ih
      omega
  rw [pow_succ]
  omega

private def originalCandidates (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ k : Fin (n / 2), (m : ℤ) - a (n - (k + 1)) ≠
      (a (n - (k + 1)) : ℤ) - a (n - 2 * (k + 1))}

private theorem a_eq_sInf (n : ℕ) : a n = sInf (originalCandidates n) := by
  rw [a]
  rfl

private theorem originalCandidates_nonempty (n : ℕ) : (originalCandidates n).Nonempty := by
  obtain ⟨m, hm, hbig⟩ := exists_large_candidate a n
  refine ⟨m, hm, ?_⟩
  intro k hk
  have h := hbig k
  omega

private theorem a_mem (n : ℕ) : a n ∈ originalCandidates n := by
  rw [a_eq_sInf]
  exact Nat.sInf_mem (originalCandidates_nonempty n)

private theorem a_pos (n : ℕ) : 0 < a n := (a_mem n).1

/-- Two previous values in a nonconstant decreasing progression that would end at 1. -/
def DecreasingBlocker (n : ℕ) : Prop :=
  ∃ k : Fin (n / 2), 1 < a (n - (k + 1)) ∧
    a (n - 2 * (k + 1)) + 1 = 2 * a (n - (k + 1))

theorem a_one_iff (n : ℕ) : a n = 1 ↔
    (∀ k : Fin (n / 2), ¬ (a (n - 2 * (k + 1)) = 1 ∧ a (n - (k + 1)) = 1)) ∧
    ¬ DecreasingBlocker n := by
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · intro k hk
      apply (a_mem n).2 k
      simp [hn, hk.1, hk.2]
    · rintro ⟨k, _, hk⟩
      apply (a_mem n).2 k
      rw [hn]
      omega
  · rintro ⟨hconstant, hdecreasing⟩
    have hmem : 1 ∈ originalCandidates n := by
      refine ⟨by decide, ?_⟩
      intro k hk
      have hpos := a_pos (n - (k + 1))
      by_cases hone : a (n - (k + 1)) = 1
      · exact hconstant k ⟨by omega, hone⟩
      · exact hdecreasing ⟨k, by omega, by omega⟩
    have hle : a n ≤ 1 := by
      rw [a_eq_sInf]
      exact Nat.sInf_le hmem
    exact Nat.le_antisymm hle (a_pos n)

private theorem eventually_decreasing_blocker_of_finite_ones
    (hfin : {n : ℕ | a n = 1}.Finite) : ∃ N, ∀ n ≥ N, DecreasingBlocker n := by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨2 * B + 1, ?_⟩
  intro n hn
  by_contra hdec
  have ha : a n = 1 := by
    apply (a_one_iff n).mpr
    refine ⟨?_, hdec⟩
    intro k hk
    have hmid : n - (k + 1) ≤ B := hB hk.2
    have hlt := k.isLt
    omega
  have hnB : n ≤ B := hB ha
  omega

/-- The infinitude question is equivalent to arbitrarily late indices with no
    nonconstant decreasing progression blocking 1. -/
theorem infinite_original_ones_iff :
    {n : ℕ | a n = 1}.Infinite ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬ DecreasingBlocker n := by
  constructor
  · intro h N
    by_contra hnone
    apply h
    apply (Set.finite_Iio N).subset
    intro n hn
    change n < N
    exact lt_of_not_ge (fun hge => hnone ⟨n, hge, ((a_one_iff n).mp hn).2⟩)
  · intro h hfin
    obtain ⟨N, hN⟩ := eventually_decreasing_blocker_of_finite_ones hfin
    obtain ⟨n, hn, hdec⟩ := h N
    exact hdec (hN n hn)

private def PrefixChecks (xs : Array ℕ) (n : ℕ) : Prop :=
  0 < xs[n]! ∧
    (∀ k : Fin (n / 2), (xs[n]! : ℤ) - xs[n - (k + 1)]! ≠
      (xs[n - (k + 1)]! : ℤ) - xs[n - 2 * (k + 1)]!) ∧
    ∀ m : Fin xs[n]!, 0 < m.val → ∃ k : Fin (n / 2),
      (m.val : ℤ) - xs[n - (k + 1)]! =
        (xs[n - (k + 1)]! : ℤ) - xs[n - 2 * (k + 1)]!

private instance (xs : Array ℕ) (n : ℕ) : Decidable (PrefixChecks xs n) := by
  unfold PrefixChecks
  infer_instance

private theorem checked_prefix_correct (xs : Array ℕ)
    (hcheck : ∀ i : Fin xs.size, PrefixChecks xs i.val) :
    ∀ n : ℕ, n < xs.size → xs[n]! = a n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  obtain ⟨hpos, hallowed, hminimal⟩ := hcheck ⟨n, hn⟩
  have hleft (k : Fin (n / 2)) : xs[n - 2 * (k + 1)]! = a (n - 2 * (k + 1)) := by
    have hk := k.isLt
    exact ih _ (by omega) (by omega)
  have hmid (k : Fin (n / 2)) : xs[n - (k + 1)]! = a (n - (k + 1)) := by
    have hk := k.isLt
    exact ih _ (by omega) (by omega)
  have hmem : xs[n]! ∈ originalCandidates n := by
    refine ⟨hpos, ?_⟩
    intro k
    simpa only [hleft k, hmid k] using hallowed k
  apply Nat.le_antisymm
  · by_contra! hlt
    let m : Fin xs[n]! := ⟨a n, hlt⟩
    obtain ⟨k, hk⟩ := hminimal m (a_pos n)
    exact (a_mem n).2 k (by simpa only [m, hmid k, hleft k] using hk)
  · rw [a_eq_sInf]
    exact Nat.sInf_le hmem

private def first91 : Array ℕ :=
  #[1, 1, 2, 1, 1, 2, 2, 4, 4, 1, 1, 2, 1, 1, 2, 2, 4, 4, 2, 4, 4, 5, 5, 8, 5, 5, 9, 1, 1, 2, 1, 1, 2, 2, 4, 4, 1, 1, 2, 1, 1, 2, 2, 4, 4, 2, 4, 4, 5, 5, 8, 5, 5, 9, 9, 4, 4, 5, 5, 10, 5, 5, 10, 2, 10, 13, 11, 10, 8, 11, 13, 10, 12, 10, 10, 12, 10, 11, 14, 20, 13, 1, 1, 2, 1, 1, 2, 2, 4, 4, 2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem first91_checks : ∀ n : Fin first91.size, PrefixChecks first91 n.val := by
  decide +kernel

theorem a_ninety : a 90 = 2 := by
  have h := checked_prefix_correct first91 first91_checks 90 (by decide)
  exact h.symm.trans (by decide)

theorem decreasing_blocker_ninety : DecreasingBlocker 90 := by
  have hi : a 26 = 9 :=
    (checked_prefix_correct first91 first91_checks 26 (by decide)).symm.trans (by decide)
  have hj : a 58 = 5 :=
    (checked_prefix_correct first91 first91_checks 58 (by decide)).symm.trans (by decide)
  refine ⟨⟨31, by decide⟩, ?_, ?_⟩
  · change 1 < a 58
    norm_num [hj]
  · change a 26 + 1 = 2 * a 58
    norm_num [hi, hj]

theorem weak_ninety : weak 90 = 1 := by
  apply (weak_one_iff_ternary01 90).mpr
  have h0 : ternary01 0 := by simp [ternary01]
  have h1 : ternary01 1 := ternary01_append (d := 1) h0 (by decide)
  have h3 : ternary01 3 := ternary01_append (d := 0) h1 (by decide)
  have h10 : ternary01 10 := ternary01_append (d := 1) h3 (by decide)
  have h30 : ternary01 30 := ternary01_append (d := 0) h10 (by decide)
  exact ternary01_append (d := 0) h30 (by decide)

end OMA.S_mo_338415

#print axioms OMA.S_mo_338415.weak_one_iff
#print axioms OMA.S_mo_338415.weak_one_iff_ternary01
#print axioms OMA.S_mo_338415.infinite_weak_ones
#print axioms OMA.S_mo_338415.infinite_original_ones_iff
#print axioms OMA.S_mo_338415.a_ninety
#print axioms OMA.S_mo_338415.decreasing_blocker_ninety
#print axioms OMA.S_mo_338415.weak_ninety
