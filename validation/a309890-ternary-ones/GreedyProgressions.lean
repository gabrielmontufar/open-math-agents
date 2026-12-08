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

end OMA.S_mo_338415

#print axioms OMA.S_mo_338415.weak_one_iff
#print axioms OMA.S_mo_338415.weak_one_iff_ternary01
#print axioms OMA.S_mo_338415.infinite_weak_ones
