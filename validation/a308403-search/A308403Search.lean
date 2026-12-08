import OMAStatements.S_oeis_a308403

namespace A308403Search

open OMA.S_oeis_a308403
open scoped BigOperators

theorem alternating_succ (k : Nat) : s (k + 1) = (pr (k + 1) : Int) - s k := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
  have hsum : (∑ m ∈ Finset.Icc 1 k, (-1 : Int) ^ (k + 1 - m) * (pr m : Int)) = -s k := by
    unfold s
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    rw [show k + 1 - m = k - m + 1 by omega, pow_succ]
    ring
  change (∑ m ∈ Finset.Icc 1 (k + 1), (-1 : Int) ^ (k + 1 - m) * (pr m : Int)) =
    (pr (k + 1) : Int) - s k
  rw [hIcc, Finset.sum_insert hnot, hsum]
  simp [sub_eq_add_neg]

theorem alternating_add_two (k : Nat) :
    s (k + 2) = s k + ((pr (k + 2) : Int) - (pr (k + 1) : Int)) := by
  rw [show k + 2 = (k + 1) + 1 by omega, alternating_succ (k + 1), alternating_succ k]
  ring

theorem s_zero : s 0 = 0 := by
  simp [s]

theorem s_one : s 1 = 2 := by
  simpa [pr, s_zero] using alternating_succ 0

theorem s_two : s 2 = 1 := by
  have h := alternating_succ 1
  norm_num [pr, s_one] at h
  exact h

theorem gap_at_least_two (k : Nat) (hk : 0 < k) :
    (2 : Int) ≤ (pr (k + 2) : Int) - (pr (k + 1) : Int) := by
  have increasing : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime
  have older : 2 < Nat.nth Nat.Prime k := by
    simpa using increasing hk
  have step : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    increasing (by omega)
  have newer : 2 < Nat.nth Nat.Prime (k + 1) := older.trans step
  have oddOld : Nat.nth Nat.Prime k % 2 = 1 :=
    (Nat.prime_nth_prime k).eq_two_or_odd.resolve_left older.ne'
  have oddNew : Nat.nth Nat.Prime (k + 1) % 2 = 1 :=
    (Nat.prime_nth_prime (k + 1)).eq_two_or_odd.resolve_left newer.ne'
  have subOld : k + 1 - 1 = k := by omega
  have subNew : k + 2 - 1 = k + 1 := by omega
  simp only [pr, subOld, subNew]
  omega

theorem index_lower_bound : (k : Nat) → (k : Int) - 1 ≤ s k
  | 0 => by norm_num [s_zero]
  | 1 => by norm_num [s_one]
  | 2 => by norm_num [s_two]
  | k + 3 => by
    rw [show k + 3 = (k + 1) + 2 by omega, alternating_add_two]
    have prev := index_lower_bound (k + 1)
    have gap := gap_at_least_two (k + 1) (by omega)
    omega

theorem positive_at_pos {k : Nat} (hk : 0 < k) : 0 < s k := by
  by_cases h : k = 1
  · simp [h, s_one]
  · have bound := index_lower_bound k
    omega

theorem search_domain (n : Nat) :
    (∃ i j k : Nat, 0 < k ∧ (n : Int) = 6 ^ i + 3 ^ j + s k) ↔
      ∃ i j k : Nat, (6 : Int) ^ i ≤ (n : Int) - 2 ∧
        (3 : Int) ^ j ≤ (n : Int) - 2 ∧ 0 < k ∧ k < n ∧
        (n : Int) = 6 ^ i + 3 ^ j + s k := by
  constructor
  · rintro ⟨i, j, k, hk, h⟩
    have pSix : (0 : Int) < (6 : Int) ^ i := pow_pos (by decide) _
    have pThree : (0 : Int) < (3 : Int) ^ j := pow_pos (by decide) _
    have pSum : 0 < s k := positive_at_pos hk
    have lower := index_lower_bound k
    exact ⟨i, j, k, by omega, by omega, hk, by omega, h⟩
  · rintro ⟨i, j, k, _, _, hk, _, h⟩
    exact ⟨i, j, k, hk, h⟩

theorem cutoff_from_consecutive {n k : Nat} (hk : 0 < k)
    (h0 : (n : Int) - 2 < s k) (h1 : (n : Int) - 2 < s (k + 1)) :
    (j : Nat) → (n : Int) - 2 < s (k + j)
  | 0 => by simpa using h0
  | 1 => h1
  | j + 2 => by
    rw [show k + (j + 2) = (k + j) + 2 by omega, alternating_add_two]
    have prev := cutoff_from_consecutive hk h0 h1 j
    have gap := gap_at_least_two (k + j) (by omega)
    omega

end A308403Search

#print axioms A308403Search.alternating_add_two
#print axioms A308403Search.index_lower_bound
#print axioms A308403Search.search_domain
#print axioms A308403Search.cutoff_from_consecutive
