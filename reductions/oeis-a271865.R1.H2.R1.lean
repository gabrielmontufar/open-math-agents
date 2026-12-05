import OMAReductions.R_oeis_a271865_R1

/-!
The alternating prefix sum separates two possible kinds of surviving
trajectory. A trajectory which stays inside after some index has a
constant alternating coordinate, which must lie strictly between the
successive prefix sums. H1 excludes that constant coordinate. H2
reduces positive trajectories to this eventually inside case.
-/

namespace OMA.R_oeis_a271865_R1_H2_R1

open OMA.S_oeis_a271865 (term)

def H1 : Prop :=
  let S (j : ℕ) : ℤ := (List.range j).foldl
    (fun s i => if i % 2 = 0 then s + (term i : ℤ) else s - (term i : ℤ)) 0
  ∀ (c : ℤ) (N : ℕ), ∃ k : ℕ,
    ¬ (if (N + k) % 2 = 0 then S (N + k) < c else c < S (N + k))

def H2 : Prop :=
  let rank (d j : ℕ) : ℕ := (List.range j).foldl
    (fun r i => if r = 0 then 0 else if r ≤ term i then term i - r else r - 1) d
  ∀ d : ℕ, (∀ j : ℕ, 0 < rank d j) →
    ∃ N : ℕ, ∀ k : ℕ, rank d (N + k) ≤ term (N + k)

theorem main : H1 → H2 → OMA.R_oeis_a271865_R1.H2 := by
  classical
  intro noTrap eventuallyInside
  let S (j : ℕ) : ℤ := (List.range j).foldl
    (fun s i => if i % 2 = 0 then s + (term i : ℤ) else s - (term i : ℤ)) 0
  let rank (d j : ℕ) : ℕ := (List.range j).foldl
    (fun r i => if r = 0 then 0 else if r ≤ term i then term i - r else r - 1) d
  let tag (d j : ℕ) : ℤ :=
    if j % 2 = 0 then S j + (rank d j : ℤ) else S j - (rank d j : ℤ)
  change ∀ (c : ℤ) (N : ℕ), ∃ k : ℕ,
    ¬ (if (N + k) % 2 = 0 then S (N + k) < c else c < S (N + k)) at noTrap
  change ∀ d : ℕ, (∀ j : ℕ, 0 < rank d j) →
    ∃ N : ℕ, ∀ k : ℕ, rank d (N + k) ≤ term (N + k) at eventuallyInside
  change ∀ B : ℕ, ∃ L : ℕ, ∀ d ≤ B, rank d L = 0
  have rankStep (d j : ℕ) :
      rank d (j + 1) =
        if rank d j = 0 then 0
        else if rank d j ≤ term j then term j - rank d j else rank d j - 1 := by
    simp only [rank, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have sumStep (j : ℕ) :
      S (j + 1) = if j % 2 = 0 then S j + (term j : ℤ) else S j - (term j : ℤ) := by
    simp only [S, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have tagFixed (d j : ℕ) (positive : 0 < rank d j) (inside : rank d j ≤ term j) :
      tag d (j + 1) = tag d j := by
    by_cases even : j % 2 = 0
    · have odd : (j + 1) % 2 ≠ 0 := by omega
      simp only [tag, rankStep, sumStep, if_pos even, if_neg odd,
        if_neg (Nat.ne_of_gt positive), if_pos inside]
      omega
    · have nextEven : (j + 1) % 2 = 0 := by omega
      simp only [tag, rankStep, sumStep, if_neg even, if_pos nextEven,
        if_neg (Nat.ne_of_gt positive), if_pos inside]
      omega
  have hit (d : ℕ) : ∃ L, rank d L = 0 := by
    by_cases absorbed : ∃ L, rank d L = 0
    · exact absorbed
    · have positive (j : ℕ) : 0 < rank d j := by
        have nonzero : rank d j ≠ 0 := fun zero => absorbed ⟨j, zero⟩
        omega
      obtain ⟨N, inside⟩ := eventuallyInside d positive
      have fixed (k : ℕ) : tag d (N + k) = tag d N := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [show N + (k + 1) = N + k + 1 by omega]
          exact (tagFixed d (N + k) (positive (N + k)) (inside k)).trans ih
      obtain ⟨k, escapes⟩ := noTrap (tag d N) N
      have positiveNow := positive (N + k)
      have atTag := fixed k
      apply False.elim
      apply escapes
      by_cases even : (N + k) % 2 = 0
      · change (if (N + k) % 2 = 0 then S (N + k) < tag d N
          else tag d N < S (N + k))
        rw [if_pos even]
        change (if (N + k) % 2 = 0 then S (N + k) + (rank d (N + k) : ℤ)
          else S (N + k) - (rank d (N + k) : ℤ)) = tag d N at atTag
        rw [if_pos even] at atTag
        omega
      · rw [if_neg even]
        change (if (N + k) % 2 = 0 then S (N + k) + (rank d (N + k) : ℤ)
          else S (N + k) - (rank d (N + k) : ℤ)) = tag d N at atTag
        rw [if_neg even] at atTag
        omega
  have persists (d a : ℕ) (zero : rank d a = 0) (k : ℕ) : rank d (a + k) = 0 := by
    induction k with
    | zero => exact zero
    | succ k ih =>
      rw [show a + (k + 1) = a + k + 1 by omega, rankStep, ih]
      rfl
  have later (d a b : ℕ) (order : a ≤ b) (zero : rank d a = 0) : rank d b = 0 := by
    obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le order
    rw [eq]
    exact persists d a zero k
  intro B
  induction B with
  | zero =>
    refine ⟨0, fun d hd => ?_⟩
    have zero : d = 0 := by omega
    subst d
    rfl
  | succ B ih =>
    obtain ⟨a, earlier⟩ := ih
    obtain ⟨b, newest⟩ := hit (B + 1)
    refine ⟨max a b, fun d inside => ?_⟩
    by_cases old : d ≤ B
    · exact later d a (max a b) (Nat.le_max_left _ _) (earlier d old)
    · have top : d = B + 1 := by omega
      subst d
      exact later (B + 1) b (max a b) (Nat.le_max_right _ _) newest

end OMA.R_oeis_a271865_R1_H2_R1
