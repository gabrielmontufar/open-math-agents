import OMAReductions.R_oeis_a255160_R1

open Finset OMA.S_oeis_a255160

private def triangular (t : ℕ) : ℕ := t * (t + 1) / 2

private def triangularIndex (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

private theorem triangularIndex_exact (t : ℕ) : triangularIndex (triangular t) = t := by
  have hmod : (t * (t + 1)) % 2 = 0 := by
    have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rw [Nat.mul_mod t (t + 1) 2, Nat.add_mod t 1 2]
    rcases h with h | h <;> simp [h]
  have ht : 2 * triangular t = t * (t + 1) := by
    unfold triangular
    have := Nat.mod_add_div (t * (t + 1)) 2
    omega
  have hs : 8 * triangular t + 1 = (2 * t + 1)^2 := by
    calc
      8 * triangular t + 1 = 4 * (2 * triangular t) + 1 := by ring
      _ = (2 * t + 1)^2 := by rw [ht]; ring
  unfold triangularIndex
  rw [hs, Nat.sqrt_eq']
  omega

private theorem le_triangular (t : ℕ) : t ≤ triangular t := by
  cases t with
  | zero => decide
  | succ t =>
    have h := Nat.mul_le_mul_left (t + 1) (show 2 ≤ t + 1 + 1 by omega)
    unfold triangular
    change (t + 1) ≤ (t + 1) * (t + 1 + 1) / 2
    rw [Nat.mul_comm (t + 1) 2] at h
    omega

private def goodPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (range (Nat.sqrt m + 1) ×ˢ range (Nat.sqrt m + 1)).filter fun xy =>
    let squares := xy.1 ^ 2 + xy.2 ^ 2
    let t := triangularIndex (m - squares)
    xy.1 ≤ xy.2 ∧ squares ≤ m ∧ 0 < t ∧ triangular t = m - squares

private theorem reduced_count (m : ℕ) : r m = (goodPairs m).card := by
  unfold r
  symm
  refine card_bij
    (fun xy _ => (xy.1, xy.2, triangularIndex (m - (xy.1 ^ 2 + xy.2 ^ 2)))) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [goodPairs, mem_filter, mem_product, mem_range] at hxy
    obtain ⟨⟨hx, hy⟩, hsort, hbound, hpos, heq⟩ := hxy
    have hx' := hx.trans_le (Nat.succ_le_succ (Nat.sqrt_le_self m))
    have hy' := hy.trans_le (Nat.succ_le_succ (Nat.sqrt_le_self m))
    let t := triangularIndex (m - (x ^ 2 + y ^ 2))
    have ht : t < m + 1 := by
      have h := le_triangular t
      change triangular t = m - (x ^ 2 + y ^ 2) at heq
      omega
    simp only [mem_filter, mem_product, mem_range]
    refine ⟨⟨hx', hy', ht⟩, hsort, hpos, ?_⟩
    change x ^ 2 + y ^ 2 + triangular t = m
    omega
  · intro a _ b _ h
    exact Prod.ext (congrArg Prod.fst h) (congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) h)
  · rintro ⟨x, y, t⟩ hxyz
    simp only [mem_filter, mem_product, mem_range] at hxyz
    obtain ⟨_, hsort, hpos, heq⟩ := hxyz
    change x ^ 2 + y ^ 2 + triangular t = m at heq
    have hbound : x ^ 2 + y ^ 2 ≤ m := by omega
    have hrem : m - (x ^ 2 + y ^ 2) = triangular t := by omega
    have hrecover : triangularIndex (m - (x ^ 2 + y ^ 2)) = t := by
      rw [hrem]; exact triangularIndex_exact t
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [goodPairs, mem_filter, mem_product, mem_range]
      rw [hrecover, hrem]
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega)),
        Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))⟩, hsort, hbound, hpos, rfl⟩
    · exact Prod.ext rfl (Prod.ext rfl hrecover)

/-- Witnesses from the b-file of OEIS A255160, in increasing order of the requested counts. -/
private def witnesses : Array ℕ := #[
  1, 3, 10, 11, 19, 35, 55, 46, 71, 136,
  86, 131, 200, 170, 221, 275, 271, 235, 236, 401,
  341, 326, 491, 478, 586, 431, 731, 716, 536, 635,
  775, 851, 821, 695, 1040, 950, 1241, 1171, 1160, 1031,
  1306, 1115, 1801, 1460, 1706, 1391, 1531, 1685, 1790, 1670,
  2081, 1745, 2161, 2021, 1976, 2330, 2350, 2216, 2645, 2615,
  2480, 3056, 2966, 2510, 2935, 3491, 2840, 3740, 2636, 4121,
  2900, 3551, 4328, 3890, 3791, 3071, 4856, 4006, 5531, 4706,
  4265, 4625, 4001, 5045, 4331, 5240, 4226, 5681, 4526, 4811,
  5315, 5780, 6806, 5735, 5021, 6176, 6815, 5255, 6866, 6305
]

private abbrev Input := Fin 100

private def witness (i : Input) : ℕ := witnesses[i.val]?.getD 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem witnesses_valid : ∀ i : Input, 0 < witness i ∧
    (goodPairs (witness i)).card = i.val + 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a255160_R1.H1 := by
  intro n hn hn0
  let i : Input := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by dsimp [i]; omega
  obtain ⟨hm, hcount⟩ := witnesses_valid i
  exact ⟨witness i, hm, (reduced_count _).trans (hcount.trans hi)⟩
