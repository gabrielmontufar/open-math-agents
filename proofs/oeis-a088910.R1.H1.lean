import OMAReductions.R_oeis_a088910_R1

open scoped BigOperators

namespace A088910Bounded

private abbrev Index := Fin 101

/-- Row n records the signed prime bases for n, starting with 0. -/
private def table : Array (List ℤ) := #[
  [7, -11, -17, 19],
  [7, 11, -13],
  [5, 7, 17, -19],
  [2, -7, -11, 13],
  [2],
  [-2, 3],
  [-2, 3, 7, 11, -13],
  [3, -5, -7, -17, 19],
  [3, -7, -11, 13],
  [3],
  [3, 7, 11, -13],
  [-2, -3, -5, 7],
  [-2, -3, 5],
  [2, 3],
  [-3, -5, -11, 13],
  [-3, -5, 7],
  [-3, 5],
  [-3, 5, 7, 11, -13],
  [2, -3, -5, -11, 13],
  [2, -3, -5, 7],
  [2, -3, 5],
  [-2, 5],
  [-5, -11, -19, 23],
  [-5, -11, 13],
  [-5, 7],
  [5],
  [5, 7, 11, -13],
  [2, -5, -11, 13],
  [2, -5, 7],
  [2, 5],
  [-2, 3, 5],
  [3, -5, -11, -19, 23],
  [3, -5, -11, 13],
  [3, -5, 7],
  [3, 5],
  [-2, -3, -11, 13],
  [-2, -3, 7],
  [2, 3, -5, 7],
  [2, 3, 5],
  [-3, -11, 13],
  [-3, 7],
  [-3, 7, 11, 13, -17],
  [2, -3, -5, -7, 11],
  [2, -3, -11, 13],
  [2, -3, 7],
  [-2, 7],
  [-5, -7, -13, 17],
  [-5, -7, 11],
  [-11, 13],
  [7],
  [7, 11, 13, -17],
  [2, -5, -7, 11],
  [2, -11, 13],
  [2, 7],
  [-2, 3, 7],
  [3, -5, -7, -13, 17],
  [3, -5, -7, 11],
  [3, -11, 13],
  [3, 7],
  [-2, -3, -7, 11],
  [2, 3, -5, -7, 11],
  [-2, -3, 5, 7],
  [2, 3, 7],
  [-3, -7, 11],
  [-3, 5, -11, 13],
  [-3, 5, 7],
  [2, -3, -7, -13, 17],
  [2, -3, -7, 11],
  [-2, -7, 11],
  [2, -3, 5, 7],
  [-2, 5, 7],
  [-7, -13, 17],
  [-7, 11],
  [5, -11, 13],
  [5, 7],
  [2, -7, -13, 17],
  [2, -7, 11],
  [-2, 3, -7, 11],
  [2, 5, 7],
  [-2, 3, 5, 7],
  [3, -7, -13, 17],
  [3, -7, 11],
  [3, 5, -11, 13],
  [3, 5, 7],
  [-2, -3, 5, -7, 11],
  [2, 3, -7, 11],
  [-3, -5, -7, 13],
  [-3, -5, 11],
  [-3, 5, -7, 11],
  [-3, 7, 11, 17, -19],
  [2, -3, -5, -7, 13],
  [2, -3, -5, 11],
  [-2, -5, 11],
  [-2, 5, -7, 11],
  [-5, -7, -11, 17],
  [-5, -7, 13],
  [-5, 11],
  [5, -7, 11],
  [7, 11, 17, -19],
  [2, -5, -7, 13],
  [2, -5, 11]
]

private def row (n : Index) : List ℤ := table[n.val]?.getD []

private def primeBase (n : Index) (i : Fin (row n).length) : ℕ :=
  ((row n).get i).natAbs

private def sign (n : Index) (i : Fin (row n).length) : ℤ :=
  if (row n).get i < 0 then -1 else 1

private def Verified (n : Index) : Prop :=
  1 ≤ (row n).length ∧ (row n).length ≤ 5 ∧
    (∀ i j : Fin (row n).length, primeBase n i = primeBase n j → i = j) ∧
    (∀ i : Fin (row n).length, (primeBase n i).Prime) ∧
    (∑ i, sign n i * (primeBase n i : ℤ) ^ 2) = (n.val : ℤ)

private instance (n : Index) : Decidable (Verified n) := by
  unfold Verified
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem verified_table : ∀ n : Index, Verified n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a088910_R1.H1 := by
  intro n hn
  let index : Index := ⟨n, by omega⟩
  obtain ⟨hl, hu, distinct, primes, sum⟩ := verified_table index
  refine ⟨(row index).length, hl, hu, primeBase index, ?_, primes, sign index, ?_, sum⟩
  · intro i j eq
    exact distinct i j eq
  · intro i
    unfold sign
    split_ifs <;> simp

end A088910Bounded
