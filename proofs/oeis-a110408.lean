import OMAStatements.S_oeis_a110408
open Nat List

open OMA.S_oeis_a110408 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110408.main) := fun h => by
  have b (m : ℕ) : 11 ∣ ofDigits 10 (replicate m [1, 4, 3]).flatten := by
    induction m with
    | zero => simp
    | succ m ih => rw [replicate_succ, flatten_cons, ofDigits_append]; norm_num [ofDigits]; omega
  have := (h 143 (by omega)).1 fun m _ p => ?_
  · revert this; norm_num
  · have e : F 143 m = 143 + 1000 * ofDigits 10 (replicate m [1, 4, 3]).flatten := by
      norm_num [F, rev, ofDigits_append, ofDigits]; ring
    rcases p.eq_one_or_self_of_dvd 11 (by rw [e]; have := b m; omega) with h | h <;> omega
