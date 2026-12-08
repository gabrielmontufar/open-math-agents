import OMAStatements.S_oeis_a217760
import Mathlib
open List Nat

/-!
# A217760: every nonnegative integer appears

Adapted from the merged proof of the sibling `oeis-a055170` (Sigrist's zero-count argument, by
Elia Yousf); only the order inside each (frequency, noun) pair differs. The noun 0 occurs exactly
once per added segment (all frequencies are positive), so stage n contains n + 1 zeros, and the
next segment then contains the frequency n + 1.
-/

namespace OMA.A217760H
open OMA.S_oeis_a217760

theorem nodup_eraseDups (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons x xs =>
    rw [eraseDups_cons, nodup_cons]
    exact ⟨by simp [mem_eraseDups], nodup_eraseDups _⟩
termination_by l.length
decreasing_by simpa using lt_succ_of_le (length_filter_le _ _)

theorem segment_zero_count {l : List ℕ} (h₀ : 0 ∈ l) :
    (nextSegment l).count 0 = 1 := by
  rw [nextSegment, count_flatMap]
  have hcount := count_flatMap (l := l.eraseDups) (f := fun x => [x]) (x := 0)
  rw [flatMap_singleton'] at hcount
  rw [← count_eq_one_of_mem (nodup_eraseDups l) (mem_eraseDups.mpr h₀), hcount]
  apply congrArg sum
  apply map_congr_left
  intro x hx
  have hpositive : 0 < l.count x := count_pos_iff.mpr (mem_eraseDups.mp hx)
  simp [Function.comp_apply, count_cons, hpositive.ne']

theorem zero_count (n : ℕ) : (stage n).count 0 = n + 1 := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    have h₀ : 0 ∈ stage n := count_pos_iff.mp (by omega)
    simp [stage, ih, segment_zero_count h₀, add_assoc]

theorem stage_covers (n : ℕ) : ∀ k ≤ n, k ∈ stage n := by
  induction n with
  | zero =>
    intro k hk
    simp [stage, eq_zero_of_le_zero hk]
  | succ n ih =>
    intro k hk
    rw [stage]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · apply mem_append_right
      apply mem_flatMap.mpr
      refine ⟨0, mem_eraseDups.mpr (ih 0 (zero_le _)), ?_⟩
      simp [zero_count]
    · exact mem_append_left _ (ih k (le_of_lt_succ hlt))

end OMA.A217760H

theorem OMA.solution : type_of% @OMA.S_oeis_a217760.main :=
  fun k => ⟨k, OMA.A217760H.stage_covers k k le_rfl⟩
