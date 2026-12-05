import OMAStatements.S_mo_382944
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_382944.main := by
  classical
  intro n Ω A f hA hne hf φ
  have hz x : Metric.infDist x (frontier A) = 0 ↔ x ∈ frontier A := by rw [← Metric.mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  have ha x : |φ x| = Metric.infDist x (frontier A) := by dsimp [φ]; split_ifs <;> simp [abs_of_nonneg Metric.infDist_nonneg]
  have h0 x : φ x = 0 ↔ x ∈ frontier A := by rw [← hz, ← ha, abs_eq_zero]
  refine ⟨fun x _ => ha x, ext fun x => and_congr_right fun _ => h0 x, fun x hx => ?_⟩
  have hp : 0 < φ x ↔ 0 < f x := by
    rw [(hf x hx).1]
    by_cases h : x ∈ A
    · simp only [φ, h, if_true]; rw [Metric.infDist_nonneg.lt_iff_ne', ne_eq, hz]; exact ⟨fun k => by_contra fun i => k ⟨subset_closure h, i⟩, fun i k => k.2 i⟩
    · simp only [φ, h, if_false, neg_pos]; exact iff_of_false (not_lt.2 Metric.infDist_nonneg) fun i => h (interior_subset i)
  have hq : φ x = 0 ↔ f x = 0 := (h0 x).trans (hf x hx).2.symm
  refine ⟨hp, ?_⟩
  rw [← not_le, ← not_le (b := f x), le_iff_lt_or_eq, le_iff_lt_or_eq, hp, eq_comm, hq, eq_comm]
