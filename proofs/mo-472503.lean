import OMAStatements.S_mo_472503
import Mathlib
open Real Finset
open OMA.S_mo_472503

theorem OMA.solution : type_of% @OMA.S_mo_472503.main := by
  intro ι _ _
  classical
  let c : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : (∑ _i : ι, c) = 1 := by simp [c, Fintype.card_ne_zero]
  refine ⟨fun _ => c, ⟨fun _ => hc.le, hs⟩, fun _ => hc, ?_, ?_⟩
  · intro p hp
    have hd : D p (fun _ => c) = -H p - log c := by
      unfold D H
      simp only [neg_neg]
      calc
        _ = ∑ i, (p i * log (p i) - p i * log c) := by
          apply sum_congr rfl
          intro i _
          by_cases h : p i = 0
          · simp [h]
          · rw [log_div h hc.ne', mul_sub]
        _ = _ := by rw [sum_sub_distrib, ← sum_mul, hp.2, one_mul]
    have hu : H (fun _ : ι => c) = -log c := by unfold H; rw [← sum_mul, hs, one_mul]
    have hnon : 0 ≤ D p (fun _ => c) := by
      calc
        0 = ∑ i, (p i - c) := by rw [sum_sub_distrib, hp.2, hs, sub_self]
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          rcases (hp.1 i).eq_or_lt with hz | h
          · simp [← hz, hc.le]
          · have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hc h)) h.le
            have cancel : p i * (c / p i) = c := by field_simp
            have hbound : p i * (c / p i - 1) = c - p i := by
              calc
                p i * (c / p i - 1) = p i * (c / p i) - p i := by ring
                _ = c - p i := by rw [cancel]
            rw [hbound, log_div hc.ne' h.ne'] at hh
            have htarget : p i - c ≤ p i * (log (p i) - log c) := by linarith
            have hlog : log (p i / (fun _ : ι => c) i) = log (p i) - log c := by
              rw [log_div h.ne' hc.ne']
            rw [hlog]
            exact htarget
    constructor <;> linarith
  · let a := Classical.choice (inferInstance : Nonempty ι)
    let e : ι → ℂ := fun i => if i = a then 1 else 0
    refine ⟨e, ⟨?_, ?_⟩, ?_, ?_⟩
    · ext i; by_cases h : i = a <;> simp [e, h]
    · ext i; by_cases h : i = a <;> simp [e, h]
    · intro h; simpa [e] using congrFun h a
    · intro f hf hfe
      have off (i : ι) (h : i ≠ a) : f i = 0 := by simpa [e, h] using (congrFun hfe i).symm
      have ha : f a * (f a - 1) = 0 := by rw [mul_sub, mul_one]; exact sub_eq_zero.mpr (congrFun hf.2 a)
      rcases mul_eq_zero.mp ha with hh | hh
      · left; funext i; by_cases h : i = a <;> simp [h, hh, off]
      · right; funext i; by_cases h : i = a <;> simp [e, h, sub_eq_zero.mp hh, off]
