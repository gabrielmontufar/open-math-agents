import OMAStatements.S_mo_203259
import Mathlib
open OMA.S_mo_203259
theorem OMA.solution : type_of% @OMA.S_mo_203259.main := fun N A _ _ K => by
  classical
  refine ⟨fun h => ?_, fun ⟨T, L, ht, hl, h⟩ s => ⟨fun ⟨g, a⟩ => by rw [h]; exact mul_nonneg ((ht s).1 g) ((hl s g).1 a), by rw [Fintype.sum_prod_type]; simp_rw [h, ← Finset.mul_sum, (hl s _).2, mul_one]; exact (ht s).2⟩⟩
  let T s (g : SimpleGraph N) := ∑ a : N → A, K s (g, a)
  have ht s : ProbRow (T s) := ⟨fun g => Finset.sum_nonneg fun a _ => (h s).1 (g, a), by simpa only [T, ← Fintype.sum_prod_type] using (h s).2⟩
  refine ⟨T, fun s g a => if T s g = 0 then if a = s.2 then 1 else 0 else K s (g, a) / T s g, ht, fun s g => ?_, fun s g a => ?_⟩ <;> by_cases e : T s g = 0
  · exact ⟨fun a => by simp [e]; split <;> norm_num, by simp [e]⟩
  · exact ⟨fun a => by simpa [e] using div_nonneg ((h s).1 (g, a)) ((ht s).1 g), by simpa only [if_neg e, ← Finset.sum_div] using div_self e⟩
  · rw [e, zero_mul]; exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => (h s).1 (g, b)).1 e a (Finset.mem_univ a)
  · simp [e, mul_div_cancel₀ _ e]
