import OMAStatements.S_mo_285625
import Mathlib
open OMA.S_mo_285625
theorem OMA.solution : type_of% @OMA.S_mo_285625.main := fun C hC s hs => by
  have b : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
  refine ⟨fun ⟨m, p⟩ => ⟨fun i => if i ∈ s then 1 else 0, fun h => by obtain ⟨i, hi⟩ := hs; simpa [hi] using congrFun h i, fun i hi => ?_, fun i hi j hj _ => by simp [hi, hj]; decide, fun h => (m h).elim⟩, fun ⟨z, n, sup, cyc, nb⟩ => ?_⟩
  · have : i ∈ s := by by_contra h; simp [h] at hi
    exact ⟨this, p _ (Finset.erase_ssubset this)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n
  have o j (js : j ∈ s) : z j = 1 := by
    by_cases e : j = i
    · exact e ▸ (b _).1 hi
    · exact ((by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (cyc j js i (sup i hi).1 e)).trans ((b _).1 hi)
  have hz : z = fun j => if j ∈ s then 1 else 0 := funext fun j => by split_ifs with h; exacts [o j h, by_contra fun c => h (sup j c).1]
  refine ⟨fun h => nb h hz, fun t ht => ?_⟩
  obtain ⟨j, js, jt⟩ := Finset.not_subset.1 (not_le_of_gt ht)
  exact hC (sup j ((b _).2 (o j js))).2 (Finset.subset_erase.2 ⟨ht.le, jt⟩)
