import OMAStatements.S_oeis_a084596
open OMA.S_oeis_a084596
theorem OMA.solution : type_of% @OMA.S_oeis_a084596.main := by
  have e m : a014085 m = 0 ↔ ¬∃ p, m^2 < p ∧ p < (m+1)^2 ∧ p.Prime := by
    simp [a014085, Finset.filter_eq_empty_iff]
  have z : a014085 0 = 0 := by decide
  simp only [a084596, Set.encard_eq_one, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨0, fun m => ⟨fun c => by_contra fun n => (e m).1 c (h m (by omega)), by rintro rfl; exact z⟩⟩,
    fun ⟨x, h⟩ m _ => by_contra fun c => by have := (h m).1 ((e m).2 c); have := (h 0).1 z; omega⟩
