import OMAStatements.S_oeis_a194828
import Mathlib
open OMA.S_oeis_a194828
theorem OMA.solution : type_of% @OMA.S_oeis_a194828.main := fun n => by
  have b {n q} (h : Admissible n q) : q < n := by obtain ⟨-, p, hp, rfl⟩ := h; have := hp.two_le; omega
  have c n q : candidate n q ↔ Admissible n q := ⟨fun ⟨hq, e, hp⟩ => ⟨hq, _, hp, by have := hp.two_le; omega⟩, fun ⟨hq, p, hp, e⟩ => by simp [candidate, show n - q = 2 * p by omega, hq, hp]⟩
  have f n q : first n q ↔ Least n q := by
    simp only [first, Finset.mem_range, c, Least]
    exact ⟨fun ⟨h, k⟩ => ⟨h, fun r hr => by_contra fun e => k r (by omega) hr⟩, fun ⟨h, k⟩ => ⟨h, fun r hr a => by have := k r a; omega⟩⟩
  simp only [recordTest, decide_eq_true_eq, Finset.mem_range, f, Record]
  exact ⟨fun ⟨a, o, q, _, hq, h⟩ => ⟨a, o, q, hq, fun m hm l mo r hr => h m l hm mo r (b hr.1) hr⟩, fun ⟨a, o, q, hq, h⟩ => ⟨a, o, q, b hq.1, hq, fun m l hm mo r _ hr => h m hm l mo r hr⟩⟩
