import OMAStatements.S_mo_232149
import Mathlib
open OMA.S_mo_232149
theorem OMA.solution : type_of% @OMA.S_mo_232149.main := by
  classical
  intro V G S p q hp hq hpq
  refine ⟨fun ⟨f, g, hf, hg, he⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
  · have hS x (hx : x ∈ S) : f x ∈ S := by
      obtain ⟨_, h | h⟩ := (he x (f x)).1 (.inl ⟨rfl, fun e => by simpa [differenceEdges, e] using (he x (p x)).2 ⟨hx, .inl rfl⟩⟩)
      exacts [h ▸ (hp.2.1 x hx).1, h ▸ (hq.2.1 x hx).1]
    have hc x (hx : x ∉ S) : f x ∉ S := fun h => hx (hf.1 x ▸ hS _ h)
    refine ⟨fun x => if x ∈ S then x else f x, fun x => ?_, fun x hx => by simpa [show x ∉ S from hx] using And.intro (hc x hx) (hf.2.1 x trivial).2, fun x hx => by simp [show x ∈ S by simpa using hx]⟩
    by_cases hx : x ∈ S <;> simp [hx, hc, hf.1 x]
  have hj a (ha : MatchingOn G S a) : MatchingOn G Set.univ (fun x => if x ∈ S then a x else r x) := by
    refine ⟨fun x => ?_, fun x _ => ⟨trivial, ?_⟩, by simp⟩ <;> by_cases hx : x ∈ S
    · simp [hx, (ha.2.1 x hx).1, ha.1 x]
    · simp [hx, show r x ∉ S from (hr.2.1 x hx).1, hr.1 x]
    · simpa [hx] using (ha.2.1 x hx).2
    · simpa [hx] using (hr.2.1 x hx).2
  refine ⟨_, _, hj p hp, hj q hq, fun x y => ?_⟩
  by_cases hx : x ∈ S
  · simp only [differenceEdges, alternatingEdges, hx, true_and]; have := hpq x hx; aesop
  · simp [differenceEdges, alternatingEdges, hx]
