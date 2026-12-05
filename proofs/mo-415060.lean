import OMAStatements.S_mo_415060
import Mathlib
open OMA.S_mo_415060
theorem OMA.solution : type_of% @OMA.S_mo_415060.main := by
  classical
  refine ⟨fun inner A B C ha hb _ hab hac => by_contra fun h => ha ((hab.antisymm fun n hn => by_contra fun hna => h ⟨n, hn, hac hna⟩) ▸ hb), fun inner A matrix _ hA sg ag n => ?_⟩
  have amb bit : side matrix Set.univ bit ↔ bit A := by
    refine ⟨fun h => let ⟨y, _, hy⟩ := h A trivial; let ⟨z, hz⟩ := (sg A).2 rfl y; (hy z trivial).resolve_left (· hz), fun hb x _ => ?_⟩
    by_cases e : x = A
    · exact ⟨A, trivial, fun _ _ => .inr (e ▸ hb)⟩
    · obtain ⟨y, hy⟩ := not_forall.1 fun h => e ((sg x).1 h)
      exact ⟨y, trivial, fun z _ => .inl fun m => hy ⟨z, m⟩⟩
  have int bit : side matrix inner bit := fun x hx => by
    by_cases h : ∀ y ∈ inner, ∃ z ∈ inner, matrix x y z
    · exact (hA ((sg x).1 ((ag x hx).2 h) ▸ hx)).elim
    · push Not at h; obtain ⟨y, hy, k⟩ := h; exact ⟨y, hy, fun z hz => .inl (k z hz)⟩
  exact ⟨amb _, amb _, int _, int _⟩
