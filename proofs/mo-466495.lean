import OMAStatements.S_mo_466495
import Mathlib
open CategoryTheory Opposite OMA.S_mo_466495
theorem OMA.solution : type_of% @OMA.S_mo_466495.main := fun {C D} _ _ W F L π => by
  let t := universalMap W F L π
  have ht X f (α : W ⟶ homDiagram F X) : t.app (op X) f = α ↔ ∀ c w, f ≫ π.app c w = α.app c w :=
    ⟨fun h c w => congrArg (·.app c w) h, fun h => by change (show W ⟶ homDiagram F X from t.app (op X) f) = α; ext c w; exact h c w⟩
  refine ⟨fun h => ?_, fun ⟨e, he⟩ X α => ?_⟩
  · have (X : Dᵒᵖ) : IsIso (t.app X) := (isIso_iff_bijective _).2 ⟨fun f g e => let ⟨k, _, u⟩ := h X.unop (t.app X f); (u f ((ht _ f _).1 rfl)).trans (u g ((ht _ g _).1 e.symm)).symm, fun α => let ⟨f, hf, _⟩ := h X.unop α; ⟨f, (ht _ f α).2 hf⟩⟩
    have := NatIso.isIso_of_isIso_app t
    exact ⟨asIso t, rfl⟩
  · have hb : Function.Bijective (t.app (op X)) := by rw [show t = e.hom from he.symm]; exact (isIso_iff_bijective _).1 inferInstance
    obtain ⟨f, hf⟩ := hb.2 α
    exact ⟨f, (ht X f α).1 hf, fun g hg => hb.1 (((ht X g α).2 hg).trans hf.symm)⟩
