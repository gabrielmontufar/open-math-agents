import OMAStatements.S_mo_433971
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_433971.main := fun C D _ _ _ κ _ _ _ _ F =>
  ⟨fun _ J _ K A _ => ⟨fun a b e => (cancel_mono (limit.post K F)).1 e, fun b => ⟨b ≫ inv (limit.post K F), by simp⟩⟩,
   fun h => ⟨fun {J} _ => ⟨fun {K} => by
    have hg := (isCardinalFilteredGenerator_isCardinalPresentable D κ).isStrongGenerator
    have : Mono (limit.post K F) := ⟨fun a b e => hg.isSeparating _ _ fun A hA f => (h J K A hA).1 (by simp only [Category.assoc, e])⟩
    have := hg.isIso_of_mono (limit.post K F) fun A hA => (h J K A hA).2
    exact preservesLimit_of_isIso_post F K⟩⟩⟩
