import OMAStatements.S_mo_430049
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_430049.main := fun {_ _} P {_} R S =>
  ⟨fun h => ⟨fun hh => ⟨_, h, 𝟙 _, hh.1, by simpa using hh.2, by simp⟩, fun ⟨Z, f, g, hf, hg, e⟩ => e ▸ ⟨R.downward_closed hf g, hg⟩⟩, fun hm hs x hx => by
    obtain ⟨t, ht, hu⟩ := hm (fun _ f hf => x f hf.2) fun _ _ _ g₁ g₂ _ _ h₁ h₂ e => hx g₁ g₂ h₁.2 h₂.2 e
    refine ⟨t, fun Y g hg => hs g hg (fun _ k _ => P.map k.op (x g hg)) _ _ (fun Z k hk => ?_) fun _ _ _ => rfl, fun u h => hu u fun _ f hf => h f hf.2⟩
    have := ht (k ≫ g) ⟨hk, S.downward_closed hg k⟩
    have hc := hx k (𝟙 Z) hg (S.downward_closed hg k) (by simp)
    simpa [← Functor.map_comp, ← comp_apply] using this.trans (by simpa using hc.symm)⟩
