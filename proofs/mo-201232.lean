import OMAStatements.S_mo_201232
open OMA.S_mo_201232
def g (s : Finset (Fin 4)) : Finset (Fin 3) :=
  if s = ∅ then ∅ else if s.card = 2 then if 0 ∈ s then {0,1} else {1,2}
  else if 2 ∈ s then {1} else if 3 ∈ s then {2} else {0}
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201232.main) := fun h => by
  have := h 4 3 {{0,1},{2,3}} {{0,1},{1,2}} (by unfold PureGraph; decide) (by unfold PureGraph; decide)
    (fun s => ⟨g s, (by decide : ∀ t : Face {{0,1},{2,3}}, g t ∈ faces {{0,1},{1,2}}) s⟩)
    (by decide) (by decide) (by decide) ⟨{1}, by decide⟩ ⟨{0,1}, by decide⟩ rfl rfl (by decide)
  revert this; decide
