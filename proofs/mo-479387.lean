import OMAStatements.S_mo_479387
open OMA.S_mo_479387
def lab (u : Sheet) : Deck := if u = 0 then 0 else 2
def bandAt (x : Sheet) : Sheet ≃ Arrow x x :=
  ⟨fun u => ⟨lab u, by rw [(by decide : ∀ u : Sheet, parity (lab u) = 0), zero_add]⟩, fun a => if a.1 = 0 then 0 else 1,
   (by decide : ∀ u : Sheet, (if lab u = 0 then 0 else 1) = u), fun a => Subtype.ext ((by decide : ∀ d : Deck, parity d = 0 → lab (if d = 0 then 0 else 1) = d) _ (by simpa using a.2))⟩
theorem OMA.solution : type_of% @OMA.S_mo_479387.main :=
  ⟨fun x y => let ⟨d, h⟩ := (by decide : ∀ x y : Sheet, ∃ d : Deck, parity d + x = y) x y; ⟨⟨d, h⟩⟩,
   ⟨bandAt, fun _ => rfl, fun _ u v => Subtype.ext ((by decide : ∀ u v : Sheet, lab (u+v) = lab v + lab u) u v), fun _ _ _ _ => Subtype.ext (add_comm _ _), fun _ _ => rfl⟩,
   fun x => ⟨fun ⟨a, ha⟩ => (by decide : ∀ x : Sheet, ∀ d : Deck, parity d + x = x+1 → d+d = 0 → False) x a.1 a.2 ha⟩⟩
