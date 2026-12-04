import OMAStatements.S_mo_77621
import Mathlib
open OMA.S_mo_77621
theorem OMA.solution : type_of% @OMA.S_mo_77621.main :=
  ⟨fun α R => ⟨fun h => by rw [h]; exact ⟨fun _ _ => id, fun _ _ => id⟩, fun h => funext fun x => funext fun y => propext ⟨h.1 x y, h.2 x y⟩⟩,
   fun X _ _ => ⟨fun _ _ _ => Subtype.ext (add_assoc _ _ _), fun {a b} f => ⟨a, ⟨(f.1 - dist a b) / 2, by simp; linarith [f.2]⟩, ⟨(f.1 + dist a b) / 2, by linarith [f.2]⟩, Subtype.ext (by simp [joinTrip]; ring)⟩,
    fun a b => ⟨⟨_, lt_add_one _⟩⟩, fun a e h => by have := congrArg Subtype.val h; simp [joinTrip] at this; linarith [e.2, dist_self a]⟩⟩
