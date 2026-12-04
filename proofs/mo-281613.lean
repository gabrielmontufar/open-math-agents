import OMAStatements.S_mo_281613
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_281613.main := fun {X Y Z} _ _ _ _ _ _ A B =>
  ⟨⟨B.toLinearMap.quotKerEquivRange, B.toLinearMap.quotKerEquivRange_apply_mk, fun u v => by rw [Submodule.Quotient.eq]; change _ ↔ B (u - v) = 0; rw [map_sub, sub_eq_zero],
    Submodule.Quotient.norm_mk_le B.ker, fun q ε hε => let ⟨u, hu, hn⟩ := Submodule.Quotient.norm_mk_lt q hε; ⟨u, hu ▸ (B.toLinearMap.quotKerEquivRange_apply_mk u).symm, hn⟩⟩,
   fun E lift f g => by
    have hz (u : X) (h : B u = g.1) : u - E g ∈ B.ker := by change B (u - E g) = 0; rw [map_sub, h, lift, sub_self]
    refine ⟨⟨⟨fun u => ⟨⟨u.1 - E g, hz _ u.2.2⟩, by simp [u.2.1]⟩, fun v => ⟨v.1.1 + E g, by simp [v.2], by simp [lift, show B v.1.1 = 0 from v.1.2]⟩,
      fun u => Subtype.ext (sub_add_cancel _ _), fun v => Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))⟩, fun _ => rfl⟩, fun C _ b u ha hb => ?_⟩
    have h := b ⟨u - E g, hz u hb⟩
    simp only [map_sub, ha] at h
    calc ‖u‖ = ‖u - E g + E g‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h (E.le_opNorm g))⟩
