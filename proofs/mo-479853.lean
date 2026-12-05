import OMAStatements.S_mo_479853
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_479853.main := by
  intro k _ _ V _ _ _ H irr U hN ⟨m, F, h0, hm, _, hf⟩
  let W : Submodule (AlgebraicClosure k) V := { carrier := {v | ∀ u : U, u.val.val v = v}, zero_mem' := by simp, add_mem' := fun ha hb u => by rw [map_add, ha u, hb u], smul_mem' := fun c a ha u => by rw [map_smul, ha u] }
  have top : W = ⊤ := by
    refine (irr W fun h v hv u => ?_).elim (fun hb => ?_) id
    · let t : U := ⟨h⁻¹ * u.val * (h⁻¹)⁻¹, hN.conj_mem _ u.2 _⟩
      exact (congrArg (fun g : H => g.val v) (by dsimp [t]; group : u.val * h = h * t.val)).trans (congrArg h.val (hv t))
    have aux : ∀ i ≤ m, F i = ⊥ := by
      intro i hi
      induction i with
      | zero => exact h0
      | succ i ih => exact le_bot_iff.1 fun v hv => hb ▸ (fun u => sub_eq_zero.1 (by simpa [ih (by omega)] using hf i (by omega) u v hv) : v ∈ W)
    exact hb.trans ((aux m le_rfl).symm.trans hm)
  exact eq_bot_iff.2 fun u hu => Subtype.ext (LinearEquiv.ext fun v => (top ▸ trivial : v ∈ W) ⟨u, hu⟩)
