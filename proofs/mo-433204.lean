import OMAStatements.S_mo_433204
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_433204.main := fun X P _ => ⟨fun h x => by
    obtain ⟨n, ⟨e⟩⟩ := h x
    have H (m : Fin n → ℕ) : e (∑ i, m i • e.symm (Pi.single i 1)) = m := by simp [map_sum, map_nsmul, ← Pi.single_smul, Finset.univ_sum_single]
    exact ⟨n, _, fun a => ⟨e a, e.injective (H _), fun m hm => (H m).symm.trans (congrArg e hm)⟩⟩,
  fun h x => by
    obtain ⟨k, b, hb⟩ := h x
    exact ⟨k, ⟨(AddEquiv.ofBijective (Fintype.linearCombination ℕ b).toAddMonoidHom ⟨fun m n e => (hb _).unique (by simpa [Fintype.linearCombination_apply] using e) (by simp), fun a => (hb a).exists.imp fun w hw => by simpa [Fintype.linearCombination_apply]⟩).symm⟩⟩⟩
