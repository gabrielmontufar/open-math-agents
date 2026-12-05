import OMAStatements.S_mo_233306
import Mathlib
open OMA.S_mo_233306
theorem OMA.solution : type_of% @OMA.S_mo_233306.main := by
  intro r hr A H K _ _ _ _ _ hodd e β square hex hs x hx hz
  obtain ⟨y, rfl⟩ := (hex x).1 ((hs x).symm.trans hz)
  refine hx (AddMonoidHom.ext fun h => ?_)
  obtain ⟨⟨v, a⟩, rfl⟩ := e.symm.surjective h
  let g := y.comp e.symm.toAddMonoidHom
  have h1 : red (g (v, 0)) = 0 := (by decide : ∀ z : ZMod 4, z + z = 0 → red z = 0) _ (by simpa only [map_add, map_zero] using congrArg g (show (v, (0:A)) + (v, 0) = 0 from Prod.ext (funext fun i => (by decide : ∀ z : ZMod 2, z + z = 0) (v i)) (by simp)))
  obtain ⟨k, hk⟩ := hodd
  have hh := congrArg (red.comp g) (show Fintype.card A • ((0 : Fin r → ZMod 2), a) = 0 from Prod.ext (by simp) card_nsmul_eq_zero)
  rw [map_nsmul, map_zero, hk, add_nsmul, mul_nsmul, one_nsmul, (by decide : ∀ w : ZMod 2, 2 • w = 0), nsmul_zero, zero_add] at hh
  change red (g (v, a)) = 0
  rw [show ((v, a) : (Fin r → ZMod 2) × A) = (v, 0) + (0, a) by simp, map_add, map_add, h1]
  simpa using hh
