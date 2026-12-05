import OMAStatements.S_mo_146572
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_146572.main := fun n a hn ha => by
  obtain rfl | h2 : a = 1 ∨ 2 ≤ a := by omega
  · simp
  have l := Nat.one_lt_pow hn.ne' h2
  set m := a ^ n - 1
  have hm : a ^ n = m + 1 := by omega
  have : NeZero m := ⟨by omega⟩
  let u := ZMod.unitOfCoprime a (Nat.Coprime.coprime_dvd_left (hm ▸ dvd_pow_self a hn.ne') (by simp : Nat.Coprime (m + 1) m))
  have ho : orderOf u = n := (orderOf_eq_iff hn).2 ⟨Units.ext (by simp [u, ← Nat.cast_pow, hm]), fun j hj h0 e => ?_⟩
  · rw [← ho, ← ZMod.card_units_eq_totient]; exact orderOf_dvd_card
  have e := congrArg Units.val e
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, u, ← Nat.cast_pow] at e
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at e
  have := Nat.le_of_dvd (by have := Nat.one_lt_pow h0.ne' h2; omega) ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 e.symm)
  have := Nat.pow_lt_pow_right h2 hj
  omega
