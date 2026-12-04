import OMAStatements.S_mo_429935
import Mathlib
open OMA.S_mo_429935
theorem OMA.solution : type_of% @OMA.S_mo_429935.main := by
  refine ⟨fun u => ⟨fun h => ?_, by rintro rfl v; simp [form, delta, alpha]; ring⟩, fun u => ⟨fun h => ?_, by rintro rfl v; simp [form, alpha]⟩, fun k w hk => ?_,
    fun k j q => ⟨⟨⟨fun v => j.val*v.1 + k*v.2.1 + q*v.2.2, fun x y => by simp; ring⟩, fun a x => by simp; ring⟩, by simp⟩⟩
  · have A := h (1,0,0); have B := h (0,0,1); have C := h (0,1,0); simp [form, delta, alpha] at A B C
    exact Prod.ext (by linear_combination A / 2) (Prod.ext B C)
  · have A := h (1,0,0); have B := h (0,0,1); have C := h (0,1,0); simp [form, alpha] at A B C
    exact Prod.ext A (Prod.ext B C)
  rw [show ((-1,1,0) : Cartan) = (0,1,0) - (1,0,0) by norm_num, map_sub, hk]
  refine ⟨rfl, fun ⟨⟨n, hn⟩, ⟨j, hj⟩⟩ => ⟨⟨j, ?_⟩, hj⟩, fun ⟨j, hj⟩ => hj ▸ ⟨⟨k - j.1, (Nat.cast_sub (by omega)).symm⟩, ⟨j, rfl⟩⟩⟩
  rw [hj] at hn
  have : k = n + j := by exact_mod_cast (by linear_combination hn : (k : ℂ) = n + j)
  omega
