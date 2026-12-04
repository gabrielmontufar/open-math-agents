import OMAStatements.S_mo_351777
import Mathlib
open OMA.S_mo_351777
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351777.main) := fun h => by
  obtain ⟨s, t, -, hc⟩ := h ⟨1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0⟩ (fun s t e => by simp [Conic.pencil, Conic.mk.injEq] at e; exact e)
    ((Set.finite_singleton ![0,0,1]).subset fun p ⟨⟨i, hi⟩, hx, hy⟩ => by simp [Conic.eval] at hx hy; ext j; fin_cases i <;> fin_cases j <;> simp_all)
  simpa [Conic.pencil] using hc ![0,0,1] (fun e => by simpa using congrFun e 2) (by simp [Conic.pencil, Conic.eval])
