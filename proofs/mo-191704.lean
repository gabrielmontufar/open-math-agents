import OMAStatements.S_mo_191704
import Mathlib
open OMA.S_mo_191704
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191704.main) := fun h => by
  have := h 0 2 (fun _ => 0) 0 (-1) id Real.exp 1 continuousOn_const (by norm_num)
    (fun x _ => by simpa using ⟨hasDerivAt_id x, hasDerivAt_const x (1:ℝ)⟩) (fun x _ => by simpa using Real.hasDerivAt_exp x)
    ⟨by norm_num, by norm_num⟩ (by simp [wronskian])
  unfold wronskian at this
  simp [Real.deriv_exp] at this
