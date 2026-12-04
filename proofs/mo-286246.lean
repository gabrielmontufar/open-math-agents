import OMAStatements.S_mo_286246
import Mathlib
open OMA.S_mo_286246
theorem OMA.solution : type_of% @OMA.S_mo_286246.main := by
  refine ⟨by unfold shear; fun_prop, ⟨fun ⟨x, y⟩ ⟨u, v⟩ h => ?_, fun ⟨x, y⟩ => ⟨(x, y - x ^ 2), by simp [shear]⟩⟩, fun p a b h => congrArg Prod.fst h, fun c t => ?_,
    fun c t => by simpa [leaf, shear, anchor] using (hasDerivAt_const t (1 : ℝ)).prodMk ((hasDerivAt_id t).const_mul (2 : ℝ)), fun p _ ⟨a, e⟩ => e ▸ rfl, fun c t f g hf hg => ⟨Prod.ext rfl ?_, sub_self _⟩⟩
  · simp only [shear, Prod.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; exact Prod.ext rfl (by linarith)
  · convert (hasDerivAt_id t).prodMk (((hasDerivAt_id t).pow 2).const_add c) using 1 <;> simp [leaf, shear, anchor, id] <;> rfl
  have h := (hasDerivAt_id t).const_mul (2 : ℝ)
  have df : deriv (fun s => 2 * s * f s) t = _ := (h.mul hf.hasDerivAt).deriv
  have dg : deriv (fun s => 2 * s * g s) t = _ := (h.mul hg.hasDerivAt).deriv
  change 2 * t * (f t * deriv g t - g t * deriv f t) = f t * deriv (fun s => 2 * s * g s) t - g t * deriv (fun s => 2 * s * f s) t
  rw [df, dg]; simp; ring
