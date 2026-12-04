import OMAStatements.S_mo_335717
import Mathlib
open OMA.S_mo_335717
theorem OMA.solution : type_of% @OMA.S_mo_335717.main := fun f => by
  have h (p : Curve f) : Real.sqrt ‖f p.1.1‖ = ‖p.1.2‖ := by rw [← p.2, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have e x : ∃ y : ℂ, y ^ 2 = f x := IsAlgClosed.exists_pow_nat_eq _ (by decide)
  refine ⟨Set.ext fun w => ⟨by rintro ⟨p, rfl⟩; exact (h p).symm, fun hw => let ⟨y, hy⟩ := e w.1; ⟨⟨(w.1, y), hy⟩, Prod.ext rfl ((h ⟨_, hy⟩).symm.trans hw.symm)⟩⟩, fun x hx => ?_,
    fun x hx => ⟨⟨(x, 0), by simp [hx]⟩, rfl, fun p hp => Subtype.ext (Prod.ext hp (by have := p.2; rw [hp, hx] at this; simpa using this))⟩⟩
  obtain ⟨y, hy⟩ := e x
  refine ⟨⟨(x, y), hy⟩, ⟨(x, -y), by simpa using hy⟩, rfl, rfl, fun h => hx ?_, by simp [visual], fun r hr => ?_⟩
  · have : y = -y := congrArg (·.1.2) h
    rw [← hy, show y = 0 by linear_combination this / 2]; simp
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show r.1.2 ^ 2 = y ^ 2 by rw [r.2, hr, hy]) with h | h <;> [left; right] <;> exact Subtype.ext (Prod.ext hr h)
