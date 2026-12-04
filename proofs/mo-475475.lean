import OMAStatements.S_mo_475475
import Mathlib
open OMA.S_mo_475475
theorem OMA.solution : type_of% @OMA.S_mo_475475.main := fun L _ _ => by
  have k (c d : Cocycles L) : Quotient.mk (cohomologySetoid L) c = Quotient.mk _ d ↔ ∃ f : L →ₗ[ℝ] ℝ, ∀ u v, shift L f (bracket L d.form u v) = bracket L c.form (shift L f u) (shift L f v) :=
    ⟨fun h => let ⟨f, e⟩ := Quotient.exact h; ⟨f, fun u v => Prod.ext (by simp [shift, bracket, e]) rfl⟩,
     fun ⟨f, h⟩ => Quotient.sound ⟨f, fun x y => eq_sub_of_add_eq (congrArg Prod.fst (h (0,x) (0,y)))⟩⟩
  exact ⟨fun B => ⟨fun h x y z => congrArg Prod.fst (h (0,x) (0,y) (0,z)), fun h u v w => Prod.ext (h _ _ _) (lie_jacobi u.2 v.2 w.2)⟩, k,
    fun h c => (k c _).1 (Subsingleton.elim _ _), fun h => ⟨fun x y => Quotient.inductionOn₂ x y fun c d => ((k c _).2 (h c)).trans ((k d _).2 (h d)).symm⟩⟩
