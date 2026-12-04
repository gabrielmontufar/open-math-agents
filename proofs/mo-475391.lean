import OMAStatements.S_mo_475391
import Mathlib

open OMA.S_mo_475391

private theorem key {α : Type*} [LinearOrder α] : ∀ (l₂ l₁ : List α), l₁.Perm l₂ →
    l₂.Pairwise (· ≥ ·) → l₁ ≤ l₂
  | [], l₁, h, _ => by simp [List.Perm.nil_eq h.symm] at *
  | b :: t, [], h, _ => absurd h.length_eq (by simp)
  | b :: t, a :: s, h, hs => by
    have hab : a ≤ b := by
      have : a ∈ b :: t := h.subset (by simp)
      rcases List.mem_cons.1 this with rfl | hm
      · exact le_rfl
      · exact (List.pairwise_cons.1 hs).1 a hm
    rcases hab.lt_or_eq with hlt | rfl
    · exact le_of_lt (List.Lex.rel hlt)
    · exact List.cons_le_cons a (key t s ((List.perm_cons a).1 h) (List.pairwise_cons.1 hs).2)

theorem OMA.solution : type_of% @OMA.S_mo_475391.main := by
  intro m n A
  have hb : ∀ ρ σ, matrixWord A ρ σ ≤ bestForColumns A σ := fun ρ σ =>
    key _ _ ((Equiv.Perm.ofFn_comp_perm ρ _).trans (Equiv.Perm.ofFn_comp_perm _ _).symm)
      (List.pairwise_ofFn.2 fun _ _ h =>
        Tuple.monotone_sort (fun i => OrderDual.toDual (rowWord A σ i)) h.le)
  refine ⟨fun ρ σ => (hb ρ σ).trans
    (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))), ?_⟩
  obtain ⟨σ, -, hσ⟩ := Finset.mem_image.1
    (Finset.max'_mem (Finset.univ.image (bestForColumns A)) (Finset.univ_nonempty.image _))
  exact ⟨_, σ, hσ.symm⟩
