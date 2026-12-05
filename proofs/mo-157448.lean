import OMAStatements.S_mo_157448
import Mathlib
open Subgroup
theorem OMA.solution : type_of% @OMA.S_mo_157448.main := fun G _ => by
  classical
  refine le_antisymm (le_iInf fun w => ?_) (le_iInf fun H => ?_)
  · refine iInf_le (fun H : {H : Subgroup G // centralizer (H : Set G) = center G} => H.1) ⟨closure (Set.range fun x => (w x).1), le_antisymm (fun x hx => by_contra fun hn => (w ⟨x, hn⟩).2 ?_) fun x hx => mem_centralizer_iff.2 fun t _ => mem_center_iff.1 hx t⟩
    exact mem_centralizer_iff.2 fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact (mem_centralizer_iff.1 hx _ (subset_closure ⟨⟨x, hn⟩, rfl⟩)).symm
  have hex (x : {x : G // x ∉ center G}) : ∃ y ∈ H.1, y ∉ centralizer {x.1} := by
    by_contra hn; push Not at hn
    exact x.2 (H.2.le (mem_centralizer_iff.2 fun y hy => (mem_centralizer_iff.1 (hn y hy) x.1 rfl).symm))
  choose y hy hny using hex
  exact (iInf_le _ fun x => ⟨y x, hny x⟩).trans ((closure_le _).2 (by rintro _ ⟨x, rfl⟩; exact hy x))
