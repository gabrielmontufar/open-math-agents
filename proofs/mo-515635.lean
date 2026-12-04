import OMAStatements.S_mo_515635
import Mathlib
open OMA.S_mo_515635
theorem persist {A : Type*} (F : A → A) (x : A) (n : ℕ) (h : F (F^[n] x) = F^[n] x) (k : ℕ) : F^[n+k] x = F^[n] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, h]
theorem OMA.solution : type_of% @OMA.S_mo_515635.main := by
  refine ⟨fun L P M _ φ => ⟨fun h => ⟨(⟨_, h⟩ : State P M →o State P M).lfp, OrderHom.map_lfp ⟨_, h⟩, fun _ => OrderHom.lfp_le ⟨_, h⟩⟩, fun n hn => ?_, fun h => dif_neg h⟩,
    fun M E => ⟨funext fun x => funext fun z => propext ⟨fun h => h.elim .single fun ⟨y, h, e⟩ => h.tail e, fun h => by cases h with | single e => exact .inl e | tail h e => exact .inr ⟨_, h, e⟩⟩,
      fun s hs x z h => by induction h with | single e => exact hs _ _ (.inl e) | tail _ e ih => exact hs _ _ (.inr ⟨_, ih, e⟩)⟩, fun A step => ?_⟩
  · unfold partialFP; split
    next h => exact (persist _ ⊥ h.choose h.choose_spec n).symm.trans (by rw [Nat.add_comm]; exact persist _ ⊥ n hn h.choose)
    next h => exact (h ⟨n, hn⟩).elim
  let s (n : ℕ) : A := Nat.strongRecOn n fun k r => step k fun i => r i i.2
  have e n : s n = step n fun i => s i := Nat.strongRecOn_eq (motive := fun _ => A) _ n
  exact ⟨s, e, fun t ht => funext fun n => by induction n using Nat.strong_induction_on with | h n ih => rw [ht n, e n]; congr 1; exact funext fun i => ih i i.2⟩
