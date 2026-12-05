import OMAStatements.S_mo_485994
import Mathlib
open OMA.S_mo_485994
theorem OMA.solution : type_of% @OMA.S_mo_485994.main := fun H J p q hq f g hg gr k V W => by
  have L : lower H k ≤ (lower J k).comap f := Algebra.adjoin_le fun x ⟨i, hi, hx⟩ => Algebra.subset_adjoin ⟨i, hi, hg i ⟨x, hx⟩ ▸ (g i ⟨x, hx⟩).2⟩
  have c x : (W.proj.comp ((g k).comp V.gen.subtype)) (V.proj x) = W.proj (g k x) := by
    have := (W.kerLower (g k (V.proj x - x))).2 (by rw [hg]; exact L ((V.kerLower _).1 (by rw [map_sub, V.fixGen, sub_self])))
    simpa [sub_eq_zero] using this
  refine ⟨_, c, fun s => ?_⟩
  have gs i : Function.Surjective (g i) := fun y => let ⟨x, hx⟩ := s y; ⟨p i x, (gr i x).trans (hx ▸ hq i y)⟩
  refine ⟨?_, fun y => let ⟨x, hx⟩ := gs k y; ⟨V.proj x, (c x).trans (hx ▸ W.fixGen y)⟩⟩
  rw [stage, stage, AlgHom.map_adjoin]
  apply le_antisymm <;> apply Algebra.adjoin_le
  · rintro _ ⟨x, ⟨i, hi, hx⟩, rfl⟩; exact Algebra.subset_adjoin ⟨i, hi, hg i ⟨x, hx⟩ ▸ (g i ⟨x, hx⟩).2⟩
  · rintro y ⟨i, hi, hy⟩; obtain ⟨x, hx⟩ := gs i ⟨y, hy⟩; exact Algebra.subset_adjoin ⟨x, ⟨i, hi, x.2⟩, (hg i x).symm.trans (congrArg Subtype.val hx)⟩
