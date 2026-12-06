import OMAStatements.S_arxiv_2107_14284
import Mathlib
open Multiset Nat

open OMA.S_arxiv_2107_14284

noncomputable def x1 (i : ℕ+) : Nat.Primes := ⟨nth Nat.Prime ((i : ℕ) - 1), prime_nth_prime _⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_14284.main := by
  have hf : supernorm = PrimeMultiset.prod ∘ map x1 := by
    funext l
    show (l.map ithPrime).prod = (PrimeMultiset.toPNatMultiset (l.map x1)).prod
    unfold PrimeMultiset.toPNatMultiset
    rw [map_map]
    rfl
  have hb : x1.Bijective := ⟨fun a b h => PNat.eq (by
      have := nth_injective infinite_setOfPred_prime (congrArg Subtype.val h)
      have := a.pos; have := b.pos; omega),
    fun p => ⟨⟨count Nat.Prime p + 1, by omega⟩, Subtype.ext (by
      simp only [x1, PNat.mk_coe, add_sub_cancel]; exact nth_count p.2)⟩⟩
  refine ⟨?_, by simp [supernorm], fun a b => by simp [supernorm, prod_add]⟩
  rw [hf]
  exact PNat.factorMultisetEquiv.symm.bijective.comp
    ⟨map_injective hb.1, map_surjective_of_surjective hb.2⟩
