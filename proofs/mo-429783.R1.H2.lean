import OMAReductions.R_mo_429783_R1
open Finset Nat

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_mo_429783_R1.H2`.

For every natural number `x`, `S x` equals the sum of primes `p ≤ x.sqrt`, so `S x` depends only
on `x.sqrt`. Hence the image of `primeCounting` on `{x ∈ Icc 1 n | S x = x.primeCounting}`
is contained in the image of `range (n.sqrt + 1)`, which has cardinality at most
`n.sqrt + 1`.
-/

theorem OMA.solution : OMA.R_mo_429783_R1.H2 := by
  intro n
  let T : ℕ → ℕ := fun m => ∑ p ∈ (range (m + 1)).filter Nat.Prime, p
  have hST : ∀ x : ℕ, OMA.S_mo_429783.S x = T x.sqrt := by
    intro x
    unfold OMA.S_mo_429783.S
    dsimp only [T]
    congr 1
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hp, hle⟩
      have hsq : p ≤ x.sqrt := le_sqrt'.mpr hle
      exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩
      have hle : p ^ 2 ≤ x := le_sqrt'.mp (by omega)
      exact ⟨by nlinarith [hp.one_lt], hp, hle⟩
  have hsub :
      (((Finset.Icc 1 n).filter fun x => OMA.S_mo_429783.S x = x.primeCounting).image
        primeCounting) ⊆ (range (n.sqrt + 1)).image T := by
    intro k hk
    rcases mem_image.mp hk with ⟨x, hx, rfl⟩
    rcases mem_filter.mp hx with ⟨hxIcc, hSeq⟩
    have hsq : x.sqrt ≤ n.sqrt := sqrt_le_sqrt (mem_Icc.mp hxIcc).2
    exact mem_image.mpr ⟨x.sqrt, mem_range.mpr (by omega), by rw [← hST x, hSeq]⟩
  calc (((Finset.Icc 1 n).filter fun x => OMA.S_mo_429783.S x = x.primeCounting).image
          primeCounting).card
      ≤ ((range (n.sqrt + 1)).image T).card := card_le_card hsub
    _ ≤ (range (n.sqrt + 1)).card := card_image_le
    _ = n.sqrt + 1 := card_range _
