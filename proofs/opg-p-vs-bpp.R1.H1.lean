import OMAReductions.R_opg_p_vs_bpp_R1
open Finset Nat

open Computability

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1.H1 := by
  intro hcore L ⟨p, V, hV, hgap⟩
  have hsum : ∀ x : ℕ,
      ((range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (pair x r) = true).card +
      ((range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (pair x r) = false).card =
      2 ^ p.eval (encodeNat x).length := by
    intro x
    have hneg :
        (range (2 ^ p.eval (encodeNat x).length)).filter (fun r => V (pair x r) = false) =
        (range (2 ^ p.eval (encodeNat x).length)).filter (fun r => ¬ V (pair x r) = true) := by
      congr 1; ext r; cases V (pair x r) <;> simp
    rw [hneg]
    have hdisj : Disjoint ((range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (pair x r) = true)
        ((range (2 ^ p.eval (encodeNat x).length)).filter fun r => ¬ V (pair x r) = true) :=
      disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← card_union_of_disjoint hdisj, filter_union_filter_not_eq, card_range]
  have hprom : ∀ x : ℕ,
      let m := p.eval (encodeNat x).length
      let c := ((range (2 ^ m)).filter fun r => V (pair x r) = true).card
      3 * c ≤ 2 ^ m ∨ 2 * 2 ^ m ≤ 3 * c := by
    intro x
    dsimp only
    have hs := hsum x
    have hg := hgap x
    cases hLx : L x
    · rw [hLx] at hg
      left; omega
    · rw [hLx] at hg
      right; omega
  have heq : L = (fun x : ℕ =>
      decide (2 ^ p.eval (encodeNat x).length <
        2 * ((range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (pair x r) = true).card)) := by
    funext x
    have hs := hsum x
    have hg := hgap x
    have hpos : 0 < 2 ^ p.eval (encodeNat x).length := pow_pos (by decide) _
    cases hLx : L x
    · rw [hLx] at hg
      symm
      exact decide_eq_false (by omega)
    · rw [hLx] at hg
      symm
      exact decide_eq_true (by omega)
  rw [heq]
  exact hcore p V hV hprom
