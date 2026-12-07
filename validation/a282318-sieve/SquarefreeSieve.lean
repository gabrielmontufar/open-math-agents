import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace A282318SquarefreeSieve

open scoped BigOperators

/-- Prime squares that can divide a positive complement below n. -/
def squareObstructions (n : ℕ) : Finset ℕ :=
  (Finset.range (n.sqrt + 1)).filter Nat.Prime

/-- A strict bound on excluded weight leaves a prime with a composite squarefree complement. -/
theorem representation_of_weight (n l : ℕ) (hl : l.Prime)
    (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (candidate : ∀ p ∈ P, p.Prime ∧ p < n ∧ l ∣ n - p ∧ n - p ≠ l)
    (hweight :
      (∑ q ∈ squareObstructions n, ∑ p ∈ P.filter (fun p => q * q ∣ n - p), w p) <
        ∑ p ∈ P, w p) :
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬ m.Prime ∧ n = p + m := by
  classical
  by_contra hnone
  have hrow (p : ℕ) (hp : p ∈ P) :
      w p ≤ ∑ q ∈ squareObstructions n, if q * q ∣ n - p then w p else 0 := by
    obtain ⟨hpp, hpn, hdiv, hne⟩ := candidate p hp
    have hcomp : ¬ (n - p).Prime := by
      intro hm
      rcases hm.eq_one_or_self_of_dvd l hdiv with h | h
      · exact hl.ne_one h
      · exact hne h.symm
    have hsf : ¬ Squarefree (n - p) := by
      intro hs
      exact hnone ⟨p, n - p, hpp, hs, hcomp, by omega⟩
    obtain ⟨q, hqp, hqdiv⟩ : ∃ q : ℕ, q.Prime ∧ q * q ∣ n - p := by
      by_contra h
      exact hsf (Nat.squarefree_iff_prime_squarefree.mpr fun q hq hqd =>
        h ⟨q, hq, hqd⟩)
    have hsq : q * q ≤ n := (Nat.le_of_dvd (Nat.sub_pos_of_lt hpn) hqdiv).trans (Nat.sub_le n p)
    have hqmem : q ∈ squareObstructions n := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq)), hqp⟩
    have hlower : (if q * q ∣ n - p then w p else 0) ≤
        ∑ j ∈ squareObstructions n, if j * j ∣ n - p then w p else 0 := by
      apply Finset.single_le_sum _ hqmem
      intro j _
      split
      · exact hw p hp
      · exact le_rfl
    simpa only [if_pos hqdiv] using hlower
  have hcover :
      (∑ p ∈ P, w p) ≤ ∑ q ∈ squareObstructions n,
        ∑ p ∈ P.filter (fun p => q * q ∣ n - p), w p := by
    calc
      (∑ p ∈ P, w p) ≤ ∑ p ∈ P, ∑ q ∈ squareObstructions n,
          if q * q ∣ n - p then w p else 0 :=
        Finset.sum_le_sum hrow
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
  exact (not_lt_of_ge hcover) hweight

private def reciprocalSum31 : ℚ :=
  1/6 + 1/20 + 1/42 + 1/110 + 1/156 + 1/272 + 1/342 + 1/506 + 1/812 + 1/930

theorem small_even_margin :
    reciprocalSum31 + 1/6 + (96/23 : ℚ) * (4/840 + 7/160) +
      20/(3*31) + 24/315 + 96*24/10^5 + 4*96*24/10^10 < 1 - 96/(840*23) := by
  norm_num [reciprocalSum31]

theorem large_even_margin :
    (8/3 : ℚ) * (reciprocalSum31 + 1/31 + 1/101) +
      83/999 + 2*83^2/2^41 + 8*83^2/2^83 < 1 - 1/80 := by
  norm_num [reciprocalSum31]

theorem odd_margin :
    (1/2 : ℚ) + reciprocalSum31 + 1/31 + 25/(160*23) +
      40/(9*97) + 24/315 + 24/10^5 + 4*24/10^10 < 1 - 1/23 - 24/10^10 := by
  norm_num [reciprocalSum31]

end A282318SquarefreeSieve

#print axioms A282318SquarefreeSieve.representation_of_weight
#print axioms A282318SquarefreeSieve.small_even_margin
#print axioms A282318SquarefreeSieve.large_even_margin
#print axioms A282318SquarefreeSieve.odd_margin
