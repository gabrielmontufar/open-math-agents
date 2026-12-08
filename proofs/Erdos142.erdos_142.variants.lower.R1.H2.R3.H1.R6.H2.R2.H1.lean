import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2
import Mathlib
open Finset

/-!
# A popular first difference by Cauchy–Schwarz

Step H1 of reduction R1.H2.R3.H1.R6.H2.R2 of Erdős 142 (reduction by @drdedge): if every d in W
is a difference of at least D pairs of S, then some d₁ in W has
|W| D^2 ≤ |S| Σ_{d₂ ∈ W} #{x ∈ S : x + d₁ ∈ S and x + d₂ ∈ S}. A Cauchy–Schwarz argument.

Proof. Let f(x) = #{d ∈ W : x + d ∈ S}. Then Σ_{x ∈ S} f(x) = Σ_{d ∈ W} #{x ∈ S : x + d ∈ S}
≥ |W| D and Σ_{x ∈ S} f(x)^2 = Σ_{d₁, d₂ ∈ W} #{x ∈ S : x + d₁, x + d₂ ∈ S}. By
Cauchy–Schwarz (|W| D)^2 ≤ |S| Σ_x f(x)^2, so the average over d₁ of
|S| Σ_{d₂} #{x : x + d₁, x + d₂ ∈ S} is at least |W| D^2.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2.H1 := by
  intro S W D hS hW hD
  classical
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun x => (W.filter (fun d => x + d ∈ S)).card :=
    ⟨_, rfl⟩
  have h1 : ∑ x ∈ S, f x = ∑ d ∈ W, (S.filter (fun x => x + d ∈ S)).card := by
    rw [hf]
    simp only [card_filter]
    exact sum_comm
  have h1' : W.card * D ≤ ∑ x ∈ S, f x := by
    rw [h1]
    calc W.card * D = ∑ _d ∈ W, D := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hD
  have h2 : ∑ x ∈ S, f x ^ 2
      = ∑ d₁ ∈ W, ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card := by
    rw [hf]
    simp only [card_filter, pow_two, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun d₁ _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun d₂ _ => ?_)
    refine sum_congr rfl (fun x _ => ?_)
    by_cases a : x + d₁ ∈ S <;> by_cases b : x + d₂ ∈ S <;> simp [a, b]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
  by_contra hcon
  push Not at hcon
  have hlt : ∑ d₁ ∈ W, S.card * ∑ d₂ ∈ W,
      (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card < ∑ _d₁ ∈ W, W.card * D ^ 2 :=
    sum_lt_sum_of_nonempty hW hcon
  rw [← mul_sum, ← h2, sum_const, smul_eq_mul] at hlt
  have h3 : (W.card * D) ^ 2 ≤ (∑ x ∈ S, f x) ^ 2 := Nat.pow_le_pow_left h1' 2
  have h4 : (W.card * D) ^ 2 = W.card * (W.card * D ^ 2) := by ring
  have hcs' : (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, f x ^ 2 := by exact_mod_cast hcs
  have hfin : (W.card * D) ^ 2 < W.card * (W.card * D ^ 2) :=
    lt_of_le_of_lt (h3.trans hcs') hlt
  rw [h4] at hfin
  exact lt_irrefl _ hfin
