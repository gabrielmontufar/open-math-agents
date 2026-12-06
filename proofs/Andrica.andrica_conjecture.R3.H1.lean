import OMAReductions.R_Andrica_andrica_conjecture_R3
open Real Nat

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro h n
  have hmono : n.nth Nat.Prime < (n + 1).nth Nat.Prime :=
    nth_strictMono infinite_setOf_prime (lt_succ_self n)
  set p := n.nth Nat.Prime
  set q := (n + 1).nth Nat.Prime
  set g := q - p - 1
  have hq : q = p + 1 + g := by omega
  have hg2 : g ^ 2 < 4 * p := h n
  have hg2R : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast hg2
  have hsq : √ (p : ℝ) ^ 2 = (p : ℝ) := sq_sqrt (cast_nonneg p)
  have hsqrt_nn : 0 ≤ √ (p : ℝ) := sqrt_nonneg _
  have hg_lt : (g : ℝ) < 2 * √ (p : ℝ) := by
    by_contra hge
    push_neg at hge
    have : (2 * √ (p : ℝ)) ^ 2 ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hqR : (q : ℝ) = (p : ℝ) + 1 + (g : ℝ) := by exact_mod_cast hq
  have hq_lt : (q : ℝ) < (√ (p : ℝ) + 1) ^ 2 := by nlinarith
  have hsqrt_q : √ (q : ℝ) < √ (p : ℝ) + 1 := by
    rw [sqrt_lt' (by positivity)]
    exact hq_lt
  linarith
