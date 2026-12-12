import OMAReductions.R_oeis_a087791_R1
open Real Nat

namespace A5A087791

open Filter Asymptotics

lemma sq_bound (C s t : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s) (ht : 1 ≤ t)
    (h : s ^ 2 ≤ 2 * t ^ 2 + 2 * C * s) : s ≤ (2 * C + 2) * t := by
  by_contra hlt
  push_neg at hlt
  have ht0 : 0 < t := by linarith
  have hs' : 0 < s := lt_of_le_of_lt (by positivity) hlt
  have h1 : (2 * C + 2) * t * s < s * s := mul_lt_mul_of_pos_right hlt hs'
  have h2 : (2 * C + 2) * t * t < s * t := mul_lt_mul_of_pos_right hlt ht0
  have h3 : C * s * 1 ≤ C * s * t := mul_le_mul_of_nonneg_left ht (by positivity)
  have h4 : 0 ≤ C * t * t := by positivity
  nlinarith

theorem key (Q : ℕ → Prop) [DecidablePred Q]
    (h : (fun N : ℕ => ((count Q N : ℝ) - (N : ℝ) / 2)) =O[atTop]
      (fun N : ℕ => √ (N : ℝ))) :
    (fun n : ℕ => ((nth Q n : ℝ) - 2 * (n : ℝ))) =O[atTop]
      (fun n : ℕ => √ (n : ℝ)) := by
  obtain ⟨C, hC, hCw⟩ := h.exists_pos
  have hb := hCw.bound
  rw [Filter.eventually_atTop] at hb
  obtain ⟨N0, hN0⟩ := hb
  have hN0' : ∀ N : ℕ, N0 ≤ N →
      |(count Q N : ℝ) - (N : ℝ) / 2| ≤ C * √ (N : ℝ) := by
    intro N hN
    have := hN0 N hN
    rwa [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] at this
  have hinf : (Set.ofPred Q).Infinite := by
    intro hfin
    have hK0 : (0 : ℝ) ≤ (hfin.toFinset.card : ℝ) := cast_nonneg _
    have hN00 : (0 : ℝ) ≤ (N0 : ℝ) := cast_nonneg _
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * C + 2 * (hfin.toFinset.card : ℝ) + 2 + N0)
    have hM1 : (1 : ℝ) ≤ M := by linarith
    have hMN : N0 ≤ M ^ 2 := by
      have h1 : (N0 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      exact_mod_cast h1
    have hc := hN0' (M ^ 2) hMN
    have hcK : count Q (M ^ 2) ≤ hfin.toFinset.card := count_le_card hfin _
    have hcK' : (count Q (M ^ 2) : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
      exact_mod_cast hcK
    rw [cast_pow, sqrt_sq (cast_nonneg M)] at hc
    have hc2 := (abs_le.mp hc).1
    nlinarith
  refine Asymptotics.IsBigO.of_bound (2 * C * (2 * C + 2)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hle : n ≤ nth Q n := (nth_strictMono hinf).id_le n
  have hcount : count Q (nth Q n) = n := count_nth_of_infinite hinf n
  have hb := hN0' (nth Q n) (hn0.trans hle)
  rw [hcount] at hb
  have hs0 : 0 ≤ √ (nth Q n : ℝ) := sqrt_nonneg _
  have hss : √ (nth Q n : ℝ) ^ 2 = (nth Q n : ℝ) :=
    sq_sqrt (cast_nonneg _)
  have htt : √ (n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt (cast_nonneg _)
  have ht1 : 1 ≤ √ (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc (1 : ℝ) = √ 1 := sqrt_one.symm
      _ ≤ √ n := sqrt_le_sqrt this
  have hab := abs_le.mp hb
  have hst : √ (nth Q n : ℝ) ≤ (2 * C + 2) * √ (n : ℝ) :=
    sq_bound C _ _ hC.le hs0 ht1 (by rw [hss, htt]; linarith [hab.1])
  have hmul := mul_le_mul_of_nonneg_left hst hC.le
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  rw [abs_le]
  constructor <;> nlinarith [hab.1, hab.2]

end A5A087791

theorem OMA.solution : OMA.R_oeis_a087791_R1.H2 := by
  intro Q _ h
  exact A5A087791.key Q h
