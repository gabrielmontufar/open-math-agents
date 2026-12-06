import OMAStatements.S_arxiv_2111_07791
import Mathlib
open Real

-- Lemma 5 of arXiv:2111.07791. If a < e we are done. Otherwise L = log a is at least 1, and
-- y = a / L satisfies log y = L - log L, which is at least L / 2 because log L is at most L / 2.
-- So a = y L is at most 2 y log y, which is less than 2 x log x since 0 < y < x.

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07791.main := by
  intro x a h
  by_cases hae : a < exp 1
  · exact lt_max_of_lt_left hae
  · apply lt_max_of_lt_right
    rw [not_lt] at hae
    have ha : 0 < a := lt_of_lt_of_le (exp_pos 1) hae
    have hL : 1 ≤ log a := (le_log_iff_exp_le ha).mpr hae
    have hL0 : 0 < log a := by linarith
    have h1 : log (log a / 2) ≤ log a / 2 - 1 :=
      log_le_sub_one_of_pos (by linarith)
    have h2 : log (log a / 2) = log (log a) - log 2 :=
      log_div hL0.ne' (by norm_num)
    have h3 : log 2 < 1 := by
      have := log_two_lt_d9
      linarith
    have hy : 0 < a / log a := div_pos ha hL0
    have hly : log (a / log a) = log a - log (log a) :=
      log_div ha.ne' hL0.ne'
    have hlx : log (a / log a) < log x := log_lt_log hy h
    have hlx0 : 0 < log x := by linarith
    have hx : 0 < x := lt_trans hy h
    have h4 : a / log a * log a < x * log a :=
      mul_lt_mul_of_pos_right h hL0
    have h5 : x * log a < x * (2 * log x) :=
      mul_lt_mul_of_pos_left (by linarith) hx
    have ha_eq : a / log a * log a = a := div_mul_cancel₀ a hL0.ne'
    linarith
