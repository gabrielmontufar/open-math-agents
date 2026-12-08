import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1
import Mathlib
open Finset

-- Step Erdos12.erdos_12.parts.iii.R1.H1: hypothesis H1 of reduction Erdos12.erdos_12.parts.iii.R1
-- Credit: @ehsanmok

open scoped Classical

theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1.H1 := by
  intro A hA
  set c : ℕ → ℝ := fun k =>
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ) with hc
  rw [show (fun n : A => (1 / (n : ℝ))) = (fun n : ℕ => 1 / (n : ℝ)) ∘ Subtype.val from rfl, summable_subtype_iff_indicator]
  set g : ℕ → ℝ := A.indicator (fun n => 1 / (n : ℝ)) with hg
  have g_nn : ∀ n, 0 ≤ g n := by
    intro n
    simp only [hg, Set.indicator_apply]
    split_ifs <;> positivity
  have c_nn : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; positivity
  have key : ∀ K, ∑ n ∈ range (2 ^ K), g n ≤ ∑ k ∈ range K, c k := by
    intro K
    induction K with
    | zero => simp [hg, Set.indicator_apply]
    | succ K ih =>
      rw [← sum_range_add_sum_Ico g (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)),
        sum_range_succ]
      gcongr
      have : ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), g n
          = ∑ n ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (· ∈ A), 1 / (n : ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n _
        simp [hg, Set.indicator_apply]
      rw [this]
      have hb : ∀ n ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (· ∈ A), 1 / (n : ℝ) ≤ 1 / (2 ^ K : ℝ) := by
        intro n hn
        simp only [mem_filter, mem_Ico] at hn
        have h1 : (2 ^ K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
        exact one_div_le_one_div_of_le (by positivity) h1
      calc ∑ n ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (· ∈ A), 1 / (n : ℝ)
          ≤ ∑ n ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (· ∈ A), 1 / (2 ^ K : ℝ) :=
            sum_le_sum hb
        _ = c K := by simp [hc, div_eq_mul_inv]
  apply summable_of_sum_range_le g_nn (c := ∑' k, c k)
  intro N
  calc ∑ n ∈ range N, g n ≤ ∑ n ∈ range (2 ^ N), g n :=
        sum_le_sum_of_subset_of_nonneg
          (range_subset_range.mpr (Nat.lt_two_pow_self).le) (fun i _ _ => g_nn i)
    _ ≤ ∑ k ∈ range N, c k := key N
    _ ≤ ∑' k, c k := hA.sum_le_tsum _ (fun k _ => c_nn k)
