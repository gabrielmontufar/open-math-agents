import OMAStatements.S_mo_84505
open Real

open OMA.S_mo_84505

theorem OMA.solution : type_of% @OMA.S_mo_84505.main := by
  rintro n k a b c d ⟨A0, hA0⟩
  refine ⟨A0, hA0, fun B hB => ⟨⟨⟨fun t i j =>
    -exp ((1 - (t : ℝ)) * log (-A0 i j) + (t : ℝ) * log (-B i j)), ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fun_prop
  · ext i j
    change -exp ((1 - (0 : ℝ)) * log (-A0 i j) + (0 : ℝ) * log (-B i j)) = A0 i j
    simp only [sub_zero, one_mul, zero_mul, add_zero, exp_log (neg_pos.mpr (hA0.1 i j)), neg_neg]
  · ext i j
    change -exp ((1 - (1 : ℝ)) * log (-A0 i j) + (1 : ℝ) * log (-B i j)) = B i j
    simp only [sub_self, zero_mul, one_mul, zero_add, exp_log (neg_pos.mpr (hB.1 i j)), neg_neg]
  · intro t
    refine ⟨fun i j => neg_lt_zero.mpr (exp_pos _), fun s => ?_⟩
    change (-exp _) * (-exp _) < (-exp _) * (-exp _)
    simp only [neg_mul_neg, ← exp_add]
    apply exp_lt_exp.mpr
    have hlog : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, X ∈ region a b c d →
        log (-X (a s) (c s)) + log (-X (b s) (d s)) <
        log (-X (a s) (d s)) + log (-X (b s) (c s)) := fun {X} hX => by
      rw [← log_mul (ne_of_gt (neg_pos.mpr (hX.1 _ _))) (ne_of_gt (neg_pos.mpr (hX.1 _ _))),
          ← log_mul (ne_of_gt (neg_pos.mpr (hX.1 _ _))) (ne_of_gt (neg_pos.mpr (hX.1 _ _)))]
      exact log_lt_log (mul_pos (neg_pos.mpr (hX.1 _ _)) (neg_pos.mpr (hX.1 _ _)))
        (by simpa [neg_mul_neg] using hX.2 s)
    have h1 := hlog hA0; have h2 := hlog hB
    have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.mpr t.2.2
    rcases eq_or_lt_of_le ht0 with h0 | ht0'
    · rw [← h0]; linarith
    · nlinarith
