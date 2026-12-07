import OMAStatements.S_mo_279996
open Finset

open OMA.S_mo_279996

private theorem pick {n : ℕ} {w f : Fin n → ℝ} (hw : simplex w) {t : ℝ}
    (h : ∑ i, w i * f i ≤ t) : ∃ i, f i ≤ t := by
  by_contra! hf
  obtain ⟨hw, hs⟩ := hw
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra! hh
    linarith [sum_nonpos (s := univ) fun i _ => hh i]
  have hlt : ∑ i, w i * t < ∑ i, w i * f i :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).le (hw i))
      ⟨k, mem_univ k, mul_lt_mul_of_pos_left (hf k) hk⟩
  rw [← sum_mul, hs, one_mul] at hlt
  linarith

private theorem sx {n : ℕ} (i : Fin n) : simplex (Pi.single i (1 : ℝ)) :=
  ⟨fun k => (by simp [Pi.single_apply]; split <;> norm_num), by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_279996.main := by
  intro m n c d E t
  constructor
  · rintro ⟨x, y, hx, hy, hl⟩
    have hr (i : Fin m) : ∑ j, y j * (c i + d j + E i j) = c i + (∑ j, d j * y j) + ∑ j, y j * E i j := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hy.2, one_mul]
      congr 2
      exact sum_congr rfl fun _ _ => by ring
    have hs : ∑ i, x i * (∑ j, y j * (c i + d j + E i j)) = cost c d E x y := by
      simp_rw [hr, mul_add, sum_add_distrib, ← sum_mul, hx.2, one_mul]
      unfold cost
      congr 2
      · exact sum_congr rfl fun _ _ => by ring
      · funext i
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    obtain ⟨i, hi⟩ := pick hx (hs.trans_le hl)
    obtain ⟨j, hj⟩ := pick hy hi
    exact ⟨i, j, hj⟩
  · rintro ⟨i, j, h⟩
    refine ⟨_, _, sx i, sx j, ?_⟩
    simpa [cost, Pi.single_apply, mul_ite, ite_mul] using h
