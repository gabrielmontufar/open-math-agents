import OMAReductions.R_oeis_a084673_R1
import Mathlib
open List

-- Step oeis-a084673.R1.H1: hypothesis H1 of reduction oeis-a084673.R1
-- Credit: @ehsanmok

namespace OMA.A084673H1Aux

theorem rep_ofDigits_mul (m : ℕ) :
    9 * Nat.ofDigits 10 (replicate m 1) + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    ring

theorem repunit_eq (m : ℕ) :
    OMA.S_oeis_a084673.repunit m = Nat.ofDigits 10 (replicate m 1) := by
  unfold OMA.S_oeis_a084673.repunit
  rw [← rep_ofDigits_mul m, Nat.add_sub_cancel]
  omega

theorem rep_add (b k : ℕ) :
    Nat.ofDigits 10 (replicate (b + k) 1) =
      Nat.ofDigits 10 (replicate b 1) + 10 ^ b * Nat.ofDigits 10 (replicate k 1) := by
  rw [replicate_add, Nat.ofDigits_append, length_replicate]

theorem digits_shape (b j c : ℕ) (hc : c < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (replicate b 1 ++ c :: replicate (j + 1) 1)) =
      replicate b 1 ++ c :: replicate (j + 1) 1 := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl
    simp only [mem_append, mem_cons, mem_replicate] at hl
    omega
  · intro h
    simp

theorem count_shape (b j c : ℕ) (hc : c ≠ 1) :
    (replicate b 1 ++ c :: replicate (j + 1) 1).count 1 = b + (j + 1) := by
  rw [count_append, count_cons, count_replicate_self, count_replicate_self]
  simp [hc]

end OMA.A084673H1Aux

open OMA.A084673H1Aux in
theorem OMA.solution : OMA.R_oeis_a084673_R1.H1 := by
  intro n hn p _ hp
  refine ⟨1, by norm_num, ?_⟩
  have hR : ∀ b, b ≤ n → OMA.S_oeis_a084673.repunit (n + 1) =
      Nat.ofDigits 10 (replicate b 1) +
        10 ^ b * (1 + 10 * Nat.ofDigits 10 (replicate (n - b) 1)) := by
    intro b hb
    rw [repunit_eq, show n + 1 = b + (n - b + 1) by omega, rep_add, replicate_succ,
      Nat.ofDigits_cons]
  rcases hp with ⟨b, hb1, hbn, rfl⟩ | ⟨a, b, ha1, ha8, hbn, rfl⟩
  · rcases Nat.lt_or_ge b n with hlt | hge
    · obtain ⟨j, hj⟩ : ∃ j, n - b = j + 1 := ⟨n - b - 1, by omega⟩
      have hval : OMA.S_oeis_a084673.repunit (n + 1) - 10 ^ b =
          Nat.ofDigits 10 (replicate b 1 ++ 0 :: replicate (j + 1) 1) := by
        rw [hR b hbn, hj, Nat.ofDigits_append, Nat.ofDigits_cons, length_replicate]
        rw [mul_add, mul_one, zero_add]
        omega
      rw [hval, digits_shape b j 0 (by norm_num), count_shape b j 0 (by norm_num)]
      omega
    · have hb : b = n := by omega
      subst hb
      have hval : OMA.S_oeis_a084673.repunit (b + 1) - 10 ^ b =
          Nat.ofDigits 10 (replicate b 1) := by
        rw [repunit_eq, rep_add b 1]
        simp
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      rw [hval, Nat.digits_ofDigits 10 (by norm_num)]
      · simp
      · intro l hl
        simp only [mem_replicate] at hl
        omega
      · intro h
        simp
  · obtain ⟨j, hj⟩ : ∃ j, n - b + 1 = j + 1 := ⟨n - b, rfl⟩
    have hval : OMA.S_oeis_a084673.repunit (n + 1) + a * 10 ^ b =
        Nat.ofDigits 10 (replicate b 1 ++ (1 + a) :: replicate (n - b) 1) := by
      rw [hR b hbn, Nat.ofDigits_append, Nat.ofDigits_cons, length_replicate]
      ring
    rcases Nat.lt_or_ge b n with hlt | hge
    · obtain ⟨j, hj⟩ : ∃ j, n - b = j + 1 := ⟨n - b - 1, by omega⟩
      rw [hval, hj, digits_shape b j (1 + a) (by omega), count_shape b j (1 + a) (by omega)]
      omega
    · have hb : b = n := by omega
      subst hb
      rw [hval, Nat.sub_self, replicate_zero, Nat.digits_ofDigits 10 (by norm_num)]
      · rw [count_append, count_replicate_self, count_singleton]
        simp
        omega
      · intro l hl
        simp at hl
        omega
      · intro h
        simp
