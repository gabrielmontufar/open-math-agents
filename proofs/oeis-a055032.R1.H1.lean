import OMAReductions.R_oeis_a055032_R1
open ZMod Finset Nat

/-!
Fermat's little theorem: for a prime `p` and `1 ≤ m ≤ p - 1`, `m^(p-1) ≡ 1 (mod p)`.  Summing over
the `p - 1` values of `m`, `∑ m^(p-1) + 1 ≡ (p - 1) + 1 = p ≡ 0 (mod p)`.
-/

theorem OMA.solution : OMA.R_oeis_a055032_R1.H1 := by
  intro p hp
  have := Fact.mk hp
  rw [← natCast_eq_zero_iff]
  push_cast
  have hterm : ∀ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p)) ^ (p - 1) = 1 := by
    intro m hm
    rw [mem_Icc] at hm
    apply pow_card_sub_one_eq_one
    intro h0
    rw [natCast_eq_zero_iff] at h0
    have := le_of_dvd (by omega) h0
    omega
  rw [sum_congr rfl hterm, sum_const, card_Icc]
  have hp1 : 1 ≤ p := hp.one_lt.le
  simp only [nsmul_eq_mul, mul_one]
  have : ((p - 1 + 1 - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by simp [*]
  rw [this, natCast_self]
