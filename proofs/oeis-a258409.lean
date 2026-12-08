import OMAStatements.S_oeis_a258409
open Finset
open OMA.S_oeis_a258409
-- Problem: A258409, both conjectures (primes and consecutive divisors).
-- Credit: @bnb9001 (original proof); golfed.
theorem OMA.solution : type_of% @OMA.S_oeis_a258409.main := fun n hn => by
  have h0 : n ≠ 0 := by omega
  have m : ∀ d, d ∣ n → d ≡ 1 [MOD gcdPrimes n] := fun d => by
    induction d using Nat.recOnMul with
    | zero => exact fun h => absurd (Nat.eq_zero_of_zero_dvd h) h0
    | one => exact fun _ => rfl
    | prime p hp => exact fun h => ((Nat.modEq_iff_dvd' hp.one_le).2 (gcd_dvd (Nat.mem_primeFactors.2 ⟨hp, h, h0⟩) : gcdPrimes n ∣ p - 1)).symm
    | mul x y ihx ihy => exact fun h => by simpa using (ihx (dvd_of_mul_right_dvd h)).mul (ihy (dvd_of_mul_left_dvd h))
  refine ⟨Nat.dvd_antisymm (dvd_gcd fun p hp => gcd_dvd (Nat.mem_divisors.2 ⟨Nat.dvd_of_mem_primeFactors hp, h0⟩))
    (dvd_gcd fun d hd => (Nat.modEq_iff_dvd' (Nat.pos_of_mem_divisors hd)).1 (m d (Nat.dvd_of_mem_divisors hd)).symm),
    Nat.dvd_antisymm (dvd_gcd fun p hp => ?_) (dvd_gcd fun d => ?_)⟩
  · simp only [consecutiveDivisors, mem_filter, mem_product] at hp
    obtain ⟨⟨h1, h2⟩, -, -⟩ := hp
    have := Nat.pos_of_mem_divisors h1
    rw [show p.2 - p.1 = (p.2 - 1) - (p.1 - 1) by omega]
    exact Nat.dvd_sub (gcd_dvd h2) (gcd_dvd h1)
  · induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro hd
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_mem_divisors hd) with rfl | h
    · simp
    have hne : (n.divisors.filter (· < d)).Nonempty := ⟨1, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨one_dvd n, h0⟩, h⟩⟩
    set c := (n.divisors.filter (· < d)).max' hne
    obtain ⟨hcd, hclt⟩ : c ∈ n.divisors ∧ c < d := mem_filter.1 (max'_mem _ hne)
    have := Nat.pos_of_mem_divisors hcd
    rw [show d - 1 = (d - c) + (c - 1) by omega]
    have : (c, d) ∈ consecutiveDivisors n := by
      simp only [consecutiveDivisors, mem_filter, mem_product]
      exact ⟨⟨hcd, hd⟩, hclt, fun x hx ⟨_, hxd⟩ => by have : x ≤ c := le_max' _ x (mem_filter.2 ⟨hx, hxd⟩); omega⟩
    exact dvd_add (gcd_dvd this) (ih c hclt hcd)
