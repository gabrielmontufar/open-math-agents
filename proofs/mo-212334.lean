import OMAStatements.S_mo_212334
import Mathlib
open OMA.S_mo_212334
theorem OMA.solution : type_of% @OMA.S_mo_212334.main := by
  intro P Q C I V _ _ _ _ _ _ _ π pts v r Z Line H K Kpull E hr hpts hzero hpos hex hline hK
  have hc c : v c ∈ closure (effectiveCone v) := subset_closure ⟨1, fun _ => c, fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hs : ∀ x ∈ closure (effectiveCone v), 0 ≤ H x := closure_minimal (t := {x | 0 ≤ H x}) (by
    rintro x ⟨n, c, a, ha, rfl⟩
    simp only [Set.mem_ofPred_eq, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (ha j) ?_
    by_cases h : ∃ q, ∀ p ∈ pts (c j), π p = q
    · rw [hzero _ h]
    · obtain ⟨d, b, -, hb, he⟩ := hpos _ h; rw [he]; positivity) (isClosed_le continuous_const H.continuous_of_finiteDimensional)
  have iz c : H (v c) = 0 ↔ ∃ q, ∀ p ∈ pts c, π p = q := ⟨fun he => by_contra fun h => by
    obtain ⟨d, b, hd, hb, e⟩ := hpos c h
    have : (0:ℝ) < d := by exact_mod_cast hd
    nlinarith, hzero c⟩
  refine ⟨_, ⟨H, hs, rfl⟩, fun x hx y hy h => ?_, fun c => ⟨fun h => (iz c).1 h.2, fun h => ⟨hc c, (iz c).2 h⟩⟩, fun p ⟨i, hi, hz⟩ => ?_⟩
  · have := h.2; rw [map_add] at this; have := hs x hx; have := hs y hy
    exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩
  obtain ⟨c, h⟩ := hex i p hi hz
  obtain ⟨hp, hπ, hpull, he⟩ := hline i p c h
  refine ⟨c, hp, hπ, ⟨hc c, hzero c ⟨π p, hπ⟩⟩, ?_⟩
  rw [hK i p c h, hpull, he]
  have : (2 : ℝ) ≤ r i := by exact_mod_cast hi
  linarith
