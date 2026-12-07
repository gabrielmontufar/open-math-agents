import OMAStatements.S_mo_482706
import Mathlib
open Matrix Set

open OMA.S_mo_482706

theorem OMA.solution : type_of% @OMA.S_mo_482706.main := by
  classical
  intro n hn
  rintro ⟨rep, hrep⟩
  let f : ℕ → ℂ := fun k => ((k : ℂ) + 1) * (n : ℂ)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi : Function.Injective f := by
    intro k l h
    change ((k : ℂ) + 1) * (n : ℂ) = ((l : ℂ) + 1) * (n : ℂ) at h
    have h' := mul_right_cancel₀ hn' h
    exact_mod_cast (add_right_cancel h' : (k : ℂ) = (l : ℂ))
  have hs : range f ⊆ range (fun r => (rep r).trace) := by
    rintro _ ⟨k, rfl⟩
    let c : ℂ := (k : ℂ) + 1
    have hc : c ≠ 0 := by
      dsimp [c]
      exact_mod_cast (Nat.succ_ne_zero k)
    have hu : IsUnit (c • (1 : Mat n)) := by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_smul, det_one, mul_one]
      exact pow_ne_zero _ hc
    obtain ⟨r, b, hb, _, he⟩ := hrep _ hu
    refine ⟨r, ?_⟩
    have ht := congrArg trace he
    rw [trace_conj hb, trace_smul, trace_one] at ht
    simpa [f, c, smul_eq_mul] using ht
  exact (finite_range _).not_infinite ((infinite_range_of_injective hi).mono hs)
