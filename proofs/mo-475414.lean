import OMAStatements.S_mo_475414
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_475414.main := by
  intro F L G U _ _ _ _ v w N r res frob f hf hv hw hr hker horder hnorm hres
  have t x : res (r x) = 1 ↔ (f : ℤ) ∣ (v x).toAdd := by rw [hres, ← horder, orderOf_dvd_iff_zpow_eq_one]
  have hs : (v.ker : Set F) ⊆ (res.comp r).ker := fun x (hx : v x = 1) => show res (r x) = 1 by rw [hres, hx]; simp
  refine ⟨Set.ext fun g => ⟨by rintro ⟨x, hx, rfl⟩; exact hs hx, fun hg => ?_⟩, Set.ext t, hs, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := hr g
    obtain ⟨k, hk⟩ := (t x).1 hg
    obtain ⟨y, hy⟩ := hw (Multiplicative.ofAdd k)
    have hN : r (N y) = 1 := (hker.symm ▸ ⟨y, rfl⟩ : N y ∈ r.ker)
    have e : v (N y) = v x := by change (v (N y)).toAdd = (v x).toAdd; rw [hnorm, hy, hk]; rfl
    exact ⟨x / N y, show v (x / N y) = 1 by rw [map_div, e, div_self'], by rw [map_div, hN, div_one]⟩
  obtain ⟨x, hx⟩ := hv (Multiplicative.ofAdd (f : ℤ))
  have := congrArg Multiplicative.toAdd (show v x = 1 from h ((t x).2 (by rw [hx]; exact dvd_rfl)))
  rw [hx] at this; simp at this; omega
