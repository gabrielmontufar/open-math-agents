import OMAStatements.S_mo_314833
import Mathlib
open OMA.S_mo_314833 MvPolynomial
theorem OMA.solution : type_of% @OMA.S_mo_314833.main := by
  intro k _ f g _
  let I := Ideal.span (equations f g)
  refine ⟨fun B _ _ v => ⟨fun hv => ⟨Ideal.Quotient.liftₐ I (aeval v) fun a ha => (Ideal.span_le (I := RingHom.ker (aeval v : R k →ₐ[k] B))).2 hv ha, fun j => aeval_X v j, fun ψ hψ => Ideal.Quotient.algHom_ext _ (algHom_ext fun j => (hψ j).trans (aeval_X v j).symm)⟩, fun ⟨φ, hφ, _⟩ h hh => ?_⟩, RingHom.ker (restrictCharts I), fun p => ?_, ⟨RingHom.quotientKerEquivRange _⟩⟩
  · rw [← (algHom_ext fun j => (hφ j).trans (aeval_X v j).symm : φ.comp (Ideal.Quotient.mkₐ k I) = aeval v)]
    change φ (Ideal.Quotient.mk I h) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hh), map_zero]
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun c => ?_
  change algebraMap _ (Localization.Away (Ideal.Quotient.mk I (chartMon c))) (Ideal.Quotient.mk I p) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk I (chartMon c)))]
  exact ⟨fun ⟨⟨x, hx⟩, h⟩ => let ⟨n, e⟩ := (Submonoid.mem_powers_iff _ _).1 hx; ⟨n, Ideal.Quotient.eq_zero_iff_mem.1 (by simpa only [← e, map_mul, map_pow] using h)⟩,
    fun ⟨n, hn⟩ => ⟨⟨_, (Submonoid.mem_powers_iff _ _).2 ⟨n, rfl⟩⟩, by simpa only [map_mul, map_pow] using Ideal.Quotient.eq_zero_iff_mem.2 hn⟩⟩
