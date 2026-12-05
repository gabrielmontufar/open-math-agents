import OMAStatements.S_mo_180210
import Mathlib
open OMA.S_mo_180210 Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_180210.main := by
  have hb (F H : ℝ → ℝ) p : bracket (F ∘ Prod.snd) (H ∘ Prod.snd) p = 0 := by simp [bracket]
  refine ⟨fun t p h => by simpa [act] using congrArg Prod.fst h, ?_, fun p => Real.exp_ne_zero _, fun t p => ⟨rfl, rfl⟩, fun p => by simp [mu, density, Real.deriv_exp],
    fun p q => ⟨fun h => ⟨q.1 - p.1, Prod.ext (sub_add_cancel _ _) h⟩, fun ⟨t, e⟩ => e ▸ rfl⟩, hb, id, contDiff_id, hb id,
    fun ⟨A, hA, h⟩ => not_tendsto_atBot_of_tendsto_nhds (((hA.continuous.tendsto 0).comp Real.tendsto_exp_atBot).congr fun x => (h (0, x)).symm) tendsto_id⟩
  let g := fun z : Plane × Plane => (z.1.1 - z.2.1, z.2)
  refine ⟨Function.LeftInverse.isEmbedding (f := g) (g := fun z : ℝ × Plane => (act z.1 z.2, z.2)) (fun z => by simp [g, act]) (by fun_prop) (by unfold act; fun_prop), ?_⟩
  rw [show Set.range (fun z : ℝ × Plane => (act z.1 z.2, z.2)) = {z | z.1.2 = z.2.2} from Set.ext fun z => ⟨by rintro ⟨a, rfl⟩; rfl, fun h => ⟨g z, by ext <;> simp_all [g, act]⟩⟩]
  exact isClosed_eq (by fun_prop) (by fun_prop)
