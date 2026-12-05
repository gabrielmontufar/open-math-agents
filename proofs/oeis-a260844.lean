import OMAStatements.S_oeis_a260844
import Mathlib

/-!
The relative norm preserves the residue obstruction to squareness modulo 8.
This verifies the quadratic tower above 5 and applies the discriminant formula.

Adapted from the checked proof of A260457 by rleshner and contributors in
lefttosolve2/open-math-agents, PR 52738, Apache 2.0.
The statement is from Robertboy18, PR 151611.
-/

namespace SeedFiveTower

open OMA.S_oeis_a260844

private def Good (u v : ZMod 8) : Prop :=
  (u^2 = 1 ∧ v^2 = 4) ∨ (u^2 = 4 ∧ v^2 = 1)

private theorem stable : ∀ u v : ZMod 8, Good u v → Good (u*v) (u^2+v^2) := by
  unfold Good
  decide +revert

private theorem initial : ∀ u v r : ZMod 8, Good u v →
    ∀ t : ZMod 8, u^2*(2*r+1)^2+v^2 ≠ t*t := by
  unfold Good
  decide +revert

private def Strong {F : Type*} [Field F] (t : F) : Prop :=
  ∀ u v : ℕ, Good (u : ZMod 8) v → ¬ IsSquare ((u:F)^2*t^2+(v:F)^2)

private theorem noRoot {F : Type*} [Field F] {t : F} (ht : Strong t) :
    ∀ z : F, z ^ 2 ≠ 1 + t*z := by
  intro z hz
  apply ht 1 2 (by unfold Good; decide)
  refine ⟨2*z-t, ?_⟩
  push_cast
  linear_combination -4 * hz

private theorem norm_form {F : Type*} [Field F] (x : F) (u v : ℕ) :
    QuadraticAlgebra.norm ((u : QuadraticAlgebra F 1 x)^2 *
      QuadraticAlgebra.omega^2 + (v : QuadraticAlgebra F 1 x)^2) =
      ((u:F)*(v:F))^2*x^2+((u:F)^2+(v:F)^2)^2 := by
  simp [QuadraticAlgebra.norm_def, pow_two]
  ring

private theorem evolve {F L : Type*} [Field F] [Field L] [Algebra F L]
    {x : F} {y : L} (hx : Strong x)
    (hy : y*y = 1 + algebraMap F L x * y)
    (hgen : IntermediateField.adjoin F {y} = ⊤) :
    Module.finrank F L = 2 ∧ Strong y := by
  let : Fact (∀ z : F, z^2 ≠ 1+x*z) := ⟨noRoot hx⟩
  let A := QuadraticAlgebra F 1 x
  let w : A := QuadraticAlgebra.omega
  let f : A →ₐ[F] L := QuadraticAlgebra.lift ⟨y, by simpa [Algebra.smul_def] using hy⟩
  have hw : f w = y := by simp [f, w, QuadraticAlgebra.lift]
  have hsur : Function.Surjective f := by
    apply AlgHom.fieldRange_eq_top.mp
    apply top_le_iff.mp
    rw [← hgen, IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr ⟨w, hw⟩
  let e := AlgEquiv.ofBijective f ⟨f.injective, hsur⟩
  refine ⟨e.toLinearEquiv.finrank_eq.symm.trans (QuadraticAlgebra.finrank_eq_two 1 x), ?_⟩
  intro u v huv hs
  obtain ⟨z, hz⟩ := hs
  obtain ⟨b, rfl⟩ := hsur z
  have he : (u:A)^2*w^2 + (v:A)^2 = b*b := by
    apply f.injective
    change f ((u:A)^2*w^2 + (v:A)^2) = f (b*b)
    simpa only [map_add, map_mul, map_pow, map_natCast, hw] using hz
  have hn := congrArg QuadraticAlgebra.norm he
  rw [map_mul] at hn
  have hform : QuadraticAlgebra.norm ((u:A)^2*w^2 + (v:A)^2) =
      ((u:F)*(v:F))^2*x^2+((u:F)^2+(v:F)^2)^2 := norm_form x u v
  rw [hform] at hn
  apply hx (u*v) (u^2+v^2) (by push_cast; exact stable _ _ huv)
  exact ⟨_, by push_cast; exact hn⟩

private noncomputable def gen (n : ℕ) : K n :=
  ⟨x n, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

private theorem root_eq (n : ℕ) : x (n+1)*x (n+1) = 1 + x n*x (n+1) := by
  rw [x]
  nlinarith [Real.sq_sqrt (show 0 ≤ (x n)^2+4 by positivity)]

private theorem nested (n : ℕ) : K n ≤ K (n+1) := by
  apply IntermediateField.adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  let y := x (n+1)
  have he : y*y = 1+x n*y := root_eq n
  have hn : y ≠ 0 := by intro hh; simp [hh] at he
  have hx : x n = (y*y-1)/y := by apply (eq_div_iff hn).mpr; linarith
  have hy := (gen (n+1)).property
  rw [hx]
  exact (K (n+1)).div_mem ((K (n+1)).sub_mem ((K (n+1)).mul_mem hy hy)
    (K (n+1)).one_mem) hy

private theorem base : Strong (gen 0) := by
  intro u v huv hs
  obtain ⟨b, hb⟩ := hs
  have hbot : K 0 = ⊥ := by
    apply bot_unique
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr ((⊥ : IntermediateField ℚ ℝ).natCast_mem 5)
  have hm : (b:ℝ) ∈ (⊥ : IntermediateField ℚ ℝ) := hbot.le b.property
  rw [IntermediateField.mem_bot] at hm
  obtain ⟨q, hq⟩ := hm
  have hreal := congrArg Subtype.val hb
  change (u:ℝ)^2*(5:ℝ)^2+(v:ℝ)^2 = (b:ℝ)*(b:ℝ) at hreal
  rw [← hq] at hreal
  have hsquare : IsSquare (((u^2*5^2+v^2:ℕ):ℚ)) := by
    refine ⟨q, ?_⟩
    apply (algebraMap ℚ ℝ).injective
    push_cast at hreal ⊢
    exact hreal
  obtain ⟨t, ht⟩ := Rat.isSquare_natCast_iff.mp hsquare
  apply initial _ _ (2:ZMod 8) huv (t:ZMod 8)
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) ht

private theorem step (n : ℕ) (h : Strong (gen n)) :
    (NumberField.discr (K n))^2 ∣ NumberField.discr (K (n+1)) ∧
    Strong (gen (n+1)) := by
  let F := K n
  let L := K (n+1)
  let : Algebra F L := (IntermediateField.inclusion (nested n)).toRingHom.toAlgebra
  let : Algebra ℚ L := L.algebra'
  let : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgen : IntermediateField.adjoin F {gen (n+1)} = ⊤ := by
    apply IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ
    apply IntermediateField.lift_injective L
    exact (IntermediateField.lift_adjoin_simple ℚ L _).trans (IntermediateField.lift_top ℚ L).symm
  have hq : gen (n+1)*gen (n+1) = 1+algebraMap F L (gen n)*gen (n+1) :=
    Subtype.ext (root_eq n)
  obtain ⟨hd, hnext⟩ := evolve h hq hgen
  refine ⟨?_, hnext⟩
  change (NumberField.discr F)^2 ∣ NumberField.discr L
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow, NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F
    (NumberField.RingOfIntegers F) L (NumberField.RingOfIntegers L), hd]
  exact dvd_mul_left _ _

theorem result (n : ℕ) : NumberField.discr (K n)^2 ∣ NumberField.discr (K (n+1)) := by
  have hall : ∀ j, Strong (gen j) := fun j => by
    induction j with
    | zero => exact base
    | succ j ih => exact (step j ih).2
  exact (step n (hall n)).1

end SeedFiveTower

theorem OMA.solution : type_of% @OMA.S_oeis_a260844.main := by
  intro n _
  exact SeedFiveTower.result n
