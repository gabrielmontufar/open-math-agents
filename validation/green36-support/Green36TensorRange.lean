import Green36MixedSupports
import Lean.Elab.Tactic.Omega

namespace Green36MixedSupports

open scoped BigOperators Classical Pointwise

section Product
variable {I H : Type} [Fintype I] [Fintype H]

/-- Cartesian product of a family of sets on a finite index type. -/
noncomputable def productSet (S : I → Finset H) : Finset (I → H) :=
  Finset.univ.filter (fun x => ∀ j, x j ∈ S j)

theorem mem_productSet {S : I → Finset H} {x : I → H} :
    x ∈ productSet S ↔ ∀ j, x j ∈ S j := by
  simp [productSet]

theorem productSet_card (S : I → Finset H) :
    (productSet S).card = ∏ j, (S j).card := by
  let e : ↥(productSet S) ≃ (∀ j, ↥(S j)) :=
    { toFun := fun x j => ⟨x.val j, (mem_productSet.mp x.property) j⟩
      invFun := fun x => ⟨fun j => (x j).val, mem_productSet.mpr fun j => (x j).property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => funext fun j => Subtype.ext rfl }
  simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr e

theorem productSet_add [AddCommGroup H] [DecidableEq H] [DecidableEq (I → H)]
    (S T : I → Finset H) :
    productSet S + productSet T = productSet (fun j => S j + T j) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact mem_productSet.mpr fun j =>
      Finset.mem_add.mpr ⟨a j, mem_productSet.mp ha j, b j, mem_productSet.mp hb j, rfl⟩
  · intro hx
    have hd (j : I) : ∃ z : H × H, z.1 ∈ S j ∧ z.2 ∈ T j ∧ z.1 + z.2 = x j := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (mem_productSet.mp hx j)
      exact ⟨(a,b), ha, hb, hab⟩
    let a (j : I) : H := ((hd j).choose).1
    let b (j : I) : H := ((hd j).choose).2
    exact Finset.mem_add.mpr
      ⟨a, mem_productSet.mpr fun j => (hd j).choose_spec.1,
        b, mem_productSet.mpr fun j => (hd j).choose_spec.2.1,
        funext fun j => (hd j).choose_spec.2.2⟩

end Product

private theorem pow_swap' (a b c : ℕ) : (a^b)^c = (a^c)^b := by
  simp only [← pow_mul, Nat.mul_comm b c]

set_option maxRecDepth 2048 in
theorem unbounded_integer_power_witness (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (_ : 1 ≤ n)
      (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (A B : Fin n → Finset H),
      Fintype.card H ^ 5 ≤ n ^ 11 ∧
      (∀ i, n ^ 9 ≤ ((A i).card * (B i).card) ^ 5) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      (∀ i j k, j ≠ k → Disjoint (A i + B i) (A j + B k)) := by
  let R := Fintype.card SeedLabels
  let n := R ^ N
  let P : ℕ := 3^60 * 4^33
  have hR : 2 ≤ R := seed_bounds.1
  have hRp (t : ℕ) : 1 ≤ R^t := by
    simpa using (pow_le_pow_left' (show 1 ≤ R by omega) t)
  have hn : N ≤ n := by
    change N ≤ R ^ N
    induction N with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      have hp := hRp t
      calc
        t + 1 ≤ R ^ t + R ^ t := by omega
        _ = R ^ t * 2 := by rw [Nat.mul_two]
        _ ≤ R ^ t * R := Nat.mul_le_mul_left _ hR
  let e : Fin n ≃ (Fin N → SeedLabels) := Fintype.equivOfCardEq (by
    simp [n, R, Fintype.card_pi, Finset.prod_const])
  let A (i : Fin n) : Finset (Fin N → SeedGroup) := productSet (fun j => seedA (e i j))
  let B (i : Fin n) : Finset (Fin N → SeedGroup) := productSet (fun j => seedB (e i j))
  have hnon : Nonempty SeedLabels := Fintype.card_pos_iff.mp (by change 0 < R; omega)
  let first := Classical.choice hnon
  have hP : R^9 ≤ P^5 := by
    simpa only [seed_product_count] using seed_bounds.2.2 first
  letI : DecidableEq (Fin N → SeedGroup) := Classical.decEq _
  refine ⟨n, hn, hRp N, Fin N → SeedGroup, inferInstance, inferInstance, A, B, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (Fintype.card SeedGroup ^ N) ^ 5 ≤ (R ^ N) ^ 11
    rw [pow_swap' _ N 5, pow_swap' R N 11]
    exact pow_le_pow_left' seed_bounds.2.1 N
  · intro i
    unfold A B
    rw [productSet_card, productSet_card, ← Finset.prod_mul_distrib]
    simp only [seed_product_count, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (R ^ N) ^ 9 ≤ (P ^ N) ^ 5
    rw [pow_swap' R N 9, pow_swap' P N 5]
    exact pow_le_pow_left' hP N
  · intro i
    unfold A B
    rw [productSet_add, productSet_card, productSet_card, productSet_card, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    exact seed_property.1 (e i j)
  · intro i j k hjk
    have hdiff : ∃ a : Fin N, e j a ≠ e k a := by
      by_contra h
      exact hjk (e.injective (funext fun a => by
        by_contra h'
        exact h ⟨a, h'⟩))
    obtain ⟨a, ha⟩ := hdiff
    unfold A B
    rw [productSet_add, productSet_add]
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hx' := (mem_productSet
      (S := fun t => seedA (e i t) + seedB (e i t)) (x := x)).mp hx a
    have hy' := (mem_productSet
      (S := fun t => seedA (e j t) + seedB (e k t)) (x := x)).mp hy a
    exact Finset.disjoint_left.mp (seed_property.2 (e i a) (e j a) (e k a) ha) hx' hy'

end Green36MixedSupports

#print axioms Green36MixedSupports.unbounded_integer_power_witness
