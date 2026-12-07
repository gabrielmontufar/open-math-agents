import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace Green36MixedSupports

open scoped BigOperators Classical Pointwise

section Supports

variable {J : Type} [Fintype J] [DecidableEq J]
variable (G : J → Type) [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]

noncomputable def supported (S : Finset J) : Finset (∀ j, G j) :=
  Finset.univ.filter (fun x => ∀ j, x j ≠ 0 ↔ j ∈ S)

theorem mem_supported {S : Finset J} {x : ∀ j, G j} :
    x ∈ supported G S ↔ ∀ j, x j ≠ 0 ↔ j ∈ S := by
  simp [supported]

private theorem value_eq_zero {S : Finset J} {x : ∀ j, G j} {j : J}
    (hx : x ∈ supported G S) (hj : j ∉ S) : x j = 0 := by
  by_contra h
  exact hj (((mem_supported G).1 hx j).1 h)

theorem diagonal_eq (S : Finset J) :
    supported G S + supported G Sᶜ = supported G Finset.univ := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    apply (mem_supported G).2
    intro j
    refine ⟨fun _ => Finset.mem_univ j, fun _ => ?_⟩
    by_cases hj : j ∈ S
    · have hz : b j = 0 := value_eq_zero G hb (by simpa using hj)
      have ha' := ((mem_supported G).1 ha j).2 hj
      simpa only [Pi.add_apply, hz, add_zero] using ha'
    · have hz := value_eq_zero G ha hj
      have hb' := ((mem_supported G).1 hb j).2 (by simpa using hj)
      simpa only [Pi.add_apply, hz, zero_add] using hb'
  · intro hx
    let a : ∀ j, G j := fun j => if j ∈ S then x j else 0
    let b : ∀ j, G j := fun j => if j ∈ S then 0 else x j
    have hnon (j : J) : x j ≠ 0 := ((mem_supported G).1 hx j).2 (Finset.mem_univ j)
    refine Finset.mem_add.mpr ⟨a, ?_, b, ?_, ?_⟩
    · apply (mem_supported G).2
      intro j
      by_cases hj : j ∈ S <;> simp [a, hj, hnon j]
    · apply (mem_supported G).2
      intro j
      by_cases hj : j ∈ S <;> simp [b, hj, hnon j]
    · funext j
      by_cases hj : j ∈ S <;> simp [a, b, hj]

theorem diagonal_card (S : Finset J) :
    (supported G S + supported G Sᶜ).card =
      (supported G S).card * (supported G Sᶜ).card := by
  change (Finset.image₂ (· + ·) (supported G S) (supported G Sᶜ)).card = _
  apply Finset.card_image₂_iff.mpr
  intro x hx y hy hxy
  have hx' : x.1 ∈ supported G S ∧ x.2 ∈ supported G Sᶜ := hx
  have hy' : y.1 ∈ supported G S ∧ y.2 ∈ supported G Sᶜ := hy
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have h := congrFun hxy j
    change x.1 j + x.2 j = y.1 j + y.2 j at h
    by_cases hj : j ∈ S
    · have h' : j ∉ Sᶜ := by simpa using hj
      simpa only [value_eq_zero G hx'.2 h', value_eq_zero G hy'.2 h', add_zero] using h
    · rw [value_eq_zero G hx'.1 hj, value_eq_zero G hy'.1 hj]
  · have h := congrFun hxy j
    change x.1 j + x.2 j = y.1 j + y.2 j at h
    by_cases hj : j ∈ S
    · have h' : j ∉ Sᶜ := by simpa using hj
      rw [value_eq_zero G hx'.2 h', value_eq_zero G hy'.2 h']
    · simpa only [value_eq_zero G hx'.1 hj, value_eq_zero G hy'.1 hj, zero_add] using h

theorem off_diagonal_disjoint {S T : Finset J} (hcard : S.card = T.card) (hST : S ≠ T)
    (U : Finset J) :
    Disjoint (supported G U + supported G Uᶜ) (supported G S + supported G Tᶜ) := by
  rw [diagonal_eq]
  have hex : ∃ j ∈ T, j ∉ S := by
    by_contra h
    have hsub : T ⊆ S := fun j hj => by
      by_contra h'
      exact h ⟨j, hj, h'⟩
    exact hST (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  obtain ⟨j, hjT, hjS⟩ := hex
  refine Finset.disjoint_left.mpr ?_
  intro x hfull hsum
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hsum
  have hzeroA := value_eq_zero G ha hjS
  have hzeroB := value_eq_zero G hb (by simpa using hjT)
  exact ((mem_supported G).1 hfull j).2 (Finset.mem_univ j) (by simp [hzeroA, hzeroB])

theorem full_support_card :
    (supported G Finset.univ).card = ∏ j, (Fintype.card (G j) - 1) := by
  let U := supported G Finset.univ
  let e : ↥U ≃ (∀ j, {u : G j // u ≠ 0}) :=
    { toFun := fun x j => ⟨x.val j, ((mem_supported G).1 x.property j).2 (Finset.mem_univ j)⟩
      invFun := fun f => ⟨fun j => (f j).val,
        (mem_supported G).2 (fun j => ⟨fun _ => Finset.mem_univ j, fun _ => (f j).property⟩)⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun f => funext fun j => Subtype.ext rfl }
  change U.card = _
  rw [← Fintype.card_coe U, Fintype.card_congr e, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  have hc : Fintype.card {x : G j // x = 0} = 1 := by
    let e0 : {x : G j // x = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, rfl⟩
        left_inv := fun x => Subtype.ext x.property.symm
        right_inv := fun u => by cases u; rfl }
    simpa using Fintype.card_congr e0
  rw [Fintype.card_subtype_compl (fun x : G j => x = 0), hc]

end Supports

abbrev SeedCoordinate := Fin 60 ⊕ Fin 33

def SeedFactor : SeedCoordinate → Type
  | .inl _ => ZMod 4
  | .inr _ => ZMod 5

instance (j : SeedCoordinate) : AddCommGroup (SeedFactor j) := by
  cases j <;> dsimp [SeedFactor] <;> infer_instance

instance (j : SeedCoordinate) : Fintype (SeedFactor j) := by
  cases j <;> dsimp [SeedFactor] <;> infer_instance

abbrev SeedGroup := (j : SeedCoordinate) → SeedFactor j
abbrev SeedLabels := ↥((Finset.univ : Finset SeedCoordinate).powersetCard 46)

noncomputable def seedA (S : SeedLabels) : Finset SeedGroup := supported SeedFactor S.val
noncomputable def seedB (S : SeedLabels) : Finset SeedGroup := supported SeedFactor S.valᶜ

private theorem label_card (S : SeedLabels) : S.val.card = 46 :=
  (Finset.mem_powersetCard.mp S.property).2

theorem seed_property :
    (∀ i : SeedLabels, (seedA i + seedB i).card = (seedA i).card * (seedB i).card) ∧
    (∀ i j k : SeedLabels, j ≠ k → Disjoint (seedA i + seedB i) (seedA j + seedB k)) := by
  constructor
  · intro i
    exact diagonal_card SeedFactor i.val
  · intro i j k hjk
    apply off_diagonal_disjoint SeedFactor ((label_card j).trans (label_card k).symm) _ i.val
    exact fun h => hjk (Subtype.ext h)

theorem seed_label_count : Fintype.card SeedLabels = Nat.choose 93 46 := by
  simp [SeedLabels, Fintype.card_sum]

private theorem seed_factor_card_left (j : Fin 60) : Fintype.card (SeedFactor (.inl j)) = 4 := by
  change Fintype.card (ZMod 4) = 4
  exact ZMod.card 4

private theorem seed_factor_card_right (j : Fin 33) : Fintype.card (SeedFactor (.inr j)) = 5 := by
  change Fintype.card (ZMod 5) = 5
  exact ZMod.card 5

theorem seed_group_count : Fintype.card SeedGroup = 4^60 * 5^33 := by
  rw [Fintype.card_pi, Fintype.prod_sum_type]
  simp only [seed_factor_card_left, seed_factor_card_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem seed_product_count (i : SeedLabels) : (seedA i).card * (seedB i).card = 3^60 * 4^33 := by
  rw [← (seed_property.1 i)]
  change (supported SeedFactor i.val + supported SeedFactor i.valᶜ).card = _
  rw [diagonal_eq, full_support_card, Fintype.prod_sum_type]
  simp only [seed_factor_card_left, seed_factor_card_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

set_option maxRecDepth 4096 in
theorem seed_choose_value : Nat.choose 93 46 = 812850570172585125274307760 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 46 ≤ 93)]
  norm_num [Nat.factorial]

theorem seed_bounds :
    2 ≤ Fintype.card SeedLabels ∧
    Fintype.card SeedGroup ^ 5 ≤ Fintype.card SeedLabels ^ 11 ∧
    ∀ i : SeedLabels, Fintype.card SeedLabels ^ 9 ≤ ((seedA i).card * (seedB i).card) ^ 5 := by
  rw [seed_label_count, seed_choose_value, seed_group_count]
  constructor
  · norm_num
  constructor
  · norm_num
  · intro i
    rw [seed_product_count]
    norm_num

end Green36MixedSupports

#print axioms Green36MixedSupports.seed_property
#print axioms Green36MixedSupports.seed_bounds
