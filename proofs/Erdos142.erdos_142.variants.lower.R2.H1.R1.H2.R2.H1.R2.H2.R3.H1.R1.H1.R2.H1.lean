import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R2

/-! Counting additive quadruples and transferring four-term progression freeness. -/

open Finset

namespace OMA.AdditiveEnergyEmbedding

-- This fibre count adapts the Cauchy–Schwarz argument of @steveDOTdigital
-- in the merged reduction Erdos100.erdos_100.variants.guth_katz.R1.H1.R1.
private lemma energy_bound {α β : Type*} [DecidableEq β] (P : Finset α) (f : α → β) :
    P.card ^ 2 ≤ (P.image f).card * ((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card := by
  classical
  let D := P.image f
  let E := (P ×ˢ P).filter (fun q => f q.1 = f q.2)
  let fibre (d : β) := P.filter (fun q => f q = d)
  have total : P.card = ∑ d ∈ D, (fibre d).card := card_eq_sum_card_image f P
  have fibre_pair (d : β) : E.filter (fun q => f q.1 = d) = fibre d ×ˢ fibre d := by
    ext q
    simp only [E, fibre, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hd⟩
      exact ⟨⟨hx, hd⟩, ⟨hy, hxy.symm.trans hd⟩⟩
    · rintro ⟨⟨hx, hd⟩, ⟨hy, hd'⟩⟩
      exact ⟨⟨⟨hx, hy⟩, hd.trans hd'.symm⟩, hd⟩
  have second : E.card = ∑ d ∈ D, (fibre d).card ^ 2 := by
    calc
      _ = ∑ d ∈ D, (E.filter (fun q => f q.1 = d)).card :=
        card_eq_sum_card_fiberwise fun q hq => mem_image_of_mem f
          (mem_product.mp (mem_filter.mp hq).1).1
      _ = _ := by
        apply sum_congr rfl
        intro d _
        rw [fibre_pair, card_product, pow_two]
  change P.card ^ 2 ≤ D.card * E.card
  rw [total, second]
  exact sq_sum_le_card_mul_sum_sq

private lemma no_four {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 4)
    (a d : ℕ) (hd : 0 < d) (hmem : ∀ i < 4, a + i * d ∈ S) : False := by
  classical
  let f (i : ℕ) := a + i * d
  let T := (range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 4 := by simp [T, card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hmem i (mem_range.mp hi)
  have hsmall := hfree _ hsub ⟨a, d, by simp [hcard], hT⟩
  norm_num at hsmall

private lemma cast_leaves_no_four {N p : ℕ} {S : Finset ℕ} (hN : 2 * N < p)
    (hS : S ⊆ Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
      a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  letI : NeZero p := ⟨by omega⟩
  rintro ⟨a, d, hd, hmem⟩
  let x : ℕ → ℕ := fun i => if hi : i < 4 then (mem_image.mp (hmem i hi)).choose else 0
  have spec (i : ℕ) (hi : i < 4) : x i ∈ S ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    simpa only [x, dif_pos hi] using (mem_image.mp (hmem i hi)).choose_spec
  have leN (i : ℕ) (hi : i < 4) : x i ≤ N := (mem_Icc.mp (hS (spec i hi).1)).2
  have distinct : x 0 ≠ x 1 := by
    intro heq
    have left := (spec 0 (by decide)).2
    have right := (spec 1 (by decide)).2
    rw [heq] at left
    have sums : a + (0 : ℕ) * d = a + (1 : ℕ) * d := left.symm.trans right
    exact hd (by simpa using (add_left_cancel sums).symm)
  have middle (i : ℕ) (hi : i + 1 + 1 < 4) : x (i + 1 + 1) + x i = 2 * x (i + 1) := by
    have hm : ((x (i + 1 + 1) + x i : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [(spec (i + 1 + 1) hi).2, (spec i (by omega)).2, (spec (i + 1) (by omega)).2]
      push_cast
      ring
    have hleft : x (i + 1 + 1) + x i < p := by
      have := leN (i + 1 + 1) hi
      have := leN i (by omega)
      omega
    have hright : 2 * x (i + 1) < p := by
      have := leN (i + 1) (by omega)
      omega
    have values := congrArg ZMod.val hm
    rwa [ZMod.val_natCast_of_lt hleft, ZMod.val_natCast_of_lt hright] at values
  have m0 : x 2 + x 0 = 2 * x 1 := middle 0 (by decide)
  have m1 : x 3 + x 1 = 2 * x 2 := middle 1 (by decide)
  rcases lt_or_gt_of_ne distinct with up | down
  · refine no_four hfree (x 0) (x 1 - x 0) (by omega) ?_
    intro i hi
    have eq : x 0 + i * (x 1 - x 0) = x i := by interval_cases i <;> omega
    rw [eq]
    exact (spec i hi).1
  · refine no_four hfree (x 3) (x 0 - x 1) (by omega) ?_
    intro i hi
    have eq : x 3 + i * (x 0 - x 1) = x (3 - i) := by
      interval_cases i <;> norm_num <;> omega
    rw [eq]
    exact (spec _ (by omega)).1

end OMA.AdditiveEnergyEmbedding

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R2.H1 := by
  classical
  intro N hN A hA hfree
  constructor
  · have bound := @OMA.AdditiveEnergyEmbedding.energy_bound _ ℕ instDecidableEqNat
      (A ×ˢ A) (fun p => p.1 + p.2)
    rw [card_product, ← pow_two, ← pow_mul] at bound
    simpa only [show (2 : ℕ) * 2 = 4 by rfl] using bound
  · obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
    refine ⟨p, hp, hlo, by omega, ?_, OMA.AdditiveEnergyEmbedding.cast_leaves_no_four hlo hA hfree⟩
    apply card_image_of_injOn
    intro x hx y hy eq
    have hxp : x < p := by have := (mem_Icc.mp (hA hx)).2; omega
    have hyp : y < p := by have := (mem_Icc.mp (hA hy)).2; omega
    have values := congrArg ZMod.val eq
    rwa [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt hyp] at values
