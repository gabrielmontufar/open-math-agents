import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-! Counting four-point blocks and lifting modular progressions in an interval. -/

open Finset

namespace OMA.IntervalEmbedding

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

private lemma block_bound {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) : 4 * S.card ≤ 3 * (N + 3) := by
  classical
  have missing (i : Fin (N / 4)) : ∃ j : ℕ, j < 4 ∧ 4 * i.val + 1 + j ∉ S := by
    by_contra! all
    exact no_four hfree (4 * i.val + 1) 1 (by decide) (by simpa using all)
  choose j hj hmissing using missing
  let hole (i : Fin (N / 4)) := 4 * i.val + 1 + j i
  have hinj : Function.Injective hole := by
    intro i l eq
    apply Fin.ext
    have hi := hj i
    have hl := hj l
    dsimp [hole] at eq
    omega
  have hsub : (univ.image hole) ⊆ Icc 1 N \ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hmissing i⟩
    · dsimp [hole]
      omega
    · have hi := i.isLt
      have hji := hj i
      dsimp [hole]
      omega
  have hholes := card_le_card hsub
  simp [card_image_of_injective _ hinj, card_sdiff_of_subset hS] at hholes
  have hle : S.card ≤ N := by simpa using card_le_card hS
  omega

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

end OMA.IntervalEmbedding

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro N hN S hS hfree
  refine ⟨OMA.IntervalEmbedding.block_bound hS hfree, ?_⟩
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  refine ⟨p, hp, hlo, by omega, ?_, OMA.IntervalEmbedding.cast_leaves_no_four hlo hS hfree⟩
  apply card_image_of_injOn
  intro x hx y hy eq
  have hxp : x < p := by have := (mem_Icc.mp (hS hx)).2; omega
  have hyp : y < p := by have := (mem_Icc.mp (hS hy)).2; omega
  have values := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt hyp] at values
