import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1

-- Wang and Tang, arXiv:2608.04760v2, Proposition 6.32.
-- Normalization and rank helpers are adapted from PR #201988, blob 5d80b6bf43a2aff07f656aedc95c3ac7d7929e24.
-- The substantive steps are the boundary prefix and the interior split.
-- Credit: @gabrielmontufar

-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); the reduction below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.ShortSpanSumset
private def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.ShortSpanSumset

namespace OMA.ShortSpanFL
open OMA.ShortSpanSumset Finset

private abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

private def mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

private def R_mono {A B : Finset ℕ} (h : A ⊆ B) : R A ⊆ R B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
  exact mem_R.2 ⟨a, h ha, b, h hb, hab, rfl⟩

private def LocallyDense (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 2 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

private def R_add_const (A : Finset ℕ) (c : ℕ) :
    R (A.image (· + c)) = (R A).image (· + 2 * c) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    exact ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, by omega, by ring⟩

private def R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    R (A.image (l - ·)) = (R A).image (2 * l - ·) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨l - a, ⟨a, ha, rfl⟩, l - b, ⟨b, hb, rfl⟩, by omega, by omega⟩

private def card_R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (R (A.image (l - ·))).card = (R A).card := by
  rw [R_reflect A l hA]
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_R.1 hx
  obtain ⟨c, hc, d, hd, -, rfl⟩ := mem_R.1 hy
  have := hA a ha; have := hA b hb; have := hA c hc; have := hA d hd
  simp only at hxy
  omega

private def card_R_insert_max (A : Finset ℕ) (m : ℕ) (hm : ∀ a ∈ A, a < m) (h : 2 ≤ A.card) :
    (R A).card + 2 ≤ (R (insert m A)).card := by
  classical
  have hne : A.Nonempty := card_pos.1 (by omega)
  set x := A.max' hne with hx
  have hxA : x ∈ A := max'_mem A hne
  have hne' : (A.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hxA]; omega
  set y := (A.erase x).max' hne' with hy
  have hyA' : y ∈ A.erase x := max'_mem _ hne'
  have hyA : y ∈ A := mem_of_mem_erase hyA'
  have hyx : y < x := by
    have h1 : y ≤ x := le_max' A y hyA
    have h2 : y ≠ x := ne_of_mem_erase hyA'
    omega
  have hold : ∀ s ∈ R A, s ≤ x + y := by
    intro s hs
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
    have hax : a ≤ x := le_max' A a ha
    have hbx : b ≤ x := le_max' A b hb
    rcases lt_or_eq_of_le hax with hax' | hax'
    · have hay : a ≤ y := le_max' _ a (mem_erase.2 ⟨by omega, ha⟩)
      omega
    · have hby : b ≤ y := le_max' _ b (mem_erase.2 ⟨by omega, hb⟩)
      omega
  have hsub : R A ∪ {m + y, m + x} ⊆ R (insert m A) := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · exact R_mono (subset_insert m A) hs
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_R.2 ⟨m, mem_insert_self m A, y, mem_insert_of_mem hyA, by have := hm y hyA; omega, rfl⟩
      · exact mem_R.2 ⟨m, mem_insert_self m A, x, mem_insert_of_mem hxA, by have := hm x hxA; omega, rfl⟩
  have hdisj : Disjoint (R A) {m + y, m + x} := by
    rw [disjoint_left]
    intro s hs hs'
    have := hold s hs
    have hmx := hm x hxA
    simp only [mem_insert, mem_singleton] at hs'
    rcases hs' with rfl | rfl <;> omega
  have hpair : ({m + y, m + x} : Finset ℕ).card = 2 := by
    rw [card_pair]; omega
  calc (R A).card + 2 = (R A ∪ {m + y, m + x}).card := by
        rw [card_union_of_disjoint hdisj, hpair]
    _ ≤ _ := card_le_card hsub

private def card_R_ge (A : Finset ℕ) (h : 2 ≤ A.card) : 2 * A.card - 3 ≤ (R A).card := by
  classical
  induction hn : A.card generalizing A with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · -- |A| = 2: one sum
      have h2 : A.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
      have : a + b ∈ R {a, b} := mem_R.2 ⟨a, by simp, b, by simp, hab, rfl⟩
      have := card_pos.2 ⟨_, this⟩
      omega
    · have hne : A.Nonempty := card_pos.1 (by omega)
      set m := A.max' hne
      have hmA : m ∈ A := max'_mem A hne
      have hcard : (A.erase m).card = n := by rw [card_erase_of_mem hmA]; omega
      have hlt : ∀ a ∈ A.erase m, a < m := fun a ha =>
        lt_of_le_of_ne (le_max' A a (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      have h1 := ih (A.erase m) (by omega) hcard
      have h2 := card_R_insert_max (A.erase m) m hlt (by omega)
      rw [insert_erase hmA] at h2
      omega

end OMA.ShortSpanFL

namespace OMA.ShortSpanFL.S2
open Finset OMA.ShortSpanFL

private def Top2 (A : Finset ℕ) : Prop :=
  2 * A.card - 4 ∈ A ∧ 2 * A.card - 3 ∈ A ∧ ∀ a ∈ A, a ≤ 2 * A.card - 3

private def Top7 (A : Finset ℕ) (l : ℕ) : Prop :=
  2 * A.card - 6 ∈ A ∧ 2 * A.card - 5 ∈ A ∧ l ∈ A ∧
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) ∧ (∀ a ∈ A, a ≤ l) ∧
    ∀ a ∈ A, 2 * A.card - 5 < a → a = l

private def A12 (A : Finset ℕ) (a₁ a₂ : ℕ) : Prop :=
  0 < a₁ ∧ a₁ < a₂ ∧ a₁ ∈ A ∧ a₂ ∈ A ∧ (∀ a ∈ A, a ≠ 0 → a₁ ≤ a) ∧
    ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a₂ ≤ a

private def GenA2 (A : Finset ℕ) (a₁ α : ℕ) : Prop :=
  ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → α ≤ a ∧ a - α ∈ R A

private def GenI (A : Finset ℕ) (a₁ a₂ : ℕ) : Prop :=
  ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → a ∈ R (A.erase 0)

private def S2 : Finset (Finset ℕ) :=
  {{0, 1, 2, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 11, 12, 13},
   {0, 3, 4, 7, 8, 9, 12, 13}, {0, 1, 2, 6, 7, 8, 9, 14, 15}, {0, 1, 6, 7, 8, 9, 13, 14, 15},
   {0, 3, 4, 7, 8, 10, 11, 14, 15}, {0, 1, 2, 7, 8, 9, 10, 15, 16, 17},
   {0, 1, 5, 6, 7, 10, 11, 12, 16, 17}, {0, 1, 5, 6, 9, 10, 11, 14, 15},
   {0, 1, 4, 5, 6, 9, 10, 14, 15}, {0, 4, 5, 6, 9, 10, 11, 14, 15}}

private def S7a : Finset (Finset ℕ) :=
  {{0, 2, 3, 5, 8, 10, 11, 13}, {0, 3, 5, 6, 8, 10, 11, 13}, {0, 2, 5, 7, 9, 10, 12, 14, 15, 17},
   {0, 2, 5, 7, 8, 10, 12, 13, 15}, {0, 3, 5, 7, 8, 10, 12, 13, 15}}

private def S7b : Finset (Finset ℕ) :=
  {{0, 1, 5, 6, 7, 10, 11, 12}, {0, 1, 5, 6, 7, 8, 12, 13, 14}, {0, 1, 6, 7, 8, 9, 13, 14, 15, 16}}

private def InvT2 : Prop :=
  ∀ A : Finset ℕ, 8 ≤ A.card → 0 ∈ A → Top2 A → (R A).card = 3 * A.card - 7 →
    (∃ m, 1 ≤ m ∧ m + 3 ≤ A.card ∧ A = range (m + 1) ∪ Icc (m + A.card - 1) (2 * A.card - 3)) ∨
    (A.card % 3 = 2 ∧ A = (range (2 * A.card - 3)).filter (fun x => x % 3 = 0) ∪
        (Icc (A.card - 1) (2 * A.card - 3)).filter (fun x => x % 3 = (A.card - 1) % 3)) ∨
    (A.card % 2 = 0 ∧ A = (range (2 * A.card - 3)).filter (fun x => x % 4 = 0) ∪
        (range (2 * A.card - 2)).filter (fun x => x % 4 = 1)) ∨
    (A.card % 3 = 0 ∧ A = (range (2 * A.card - 2)).filter (fun x => x % 3 = 0) ∪
        (Icc (A.card - 1) (2 * A.card - 4)).filter (fun x => x % 3 = (A.card - 1) % 3)) ∨
    A ∈ S2

private def InvT7a : Prop :=
  ∀ A : Finset ℕ, 8 ≤ A.card → 0 ∈ A → Top7 A (2 * A.card - 3) →
    (R A).card = 3 * A.card - 7 →
    A = (range (2 * A.card - 5)).filter (fun x => x % 2 = 0) ∪ {2 * A.card - 5, 2 * A.card - 3} ∨
    (A.card % 3 = 1 ∧ A = (range (2 * A.card - 4)).filter (fun x => x % 3 = 0) ∪
        (Icc (A.card - 2) (2 * A.card - 3)).filter (fun x => x % 3 = (A.card - 2) % 3)) ∨
    (A.card % 3 = 0 ∧ A = (range (2 * A.card - 2)).filter (fun x => x % 3 = 0) ∪
        (Icc (A.card - 2) (2 * A.card - 5)).filter (fun x => x % 3 = (A.card - 2) % 3)) ∨
    A ∈ S7a

private def InvT7b : Prop :=
  ∀ A : Finset ℕ, 8 ≤ A.card → 0 ∈ A → Top7 A (2 * A.card - 4) →
    (R A).card = 3 * A.card - 7 →
    (∃ b, 1 ≤ b ∧ b + 4 ≤ A.card ∧ A = range (b + 1) ∪ Icc (b + A.card - 2) (2 * A.card - 4)) ∨
    A ∈ S7b

private def P2 : Prop := ∀ (A : Finset ℕ) (a₁ a₂ α : ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → A12 A a₁ a₂ →
  0 < α → GenA2 A a₁ α → 3 * A.card - 6 ≤ (R A).card

private def P2_2 : Prop := ∀ (A : Finset ℕ) (a₁ a₂ : ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → A12 A a₁ a₂ →
  GenI A a₁ a₂ →
  3 * A.card - 7 ≤ (R A).card ∧
    ((R A).card = 3 * A.card - 7 →
      A = {0, 1} ∪ Icc A.card (2 * A.card - 3) ∨ A = {0, 1, 5, 6, 7, 8, 12, 13} ∨
      A = {0, 1, 5, 6, 7, 11, 12, 13} ∨ A = {0, 1, 4, 5, 6, 9, 10, 14, 15} ∨
      A = {0, 1, 6, 7, 8, 9, 13, 14, 15})

private def P7_2 : Prop := ∀ (A : Finset ℕ) (l a₁ a₂ : ℕ), 3 ≤ A.card → 0 ∈ A → Top7 A l →
  A12 A a₁ a₂ → GenI A a₁ a₂ →
  3 * A.card - 7 ≤ (R A).card ∧
    ((R A).card = 3 * A.card - 7 →
      A = {0, 2, 3, 5} ∨ A = {0, 2, 3, 5, 8, 10, 11, 13} ∨ A = {0, 1, 5, 6, 7, 8, 12, 13, 14} ∨
      A = {0, 1, 6, 7, 8, 9, 13, 14, 15, 16} ∨ (5 ≤ A.card ∧ A = {0, 1} ∪ Icc (A.card - 1) (2 * A.card - 4)))

end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL.S2
open Finset OMA.ShortSpanFL

private def Normal (A : Finset ℕ) (l : ℕ) : Prop :=
  0 ∈ A ∧ l ∈ A ∧ (∀ a ∈ A, a ≤ l) ∧ A.gcd id = 1

private def LD (A : Finset ℕ) (l : ℕ) : Prop :=
  (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) ∧ 2 * A.card ≤ l + 2

private def HMax (A : Finset ℕ) (l : ℕ) : Prop :=
  ∀ a ∈ A, 3 ≤ (A.filter (a < ·)).card → l + a ∈ R (A.erase l)

private def E : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
    3 * A.card - 7 ≤ (R A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}

private def G : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → Normal A l → 2 * A.card ≤ l + 2 →
    (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (R A).card

private def BF (K : ℕ) : Prop :=
  ∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < K → B.card ≠ 7 → Normal B m →
    2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (R B).card

private def F : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → LD A l →
    3 * A.card - 7 ≤ (R A).card ∧
    ((R A).card = 3 * A.card - 7 →
      (A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (· % 3 = 0) ∪
        (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
      (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (· % 3 = 0) ∪
        (Icc 1 (A.card - 3)).filter (· % 3 = 1)))

private def P3 : Prop :=
  ∀ (A : Finset ℕ) (a₁ a₂ n₁ n₂ : ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → A12 A a₁ a₂ → GenI A a₁ a₂ →
    2 * A.card ≤ n₁ → n₁ < n₂ → 2 * A.card + 2 ≤ n₂ →
    3 * A.card - 1 ≤ (R (insert n₂ (insert n₁ A))).card

private def P16 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 ≤ A.card → Normal A l → LD A l →
    A.filter (· ≤ 5) = {0, 1, 3, 5} → ¬ (A.filter (· ≤ 8) = {0, 1, 3, 5, 6, 8}) →
    3 * A.card - 5 ≤ (R A).card

private def P16_13 : Prop :=
  ∀ (A : Finset ℕ) (l n : ℕ), 7 ≤ A.card → Normal A l → LD A l →
    (A.filter (· ≤ 8) = {0, 1, 3, 5, 6, 8} ∨ A.filter (· ≤ 9) = {0, 1, 2, 5, 6, 9}) →
    2 * A.card ≤ n → l < n → (∀ a ∈ A, 3 ≤ (A.filter (a < ·)).card → n + a ∈ R A) →
    3 * A.card - 5 ≤ (R A).card

private def P12 : Prop :=
  G → ∀ (A : Finset ℕ) (l a₁ a₂ : ℕ), 8 ≤ A.card → Normal A l → A12 A a₁ a₂ →
    (2 * A.card ≤ l + 2 → l + 4 < 2 * A.card + a₁ → 3 * A.card - 7 ≤ (R A).card) ∧
    (2 ≤ ((A.erase 0).image (· - a₁)).gcd id ∨ 2 ≤ (A.erase l).gcd id →
      3 * A.card - 6 ≤ (R A).card)

private def EngineCtx (A : Finset ℕ) (l a₁ a₂ : ℕ) : Prop :=
  10 ≤ A.card ∧ Normal A l ∧ 2 * A.card ≤ l + 2 ∧ (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) ∧
    A12 A a₁ a₂ ∧ GenI A a₁ a₂ ∧ HMax A l

private def FactA : Prop :=
  ∀ (A : Finset ℕ) (l a₂ : ℕ), EngineCtx A l 1 a₂ → BF A.card → 2 * A.card + 1 ≤ l + 4 →
    ((A.erase 0).image (· - 1)).gcd id = 1 → (A.erase l).gcd id = 1 → a₂ < 4 →
    3 * A.card - 7 ≤ (R A).card

private def BC : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 9 → Normal A l → 2 * A.card ≤ l + 2 →
    3 * A.card - 7 ≤ (R A).card ∨
      (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
        A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})

private def P6_30 : Prop :=
  ∀ (A : Finset ℕ) (l a₁ a₂ a₃ a₄ : ℕ), 6 ≤ A.card → Normal A l → A12 A a₁ a₂ →
    a₃ ∈ A → (A.filter (· < a₃)).card = 3 → a₄ ∈ A → (A.filter (· < a₄)).card = 4 →
    (2 ≤ a₁ ∨ a₁ = 1 ∧ 3 ≤ a₂) → a₄ = a₂ + a₃ → GenI A a₁ a₂ →
    3 * A.card - 7 ≤ (R A).card ∨
      4 ≤ (R ((A.erase 0).image (· - a₁)) \ R (((A.erase 0).erase a₁).image (· - a₁))).card

end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL
open Finset

private def lowCount (A : Finset ℕ) (i : ℕ) : ℕ := (A.filter (· < 2 * i)).card

private def lowCount_mono (A : Finset ℕ) {i j : ℕ} (h : i ≤ j) : lowCount A i ≤ lowCount A j := by
  unfold lowCount; apply card_le_card; intro a ha; simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩

end OMA.ShortSpanFL

namespace OMA.ShortSpanFL
open Finset

private def R_sub_const (S : Finset ℕ) (c : ℕ) (hS : ∀ a ∈ S, c ≤ a) :
    R (S.image (· - c)) = (R S).image (· - 2 * c) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    have := hS a ha; have := hS b hb
    exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    have := hS a ha; have := hS b hb
    exact ⟨a - c, ⟨a, ha, rfl⟩, b - c, ⟨b, hb, rfl⟩, by omega, by omega⟩

private def card_R_sub_const (S : Finset ℕ) (c : ℕ) (hS : ∀ a ∈ S, c ≤ a) :
    (R (S.image (· - c))).card = (R S).card := by
  rw [R_sub_const S c hS]
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_R.1 hx
  obtain ⟨d, hd, e, he, -, rfl⟩ := mem_R.1 hy
  have := hS a ha; have := hS b hb; have := hS d hd; have := hS e he
  simp only at hxy; omega

private def prefix_card (A : Finset ℕ) (t x : ℕ) (hlow : lowCount A t = t) (h2t : 2 * t ∈ A)
    (h2t1 : 2 * t + 1 ∈ A) (hx : x ∈ A) (hx2 : 2 * t + 2 ≤ x)
    (hgap : ∀ a ∈ A, 2 * t + 1 < a → a < x → False) :
    (A.filter (· ≤ x)).card = t + 3 := by
  have hsplit : A.filter (· ≤ x) = A.filter (· < 2 * t) ∪ {2 * t, 2 * t + 1, x} := by
    ext a
    simp only [mem_filter, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, hax⟩
      by_cases h1 : a < 2 * t
      · exact Or.inl ⟨ha, h1⟩
      · right
        by_cases h2 : a ≤ 2 * t + 1
        · omega
        · by_cases h3 : a < x
          · exact (hgap a ha (by omega) h3).elim
          · omega
    · rintro (⟨ha, h1⟩ | rfl | rfl | rfl)
      · exact ⟨ha, by omega⟩
      · exact ⟨h2t, by omega⟩
      · exact ⟨h2t1, by omega⟩
      · exact ⟨hx, le_rfl⟩
  rw [hsplit, card_union_of_disjoint]
  · unfold lowCount at hlow
    rw [hlow, card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  · rw [disjoint_left]; intro a ha hb
    simp only [mem_filter] at ha; simp only [mem_insert, mem_singleton] at hb; omega

end OMA.ShortSpanFL

namespace OMA.ShortSpanFL.S2
open Finset OMA.ShortSpanFL

private def LD_of_LocallyDense {A : Finset ℕ} {l : ℕ} (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (hld : LocallyDense A) (hlarge : 2 * A.card ≤ l + 2) : LD A l := by
  refine ⟨fun a ha ha0 hal => ?_, hlarge⟩
  have hal' : a < l := lt_of_le_of_ne (hle a ha) hal
  have hi1 : 1 ≤ (A.filter (· < a)).card :=
    card_pos.2 ⟨0, mem_filter.2 ⟨h0, Nat.pos_of_ne_zero ha0⟩⟩
  have hik : (A.filter (· < a)).card + 2 ≤ A.card := by
    have hsub : A.filter (· < a) ⊆ (A.erase a).erase l := by
      intro x hx
      simp only [mem_filter] at hx
      exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hx.1⟩⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨fun h => hal h.symm, hl⟩), card_erase_of_mem ha] at h1
    have : 2 ≤ A.card := by
      have := card_le_card (show ({0, l} : Finset ℕ) ⊆ A by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      rw [card_pair (by omega)] at this; exact this
    omega
  by_contra hc
  push Not at hc
  have h := hld _ hi1 hik
  have hsub : A.filter (· < 2 * (A.filter (· < a)).card) ⊆ A.filter (· < a) := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have := card_le_card hsub
  omega

private def card_R_erase_zero_add_two {A : Finset ℕ} {a₁ a₂ : ℕ} (h0 : 0 ∈ A) (h12 : A12 A a₁ a₂) :
    (R (A.erase 0)).card + 2 ≤ (R A).card := by
  obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩ := h12
  have hlow : ∀ x ∈ R (A.erase 0), a₁ + a₂ ≤ x := by
    intro x hx
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_R.1 hx
    have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
    have hu' := mem_of_mem_erase hu; have hv' := mem_of_mem_erase hv
    have h1u := hmin1 u hu' hu0; have h1v := hmin1 v hv' hv0
    by_cases hua : u = a₁
    · have := hmin2 v hv' hv0 (by omega); omega
    · have := hmin2 u hu' hu0 hua; omega
  have hsub : insert a₁ (insert a₂ (R (A.erase 0))) ⊆ R A := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact mem_R.2 ⟨0, h0, x, ha1, by omega, by omega⟩
    · exact mem_R.2 ⟨0, h0, x, ha2, by omega, by omega⟩
    · exact R_mono (erase_subset 0 A) hx
  have h1 : a₂ ∉ R (A.erase 0) := fun h => by have := hlow _ h; omega
  have h2 : a₁ ∉ insert a₂ (R (A.erase 0)) := by
    simp only [mem_insert, not_or]; exact ⟨by omega, fun h => by have := hlow _ h; omega⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at this
  omega

end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL.S2
open Finset OMA.ShortSpanFL

private def card_R_le_choose (M : Finset ℕ) : (R M).card ≤ M.card.choose 2 := by
  classical
  have hsub : R M ⊆ (M.powersetCard 2).image (fun s => s.sum id) := by
    intro v hv
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hv
    refine mem_image.2 ⟨{a, b}, mem_powersetCard.2 ⟨?_, card_pair hab⟩, by simp [sum_pair hab]⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  calc (R M).card ≤ ((M.powersetCard 2).image (fun s => s.sum id)).card := card_le_card hsub
    _ ≤ (M.powersetCard 2).card := card_image_le
    _ = M.card.choose 2 := card_powersetCard 2 M

private def R_prefix_inter_suffix (A : Finset ℕ) {x y : ℕ} :
    R (A.filter (· ≤ x)) ∩ R (A.filter (y ≤ ·)) ⊆ R (A.filter (fun z => y ≤ z ∧ z ≤ x)) := by
  intro v hv
  obtain ⟨h1, h2⟩ := mem_inter.1 hv
  obtain ⟨p, hp, q, hq, hpq, hs⟩ := mem_R.1 h1
  obtain ⟨r, hr, s, hs', hrs, hs2⟩ := mem_R.1 h2
  simp only [mem_filter] at hp hq hr hs'
  by_cases hsx : s ≤ x ∧ r ≤ x
  · exact mem_R.2 ⟨r, mem_filter.2 ⟨hr.1, hr.2, hsx.2⟩, s, mem_filter.2 ⟨hs'.1, hs'.2, hsx.1⟩,
      hrs, hs2⟩
  · by_cases hpy : y ≤ p ∧ y ≤ q
    · exact mem_R.2 ⟨p, mem_filter.2 ⟨hp.1, hpy.1, hp.2⟩, q, mem_filter.2 ⟨hq.1, hpy.2, hq.2⟩,
        hpq, hs⟩
    · exfalso; omega

private def card_R_glue (A : Finset ℕ) (x y : ℕ) :
    (R (A.filter (· ≤ x))).card + (R (A.filter (y ≤ ·))).card ≤
      (R A).card + (R (A.filter (fun z => y ≤ z ∧ z ≤ x))).card := by
  have hU : R (A.filter (· ≤ x)) ∪ R (A.filter (y ≤ ·)) ⊆ R A :=
    union_subset (R_mono (filter_subset _ _)) (R_mono (filter_subset _ _))
  have h1 := card_le_card hU
  have h2 := card_union_add_card_inter (R (A.filter (· ≤ x))) (R (A.filter (y ≤ ·)))
  have h3 := card_le_card (R_prefix_inter_suffix A (x := x) (y := y))
  omega

private def gcd_suffix_of_HMax {A : Finset ℕ} {l p : ℕ} (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hmax : HMax A l) (hp : p ∈ A)
    (h3 : 3 ≤ (A.filter (p ≤ ·)).card) :
    ((A.filter (p ≤ ·)).image (· - p)).gcd id = 1 := by
  classical
  set d := ((A.filter (p ≤ ·)).image (· - p)).gcd id with hd
  have hcong : ∀ z ∈ A, p ≤ z → z ≡ p [MOD d] := by
    intro z hz hpz
    have : d ∣ z - p := gcd_dvd (mem_image.2 ⟨z, mem_filter.2 ⟨hz, hpz⟩, rfl⟩)
    exact ((Nat.modEq_iff_dvd' hpz).2 this).symm
  by_contra hd1
  set N := A.filter (fun z => ¬ z ≡ p [MOD d]) with hN
  have hNne : N.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hall : ∀ z ∈ A, z ≡ p [MOD d] := by
      intro z hz; by_contra h
      have : z ∈ N := mem_filter.2 ⟨hz, h⟩
      rw [hne] at this; simp at this
    apply hd1
    apply Nat.dvd_one.1
    rw [← hg]
    apply Finset.dvd_gcd
    intro z hz
    exact Nat.modEq_zero_iff_dvd.1 ((hall z hz).trans (hall 0 h0).symm)
  set m := N.max' hNne with hm
  have hmN : m ∈ N := max'_mem N hNne
  have hmA := (mem_filter.1 hmN).1
  have hmp : m < p := by
    by_contra h; exact (mem_filter.1 hmN).2 (hcong m hmA (by omega))
  have habove : 3 ≤ (A.filter (m < ·)).card := by
    refine le_trans h3 (card_le_card ?_)
    intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hmax m hmA habove)
  have hul := ne_of_mem_erase hu; have hvl := ne_of_mem_erase hv
  have hu' := mem_of_mem_erase hu; have hv' := mem_of_mem_erase hv
  have hul' := lt_of_le_of_ne (hle u hu') hul; have hvl' := lt_of_le_of_ne (hle v hv') hvl
  have hcongN : ∀ z ∈ A, m < z → z ≡ p [MOD d] := by
    intro z hz hmz
    by_contra h
    have := le_max' N z (mem_filter.2 ⟨hz, h⟩)
    omega
  have hu1 := hcongN u hu' (by omega)
  have hv1 := hcongN v hv' (by omega)
  have hl1 := hcong l hl (hle p hp)
  have hsum : m + p ≡ p + p [MOD d] := by
    have e1 : m + l ≡ m + p [MOD d] := Nat.ModEq.add_left m hl1
    have e2 : u + v ≡ p + p [MOD d] := Nat.ModEq.add hu1 hv1
    rw [show m + l = u + v by omega] at e1
    exact e1.symm.trans e2
  exact (mem_filter.1 hmN).2 (Nat.ModEq.add_right_cancel' p hsum)

private def factA (hF : F) (hG : G) (hP12 : P12) (hP630 : P6_30) : FactA := by
  classical
  intro A l a₂ hctx hBF hlow hgB hgP ha24
  obtain ⟨hk10, ⟨h0, hl, hle, hgcd⟩, hlarge, ⟨s, hs, hsl, hs4⟩, h12, hgen, hmax⟩ := hctx
  have h12' := h12
  obtain ⟨-, ha12, h1A, ha2, hmin1, hmin2⟩ := h12
  set k := A.card with hk
  have hpos : ∀ z ∈ A, z ≠ 0 → z ≠ 1 → a₂ ≤ z := fun z hz h0 h1 => hmin2 z hz h0 h1
  obtain ⟨a₃, ha3A, ha23, ha3min⟩ : ∃ a₃ ∈ A, a₂ < a₃ ∧ ∀ z ∈ A, a₂ < z → a₃ ≤ z := by
    have hne3 : (A.filter (a₂ < ·)).Nonempty := ⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hne3)
    exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (a₂ < ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
  have hbelow3 : ∀ z ∈ A, z < a₃ → z = 0 ∨ z = 1 ∨ z = a₂ := by
    intro z hz hz3
    by_contra h; push Not at h
    have := hpos z hz h.1 h.2.1
    have := ha3min z hz (by omega); omega
  have ha3v : a₃ = a₂ + 1 := by
    obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hgen a₃ ha3A (by omega) (by omega) (by omega))
    have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
    rcases hbelow3 u (mem_of_mem_erase hu) (by omega) with h | h | h <;>
    rcases hbelow3 v (mem_of_mem_erase hv) (by omega) with h' | h' | h' <;> omega
  obtain ⟨a₄, ha4A, ha34, ha4min⟩ : ∃ a₄ ∈ A, a₃ < a₄ ∧ ∀ z ∈ A, a₃ < z → a₄ ≤ z := by
    have hne4 : (A.filter (a₃ < ·)).Nonempty := ⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hne4)
    exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (a₃ < ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
  have hbelow4 : ∀ z ∈ A, z < a₄ → z = 0 ∨ z = 1 ∨ z = a₂ ∨ z = a₃ := by
    intro z hz hz4
    by_cases h : z < a₃
    · rcases hbelow3 z hz h with h | h | h <;> simp [h]
    · have : ¬ a₃ < z := fun h' => by have := ha4min z hz h'; omega
      right; right; right; omega
  have ha4v : a₄ ≤ 7 := by
    obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hgen a₄ ha4A (by omega) (by omega) (by omega))
    have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
    rcases hbelow4 u (mem_of_mem_erase hu) (by omega) with h | h | h | h <;>
    rcases hbelow4 v (mem_of_mem_erase hv) (by omega) with h' | h' | h' | h' <;> omega
  have hgood : ∀ j, 1 ≤ j → j ≤ 4 → j + 1 ≤ lowCount A j := by
    intro j hj1 hj4
    unfold lowCount
    have key : ∀ S : Finset ℕ, S ⊆ A → (∀ z ∈ S, z < 2 * j) → j + 1 ≤ S.card →
        j + 1 ≤ (A.filter (· < 2 * j)).card := by
      intro S hSA hS hc
      exact le_trans hc (card_le_card (fun z hz => mem_filter.2 ⟨hSA hz, hS z hz⟩))
    have hsub : ∀ S : Finset ℕ, S ⊆ {0, 1, a₂, a₃, a₄} → S ⊆ A := by
      intro S hS z hz
      have := hS hz; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1A
      · exact ha2
      · exact ha3A
      · exact ha4A
    interval_cases j
    · refine key {0, 1} (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) (by simp)
    · refine key {0, 1, a₂} (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
      rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
    · refine key {0, 1, a₂, a₃}
        (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_pair (by omega)]
    · refine key {0, 1, a₂, a₃, a₄}
        (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  have hbadk : lowCount A (k - 2) ≤ k - 2 := by
    unfold lowCount
    have hsub : A.filter (· < 2 * (k - 2)) ⊆ (A.erase l).erase s := by
      intro z hz; simp only [mem_filter] at hz
      exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hz.1⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨hsl, hs⟩), card_erase_of_mem hl] at this
    omega
  have hex : ∃ j, 1 ≤ j ∧ lowCount A j ≤ j := ⟨k - 2, by omega, hbadk⟩
  set t := Nat.find hex with ht
  have htspec : 1 ≤ t ∧ lowCount A t ≤ t := Nat.find_spec hex
  have htmin : ∀ j, 1 ≤ j → j < t → j + 1 ≤ lowCount A j := by
    intro j hj hjt
    have := Nat.find_min hex hjt
    push Not at this
    exact this hj
  have ht5 : 5 ≤ t := by
    by_contra h
    have := hgood t htspec.1 (by omega); omega
  have htk : t ≤ k - 2 := Nat.find_min' hex ⟨by omega, hbadk⟩
  have hlt : lowCount A t = t := by
    have h1 := htmin (t - 1) (by omega) (by omega)
    have h2 := lowCount_mono A (show t - 1 ≤ t by omega)
    have := htspec.2
    rw [show t - 1 + 1 = t by omega] at h1
    omega
  obtain ⟨x, hxA, hx2t, hxmin⟩ : ∃ x ∈ A, 2 * t ≤ x ∧ ∀ z ∈ A, 2 * t ≤ z → x ≤ z := by
    have hne : (A.filter (2 * t ≤ ·)).Nonempty := ⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hne)
    exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (2 * t ≤ ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
  set A1 := A.filter (· ≤ x) with hA1
  have hcut : ∀ c, c ≤ x → A.filter (· < c) = A1.filter (· < c) := by
    intro c hc; ext z; simp only [hA1, mem_filter]
    constructor
    · rintro ⟨hz, h⟩; exact ⟨⟨hz, by omega⟩, h⟩
    · rintro ⟨⟨hz, -⟩, h⟩; exact ⟨hz, h⟩
  have hA1eq : A1 = A.filter (· < 2 * t) ∪ {x} := by
    ext z; simp only [hA1, mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨hz, hzx⟩
      by_cases h : z < 2 * t
      · exact Or.inl ⟨hz, h⟩
      · right; have := hxmin z hz (by omega); omega
    · rintro (⟨hz, h⟩ | rfl)
      · exact ⟨hz, by omega⟩
      · exact ⟨hxA, le_rfl⟩
  have hA1card : A1.card = t + 1 := by
    rw [hA1eq, card_union_of_disjoint (by
      rw [disjoint_singleton_right]; simp only [mem_filter, not_and, not_lt]; intro _; omega),
      card_singleton]
    have := hlt; unfold lowCount at this; rw [this]
  have hLD1 : LocallyDense A1 := by
    intro i hi1 hi2
    rw [hA1card] at hi2
    rw [← hcut (2 * i) (by omega)]
    exact htmin i hi1 (by omega)
  have h1A1 : 1 ∈ A1 := mem_filter.2 ⟨h1A, by omega⟩
  have h0A1 : 0 ∈ A1 := mem_filter.2 ⟨h0, by omega⟩
  have hxA1 : x ∈ A1 := mem_filter.2 ⟨hxA, le_rfl⟩
  have hleA1 : ∀ z ∈ A1, z ≤ x := fun z hz => (mem_filter.1 hz).2
  have hNA1 : Normal A1 x := ⟨h0A1, hxA1, hleA1, Nat.dvd_one.1 (gcd_dvd h1A1)⟩
  have hFA1 := hF A1 x (by omega) hNA1
    (LD_of_LocallyDense h0A1 hxA1 hleA1 hLD1 (by rw [hA1card]; omega))
  rw [hA1card] at hFA1
  have hbase := card_R_erase_zero_add_two h0 h12'
  have hmemA : ∀ z, z ≤ x → (z ∈ A ↔ z ∈ A1) :=
    fun z hz => ⟨fun h => mem_filter.2 ⟨h, hz⟩, fun h => (mem_filter.1 h).1⟩
  by_cases heq : (R A1).card = 3 * (t + 1) - 7
  · -- equality: Theorem F's shapes
    have hsh := hFA1.2 heq
    have hfacts : 2 ∉ A1 ∧ 5 ∉ A1 ∧ 3 ∈ A1 ∧ 4 ∈ A1 ∧ (6 ∈ A1 ∨ A1 = {0, 1, 3, 4, 7, 10}) := by
      rcases hsh with ⟨hmod, hA⟩ | ⟨hmod, hA⟩
      · by_cases ht8 : 8 ≤ t
        · refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> rw [hA] <;>
            simp only [mem_union, mem_filter, mem_range, mem_Icc, and_true, Nat.reduceMod] <;> omega
        · have ht5' : t = 5 := by omega
          rw [hA, ht5']; decide
      · refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> rw [hA] <;>
          simp only [mem_union, mem_filter, mem_range, mem_Icc, and_true, Nat.reduceMod] <;> omega
    obtain ⟨h2n, h5n, h3m, h4m, h6⟩ := hfacts
    have h2nA : 2 ∉ A := fun h => h2n ((hmemA 2 (by omega)).1 h)
    have h5nA : 5 ∉ A := fun h => h5n ((hmemA 5 (by omega)).1 h)
    have ha2v : a₂ = 3 := by
      have : a₂ ≠ 2 := fun h => h2nA (h ▸ ha2)
      omega
    rcases h6 with h6 | hA1v
    · exfalso
      have h6A : 6 ∈ A := (hmemA 6 (by omega)).2 h6
      obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hgen 6 h6A (by omega) (by omega) (by omega))
      have hu' := mem_of_mem_erase hu; have hv' := mem_of_mem_erase hv
      have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
      have hu2 : u ≠ 2 := fun h => h2nA (h ▸ hu')
      have hv2 : v ≠ 2 := fun h => h2nA (h ▸ hv')
      have hu5 : u ≠ 5 := fun h => h5nA (h ▸ hu')
      have hv5 : v ≠ 5 := fun h => h5nA (h ▸ hv')
      omega
    · subst ha2v
      have h3A : 3 ∈ A := ha2
      have h4A : 4 ∈ A := (hmemA 4 (by omega)).2 (by rw [hA1v]; decide)
      have h7A : 7 ∈ A := (hmemA 7 (by omega)).2 (by rw [hA1v]; decide)
      have hr4 : (A.filter (· < 4)).card = 3 := by rw [hcut 4 (by omega), hA1v]; decide
      have hr7 : (A.filter (· < 7)).card = 4 := by rw [hcut 7 (by omega), hA1v]; decide
      rcases hP630 A l 1 3 4 7 (by omega) ⟨h0, hl, hle, hgcd⟩ h12' h4A hr4 h7A hr7
          (Or.inr ⟨rfl, le_rfl⟩) rfl hgen with hdone | h4
      · exact hdone
      · have hS1 : ∀ z ∈ A.erase 0, 1 ≤ z := fun z hz => by
          have := ne_of_mem_erase hz; omega
        set E := (A.erase 0).erase 1 with hE
        have hEA : ∀ z ∈ E, z ∈ A := fun z hz => mem_of_mem_erase (mem_of_mem_erase hz)
        have hE3 : ∀ z ∈ E, 3 ≤ z := by
          intro z hz
          exact hpos z (hEA z hz) (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)
        set B := (A.erase 0).image (· - 1) with hB
        set B0 := E.image (· - 1) with hB0
        set C := E.image (· - 3) with hC
        have hRB : (R B).card = (R (A.erase 0)).card := card_R_sub_const _ 1 hS1
        have hRB0 : (R B0).card = (R E).card :=
          card_R_sub_const _ 1 (fun z hz => by have := hE3 z hz; omega)
        have hRC : (R C).card = (R E).card := card_R_sub_const _ 3 hE3
        have hB0B : R B0 ⊆ R B := R_mono (image_subset_image (erase_subset 1 _))
        have hsd := card_sdiff_add_card_eq_card hB0B
        have hEcard : E.card = k - 2 := by
          rw [hE, card_erase_of_mem (mem_erase.2 ⟨by omega, h1A⟩), card_erase_of_mem h0]; omega
        have hCcard : C.card = k - 2 := by
          rw [hC, card_image_of_injOn (fun a ha b hb h => by
            have := hE3 a ha; have := hE3 b hb; omega), hEcard]
        have hlE : l ∈ E := mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hl⟩⟩
        have h3E : 3 ∈ E := mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, h3A⟩⟩
        have hl0C : l - 3 ∈ C := mem_image.2 ⟨l, hlE, rfl⟩
        by_cases hgC : C.gcd id = 1
        · have hNC : Normal C (l - 3) := ⟨mem_image.2 ⟨3, h3E, rfl⟩, hl0C, fun c hc => by
            obtain ⟨z, hz, rfl⟩ := mem_image.1 hc; have := hle z (hEA z hz); omega, hgC⟩
          have := hBF C (l - 3) (by omega) (by omega) (by omega) hNC (by omega)
          omega
        · have hgC0 : C.gcd id ≠ 0 := by
            intro h
            have := (Finset.gcd_eq_zero_iff.1 h) (l - 3) hl0C
            simp only [id] at this; omega
          have hmemB : ∀ b, b ∈ B ↔ b + 1 ∈ A := by
            intro b
            constructor
            · intro hb
              obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
              rw [Nat.sub_add_cancel (hS1 z hz)]; exact mem_of_mem_erase hz
            · intro hb
              exact mem_image.2 ⟨b + 1, mem_erase.2 ⟨by omega, hb⟩, by simp⟩
          have hBC : (B.erase 0).image (· - 2) = C := by
            ext z
            rw [hC]
            simp only [mem_image, mem_erase]
            constructor
            · rintro ⟨b, ⟨hb0, hb⟩, rfl⟩
              have hbA := (hmemB b).1 hb
              refine ⟨b + 1, mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hbA⟩⟩, by omega⟩
            · rintro ⟨a, ha, rfl⟩
              have := hE3 a ha
              have hA1' : a - 1 + 1 ∈ A := by rw [Nat.sub_add_cancel (by omega)]; exact hEA a ha
              refine ⟨a - 1, ⟨by omega, (hmemB _).2 hA1'⟩, by omega⟩
          have hBcard : B.card = k - 1 := by
            rw [hB, card_image_of_injOn (fun a ha b hb h => by
              have := hS1 a ha; have := hS1 b hb; omega), card_erase_of_mem h0]
          have hA12B : A12 B 2 3 := by
            refine ⟨by omega, by omega, (hmemB 2).2 h3A, (hmemB 3).2 h4A, ?_, ?_⟩
            · intro b hb hb0
              have := hpos (b + 1) ((hmemB b).1 hb) (by omega) (by omega); omega
            · intro b hb hb0 hb2
              have hbA := (hmemB b).1 hb
              by_contra hlt
              rcases hbelow3 (b + 1) hbA (by omega) with h | h | h <;> omega
          have hNB : Normal B (l - 1) := ⟨(hmemB 0).2 (by simpa using h1A),
            (hmemB _).2 (by rw [Nat.sub_add_cancel (by omega)]; exact hl),
            fun b hb => by have := hle _ ((hmemB b).1 hb); omega, hgB⟩
          have := (hP12 hG B (l - 1) 2 3 (by omega) hNB hA12B).2 (Or.inl (by rw [hBC]; omega))
          omega
  · have hR1 : 3 * (t + 1) - 6 ≤ (R A1).card := by have := hFA1.1; omega
    have hglue : ∀ y n : ℕ, y ∈ A → y ≤ x →
        (A.filter (fun z => y ≤ z ∧ z ≤ x)).card ≤ n →
        3 ≤ (A.filter (y ≤ ·)).card → (A.filter (y ≤ ·)).card < k →
        (A.filter (y ≤ ·)).card ≠ 7 → 2 * (A.filter (y ≤ ·)).card ≤ l - y + 2 →
        (R A1).card + (3 * (A.filter (y ≤ ·)).card - 7) ≤ (R A).card + n.choose 2 := by
      intro y n hyA hyx hMn h3 hlt' h7 h2
      set A2 := A.filter (y ≤ ·) with hA2
      have hA2y : ∀ z ∈ A2, y ≤ z := fun z hz => (mem_filter.1 hz).2
      set D := A2.image (· - y) with hD
      have hDcard : D.card = A2.card := card_image_of_injOn (fun a ha b hb h => by
        have := hA2y a ha; have := hA2y b hb; omega)
      have hRD : (R D).card = (R A2).card := card_R_sub_const A2 y hA2y
      have hgD : D.gcd id = 1 := gcd_suffix_of_HMax h0 hl hle hgcd hmax hyA h3
      have hlA2 : l ∈ A2 := mem_filter.2 ⟨hl, hle y hyA⟩
      have hNorm : Normal D (l - y) := ⟨mem_image.2 ⟨y, mem_filter.2 ⟨hyA, le_rfl⟩, by simp⟩,
        mem_image.2 ⟨l, hlA2, rfl⟩, fun d hd => by
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hd; have := hle z (mem_filter.1 hz).1; omega, hgD⟩
      have hBFD := hBF D (l - y) (by omega) (by omega) (by omega) hNorm (by omega)
      have hglue0 := card_R_glue A x y
      rw [← hA1, ← hA2] at hglue0
      have hRM := card_R_le_choose (A.filter (fun z => y ≤ z ∧ z ≤ x))
      have hch := Nat.choose_le_choose 2 hMn
      rw [hDcard, hRD] at hBFD
      omega
    set L0 := A.filter (· < 2 * t) with hL0
    have hL0card : L0.card = t := by have := hlt; unfold lowCount at this; exact this
    have hL0ne : L0.Nonempty := card_pos.1 (by omega)
    obtain ⟨p1, hp1L, hp1max⟩ : ∃ p ∈ L0, ∀ z ∈ L0, z ≤ p :=
      ⟨_, max'_mem _ hL0ne, fun z hz => le_max' _ z hz⟩
    have hL1ne : (L0.erase p1).Nonempty := card_pos.1 (by rw [card_erase_of_mem hp1L]; omega)
    obtain ⟨p2, hp2L, hp2max⟩ : ∃ p ∈ L0.erase p1, ∀ z ∈ L0.erase p1, z ≤ p :=
      ⟨_, max'_mem _ hL1ne, fun z hz => le_max' _ z hz⟩
    have hL2ne : ((L0.erase p1).erase p2).Nonempty :=
      card_pos.1 (by rw [card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega)
    obtain ⟨p3, hp3L, hp3max⟩ : ∃ p ∈ (L0.erase p1).erase p2, ∀ z ∈ (L0.erase p1).erase p2, z ≤ p :=
      ⟨_, max'_mem _ hL2ne, fun z hz => le_max' _ z hz⟩
    have hp1 := mem_filter.1 hp1L
    have hp2 := mem_filter.1 (mem_of_mem_erase hp2L)
    have hp3 := mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hp3L))
    have hp21 : p2 < p1 :=
      lt_of_le_of_ne (hp1max p2 (mem_of_mem_erase hp2L)) (ne_of_mem_erase hp2L)
    have hp32 : p3 < p2 :=
      lt_of_le_of_ne (hp2max p3 (mem_of_mem_erase hp3L)) (ne_of_mem_erase hp3L)
    have hb2 : ∀ z ∈ A, z < 2 * t → z ≠ p1 → z ≠ p2 → z < p2 := by
      intro z hz h2t h1 h2
      have := hp2max z (mem_erase.2 ⟨h1, mem_filter.2 ⟨hz, h2t⟩⟩); omega
    have hb3 : ∀ z ∈ A, z < 2 * t → z ≠ p1 → z ≠ p2 → z ≠ p3 → z < p3 := by
      intro z hz h2t h1 h2 h3
      have := hp3max z (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_filter.2 ⟨hz, h2t⟩⟩⟩); omega
    have hcnt2 : (A.filter (· < p2)).card = t - 2 := by
      have : A.filter (· < p2) = (L0.erase p1).erase p2 := by
        ext z; simp only [hL0, mem_filter, mem_erase]
        constructor
        · rintro ⟨hz, h⟩; exact ⟨by omega, by omega, hz, by omega⟩
        · rintro ⟨h2, h1, hz, h⟩; exact ⟨hz, hb2 z hz h h1 h2⟩
      rw [this, card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega
    have hcnt3 : (A.filter (· < p3)).card = t - 3 := by
      have : A.filter (· < p3) = ((L0.erase p1).erase p2).erase p3 := by
        ext z; simp only [hL0, mem_filter, mem_erase]
        constructor
        · rintro ⟨hz, h⟩; exact ⟨by omega, by omega, by omega, hz, by omega⟩
        · rintro ⟨h3, h2, h1, hz, h⟩; exact ⟨hz, hb3 z hz h h1 h2 h3⟩
      rw [this, card_erase_of_mem hp3L, card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega
    have hsuf : ∀ y, (A.filter (y ≤ ·)).card + (A.filter (· < y)).card = k := by
      intro y
      have h := card_filter_add_card_filter_not (s := A) (p := (· < y))
      have he : A.filter (fun z => ¬ z < y) = A.filter (y ≤ ·) := by
        ext z; simp only [mem_filter, not_lt]
      rw [he] at h; omega
    have hp2b : p2 < 2 * (t - 2) := by
      by_contra h
      have hg := htmin (t - 2) (by omega) (by omega)
      unfold lowCount at hg
      have := card_le_card (show A.filter (· < 2 * (t - 2)) ⊆ A.filter (· < p2) by
        intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
      omega
    have hp3b : p3 < 2 * (t - 3) := by
      by_contra h
      have hg := htmin (t - 3) (by omega) (by omega)
      unfold lowCount at hg
      have := card_le_card (show A.filter (· < 2 * (t - 3)) ⊆ A.filter (· < p3) by
        intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
      omega
    have hover : ∀ z ∈ A, p3 ≤ z → z ≤ x → z = p3 ∨ z = p2 ∨ z = p1 ∨ z = x := by
      intro z hz h1 h2
      by_cases h : z < 2 * t
      · by_contra hc; push Not at hc
        have := hb3 z hz h hc.2.2.1 hc.2.1 hc.1; omega
      · have := hxmin z hz (by omega); right; right; right; omega
    by_cases htk5 : t + 5 = k
    · -- cut at p3: suffix of size 8, overlap of four
      have hM : (A.filter (fun z => p3 ≤ z ∧ z ≤ x)).card ≤ 4 := by
        calc _ ≤ ({p3, p2, p1, x} : Finset ℕ).card := card_le_card (by
              intro z hz; obtain ⟨hz, h1, h2⟩ := by simpa only [mem_filter] using hz
              simp only [mem_insert, mem_singleton]; exact hover z hz h1 h2)
          _ ≤ 4 := card_le_four
      have h8 := hsuf p3
      have := hglue p3 4 hp3.1 (by omega) hM (by omega) (by omega) (by omega) (by omega)
      have hc : (4 : ℕ).choose 2 = 6 := by decide
      omega
    · -- cut at p2: overlap of three
      have hM : (A.filter (fun z => p2 ≤ z ∧ z ≤ x)).card ≤ 3 := by
        calc _ ≤ ({p2, p1, x} : Finset ℕ).card := card_le_card (by
              intro z hz; obtain ⟨hz, h1, h2⟩ := by simpa only [mem_filter] using hz
              simp only [mem_insert, mem_singleton]
              rcases hover z hz (by omega) h2 with h | h | h | h
              · omega
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h))
          _ ≤ 3 := card_le_three
      have h8 := hsuf p2
      have := hglue p2 3 hp2.1 (by omega) hM (by omega) (by omega) (by omega) (by omega)
      have hc : (3 : ℕ).choose 2 = 3 := by decide
      omega

end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL.S2
open Finset OMA.ShortSpanFL

private def exists_A12 {A : Finset ℕ} (h0 : 0 ∈ A) (h3 : 3 ≤ A.card) : ∃ a₁ a₂, A12 A a₁ a₂ := by
  classical
  have hne1 : (A.erase 0).Nonempty := card_pos.1 (by rw [card_erase_of_mem h0]; omega)
  set a₁ := (A.erase 0).min' hne1
  have ha1 := min'_mem _ hne1
  have hne2 : ((A.erase 0).erase a₁).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem ha1, card_erase_of_mem h0]; omega)
  set a₂ := ((A.erase 0).erase a₁).min' hne2
  have ha2 := min'_mem _ hne2
  refine ⟨a₁, a₂, Nat.pos_of_ne_zero (ne_of_mem_erase ha1), ?_, mem_of_mem_erase ha1,
    mem_of_mem_erase (mem_of_mem_erase ha2), ?_, ?_⟩
  · exact lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase ha2)) (ne_of_mem_erase ha2).symm
  · intro a ha ha0; exact min'_le _ a (mem_erase.2 ⟨ha0, ha⟩)
  · intro a ha ha0 ha1'; exact min'_le _ a (mem_erase.2 ⟨ha1', mem_erase.2 ⟨ha0, ha⟩⟩)

private def gcd_ne_zero_of_mem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (hx0 : x ≠ 0) : S.gcd id ≠ 0 := by
  intro h; exact hx0 ((Finset.gcd_eq_zero_iff.1 h) x hx)

private def engine_setup (hG : G) (hP12 : P12) :
    ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → Normal A l → 2 * A.card ≤ l + 2 →
      (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) → BF A.card →
      3 * A.card - 7 ≤ (R A).card ∨
        ∃ a₁ a₂, EngineCtx A l a₁ a₂ ∧ 2 * A.card + a₁ ≤ l + 4 ∧
          ((A.erase 0).image (· - a₁)).gcd id = 1 ∧ (A.erase l).gcd id = 1 := by
  classical
  intro A l hk hN hlarge hsec hBF
  obtain ⟨h0, hl, hle, hgcd⟩ := hN
  set k := A.card with hk'
  obtain ⟨a₁, a₂, h12⟩ := exists_A12 h0 (by omega)
  have h12' := h12
  obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩ := h12
  have hP := hP12 hG A l a₁ a₂ (by omega) ⟨h0, hl, hle, hgcd⟩ h12'
  by_cases hi : l + 4 < 2 * k + a₁
  · exact Or.inl (hP.1 hlarge hi)
  have hSa : ∀ x ∈ A.erase 0, a₁ ≤ x :=
    fun x hx => hmin1 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hl0 : l ≠ 0 := by omega
  have hgB0 : ((A.erase 0).image (· - a₁)).gcd id ≠ 0 :=
    gcd_ne_zero_of_mem (mem_image.2 ⟨l, mem_erase.2 ⟨hl0, hl⟩, rfl⟩)
      (by have := hle a₂ ha2; omega)
  have hgP0 : (A.erase l).gcd id ≠ 0 :=
    gcd_ne_zero_of_mem (mem_erase.2 ⟨by have := hle a₂ ha2; omega, ha1⟩) (by omega)
  by_cases hgB : ((A.erase 0).image (· - a₁)).gcd id = 1
  swap
  · exact Or.inl (by have := hP.2 (Or.inl (by omega)); omega)
  by_cases hgP : (A.erase l).gcd id = 1
  swap
  · exact Or.inl (by have := hP.2 (Or.inr (by omega)); omega)
  obtain ⟨s, hs, hsl, hs4⟩ := hsec
  set P := A.erase l with hPdef
  have hPcard : P.card = k - 1 := card_erase_of_mem hl
  have hsl' : s < l := lt_of_le_of_ne (hle s hs) hsl
  obtain ⟨m, hmP, hmmax⟩ : ∃ m ∈ P, ∀ z ∈ P, z ≤ m :=
    ⟨_, max'_mem P ⟨s, mem_erase.2 ⟨hsl, hs⟩⟩, fun z hz => le_max' P z hz⟩
  have hsm := hmmax s (mem_erase.2 ⟨hsl, hs⟩)
  have hml : m < l := lt_of_le_of_ne (hle m (mem_of_mem_erase hmP)) (ne_of_mem_erase hmP)
  have hBFP := hBF P m (by omega) (by omega) (by omega)
    ⟨mem_erase.2 ⟨hl0.symm, h0⟩, hmP, hmmax, hgP⟩ (by omega)
  rw [hPcard] at hBFP
  obtain ⟨m₂, hm2P, hm2max⟩ : ∃ m₂ ∈ P.erase m, ∀ z ∈ P.erase m, z ≤ m₂ :=
    ⟨_, max'_mem _ (card_pos.1 (by rw [card_erase_of_mem hmP]; omega)),
      fun z hz => le_max' _ z hz⟩
  have hm21 : m₂ < m := lt_of_le_of_ne (hmmax m₂ (mem_of_mem_erase hm2P)) (ne_of_mem_erase hm2P)
  have hRPmax : ∀ v ∈ R P, v ≤ m + m₂ := by
    intro v hv
    obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_R.1 hv
    have := hmmax u hu; have := hmmax w hw
    by_cases hum : u = m
    · have := hm2max w (mem_erase.2 ⟨by omega, hw⟩); omega
    · have := hm2max u (mem_erase.2 ⟨hum, hu⟩); omega
  have hm2A : m₂ ∈ A := mem_of_mem_erase (mem_of_mem_erase hm2P)
  have hmA : m ∈ A := mem_of_mem_erase hmP
  have hHMax : HMax A l ∨ 3 * k - 7 ≤ (R A).card := by
    by_cases hall : HMax A l
    · exact Or.inl hall
    · right
      unfold HMax at hall
      push Not at hall
      obtain ⟨u, hu, h3, hnot⟩ := hall
      have hum : u < m₂ := by
        by_contra h
        have hsub : A.filter (u < ·) ⊆ {m, l} := by
          intro z hz
          simp only [mem_filter] at hz
          simp only [mem_insert, mem_singleton]
          by_cases hzl : z = l
          · exact Or.inr hzl
          · have := hmmax z (mem_erase.2 ⟨hzl, hz.1⟩)
            by_cases hzm : z = m
            · exact Or.inl hzm
            · have := hm2max z (mem_erase.2 ⟨hzm, mem_erase.2 ⟨hzl, hz.1⟩⟩); omega
        have := card_le_card hsub
        have := card_le_two (a := m) (b := l); omega
      have hsub : R P ∪ {l + u, l + m₂, l + m} ⊆ R A := by
        intro v hv
        rcases mem_union.1 hv with h | h
        · exact R_mono (erase_subset l A) h
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact mem_R.2 ⟨l, hl, u, hu, by omega, rfl⟩
          · exact mem_R.2 ⟨l, hl, m₂, hm2A, by omega, rfl⟩
          · exact mem_R.2 ⟨l, hl, m, hmA, by omega, rfl⟩
      have hdisj : Disjoint (R P) {l + u, l + m₂, l + m} := by
        rw [disjoint_right]
        intro v hv hvP
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hnot hvP
        · have := hRPmax _ hvP; omega
        · have := hRPmax _ hvP; omega
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp; omega),
        card_pair (by omega)] at this
      omega
  rcases hHMax with hHMax | hdone
  swap
  · exact Or.inl hdone
  set B := (A.erase 0).image (· - a₁) with hB
  have hBcard : B.card = k - 1 := by
    rw [hB, card_image_of_injOn (fun x hx y hy h => by
      have := hSa x hx; have := hSa y hy; omega), card_erase_of_mem h0]
  have hRB : (R B).card = (R (A.erase 0)).card := card_R_sub_const _ a₁ hSa
  have hla1 : a₁ ≤ l := hle a₁ ha1
  have hBF2 := hBF B (l - a₁) (by omega) (by omega) (by omega)
    ⟨mem_image.2 ⟨a₁, mem_erase.2 ⟨by omega, ha1⟩, by simp⟩,
     mem_image.2 ⟨l, mem_erase.2 ⟨hl0, hl⟩, rfl⟩,
     fun b hb => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hb; have := hle z (mem_of_mem_erase hz); omega,
     hgB⟩ (by omega)
  rw [hBcard, hRB] at hBF2
  by_cases hgen : GenI A a₁ a₂
  · exact Or.inr ⟨a₁, a₂, ⟨hk, ⟨h0, hl, hle, hgcd⟩, hlarge, ⟨s, hs, hsl, hs4⟩, h12', hgen, hHMax⟩,
      by omega, hgB, hgP⟩
  · left
    unfold GenI at hgen
    push Not at hgen
    obtain ⟨u, hu, hu0, hu1, hu2, hnot⟩ := hgen
    have hlow : ∀ v ∈ R (A.erase 0), a₁ + a₂ ≤ v := by
      intro v hv
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_R.1 hv
      have hx0 := ne_of_mem_erase hx; have hy0 := ne_of_mem_erase hy
      have h1x := hmin1 x (mem_of_mem_erase hx) hx0; have h1y := hmin1 y (mem_of_mem_erase hy) hy0
      by_cases hxa : x = a₁
      · have := hmin2 y (mem_of_mem_erase hy) hy0 (by omega); omega
      · have := hmin2 x (mem_of_mem_erase hx) hx0 hxa; omega
    have hsub : R (A.erase 0) ∪ {a₁, a₂, u} ⊆ R A := by
      intro v hv
      rcases mem_union.1 hv with h | h
      · exact R_mono (erase_subset 0 A) h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h <;> rw [h]
        · exact mem_R.2 ⟨0, h0, a₁, ha1, by omega, by omega⟩
        · exact mem_R.2 ⟨0, h0, a₂, ha2, by omega, by omega⟩
        · exact mem_R.2 ⟨0, h0, u, hu, by omega, by omega⟩
    have hdisj : Disjoint (R (A.erase 0)) {a₁, a₂, u} := by
      rw [disjoint_right]
      intro v hv hvR
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h <;> rw [h] at hvR
      · have := hlow _ hvR; omega
      · have := hlow _ hvR; omega
      · exact hnot hvR
    have hu2' := hmin2 u hu hu0 hu1
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp; omega),
      card_pair (by omega)] at this
    omega

end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL.S2
open Finset

private abbrev entry (A : Finset ℕ) : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl

private def entry_mem (A : Finset ℕ) (i : Fin A.card) : entry A i∈A :=
  orderEmbOfFin_mem _ _ _

private def exists_entry {A : Finset ℕ} {x : ℕ} (hx : x∈A) : ∃ i, entry A i=x := by
  have h : x∈Set.range (entry A) := by rwa [range_orderEmbOfFin]
  exact h

private def card_below_entry (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (· < entry A i)).card=i.val := by
  have heq : A.filter (· < entry A i)=(Iio i).map (entry A).toEmbedding := by
    ext x
    simp only [mem_filter,mem_map,mem_Iio]
    constructor
    · rintro ⟨hx,he⟩
      obtain ⟨j,rfl⟩ := exists_entry hx
      exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨entry_mem A j,(entry A).strictMono hj⟩
  rw [heq,card_map,Fin.card_Iio]

private def card_above_entry (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (entry A i < ·)).card=A.card-(i.val+1) := by
  have heq : A.filter (entry A i < ·)=(Ioi i).map (entry A).toEmbedding := by
    ext x
    simp only [mem_filter,mem_map,mem_Ioi]
    constructor
    · rintro ⟨hx,he⟩
      obtain ⟨j,rfl⟩ := exists_entry hx
      exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨entry_mem A j,(entry A).strictMono hj⟩
  rw [heq,card_map,Fin.card_Ioi]
  omega

private def local_dense_of_LD {A : Finset ℕ} {l : ℕ} (hA : Normal A l) (hd : LD A l) :
    LocallyDense A := by
  intro i hi hk
  let j : Fin A.card := ⟨i,by omega⟩
  have ha := entry_mem A j
  have hc := card_below_entry A j
  have hcu := card_above_entry A j
  have hnon0 : entry A j≠0 := by
    intro he
    simp [he,j] at hc
    omega
  have hnmax : entry A j≠l := by
    intro he
    have hnone : A.filter (l<·)=∅ := by
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      intro ⟨hx,hx'⟩
      exact (not_lt_of_ge (hA.2.2.1 x hx)) hx'
    rw [he,hnone,card_empty] at hcu
    dsimp [j] at hcu
    omega
  have hh := hd.1 (entry A j) ha hnon0 hnmax
  rw [hc] at hh
  dsimp [j] at hh hc
  have hsub : insert (entry A j) (A.filter (· < entry A j)) ⊆ A.filter (·<2*i) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨ha,hh⟩
    · obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hx'.trans hh⟩
  have hcard := card_le_card hsub
  rwa [card_insert_of_notMem (by simp),hc] at hcard

private def dense_data {A : Finset ℕ} {l : ℕ} (hk : 3≤A.card) (hA : Normal A l) (hd : LD A l) :
    DensePrefix (A.erase l) ∧ 0∈A.erase l ∧ 2*(A.erase l).card≤l ∧
      (∀ x∈A.erase l, x<2*(A.erase l).card-2) := by
  have hden := densePrefix_erase hA.2.1 hd.2 (local_dense_of_LD hA hd)
  have hc := card_erase_of_mem hA.2.1
  have hpos : 2≤(A.erase l).card := by omega
  refine ⟨hden,mem_erase.mpr ⟨by have := hd.2; omega,hA.1⟩,by have := hd.2; omega,?_⟩
  intro x hx
  have hcnt := hden ((A.erase l).card-1) (by omega) (by omega)
  have he : (A.erase l).filter (· < 2*((A.erase l).card-1))=A.erase l :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hh := (mem_filter.mp (show x∈(A.erase l).filter (· < 2*((A.erase l).card-1)) by rwa [he])).2
  omega

end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL.S2
open Finset

private def atRank (A : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i<A.card then entry A ⟨i,h⟩ else 0

private def atRank_eq {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    atRank A i=entry A ⟨i,hi⟩ := dif_pos hi

private def atRank_mem {A : Finset ℕ} {i : ℕ} (hi : i<A.card) : atRank A i ∈ A := by
  rw [atRank_eq hi]
  exact entry_mem _ _

private def atRank_strict {A : Finset ℕ} {i j : ℕ} (hj : j<A.card) (hij : i<j) :
    atRank A i<atRank A j := by
  rw [atRank_eq (hij.trans hj),atRank_eq hj]
  exact (entry A).strictMono hij

private def atRank_rank {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    (A.filter (·<atRank A i)).card=i := by
  rw [atRank_eq hi]
  exact card_below_entry A _

private def atRank_above {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    (A.filter (atRank A i<·)).card=A.card-(i+1) := by
  rw [atRank_eq hi]
  exact card_above_entry A _

private def exists_atRank {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    ∃ i<A.card, atRank A i=x := by
  obtain ⟨i,hi⟩ := exists_entry hx
  exact ⟨i.val,i.isLt,by simpa only [atRank_eq i.isLt] using hi⟩
end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL.S2
open Finset

private def atRank_zero_of_mem {A : Finset ℕ} (h0 : 0 ∈ A) : atRank A 0=0 := by
  obtain ⟨i,hi,he⟩ := exists_atRank h0
  by_cases hiz : i=0
  · simpa only [hiz] using he
  have hlt := atRank_strict hi (show 0 < i by omega)
  omega

private def atRank_max_of_mem {A : Finset ℕ} {L : ℕ} (hL : L ∈ A)
    (hmax : ∀ a ∈ A,a ≤ L) : atRank A (A.card-1)=L := by
  obtain ⟨i,hi,he⟩ := exists_atRank hL
  have hk : 0 < A.card := card_pos.mpr ⟨L,hL⟩
  by_cases hij : i=A.card-1
  · simpa only [hij] using he
  have hl := atRank_strict (A:=A) (show A.card-1 < A.card by omega) (show i < A.card-1 by omega)
  have hu := hmax _ (atRank_mem (show A.card-1 < A.card by omega))
  omega

private def atRank_le_of_le {A : Finset ℕ} {i j : ℕ} (hj : j < A.card) (hij : i ≤ j) :
    atRank A i ≤ atRank A j := by
  rcases lt_or_eq_of_le hij with h | rfl
  · exact (atRank_strict hj h).le
  · exact le_rfl

private def A12_atRank {A : Finset ℕ} (hk : 3 ≤ A.card) (h0 : 0 ∈ A) :
    A12 A (atRank A 1) (atRank A 2) := by
  have hz := atRank_zero_of_mem h0
  have hp := atRank_strict (A:=A) (by omega : 1 < A.card) (by decide : 0<1)
  refine ⟨by omega,atRank_strict (by omega) (by decide),atRank_mem (by omega),atRank_mem (by omega),?_,?_⟩
  · intro x hx hn
    obtain ⟨i,hi,rfl⟩ := exists_atRank hx
    have hip : 1 ≤ i := by
      by_contra! h
      have he : i=0 := by omega
      exact hn (by simpa only [he] using hz)
    exact atRank_le_of_le hi hip
  · intro x hx hn hn₁
    obtain ⟨i,hi,rfl⟩ := exists_atRank hx
    have hip : 2 ≤ i := by
      by_contra! h
      have he : i=0 ∨ i=1 := by omega
      rcases he with he | he
      · exact hn (by simpa only [he] using hz)
      · exact hn₁ (by rw [he])
    exact atRank_le_of_le hi hip

private def A12_eq_atRank {A : Finset ℕ} {a₁ a₂ : ℕ} (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (h : A12 A a₁ a₂) : a₁=atRank A 1 ∧ a₂=atRank A 2 := by
  have h' := A12_atRank hk h0
  have h₁ := h.2.2.2.2.1 _ h'.2.2.1 (by have := h'.1; omega)
  have h₁' := h'.2.2.2.2.1 _ h.2.2.1 (by have := h.1; omega)
  have he : a₁=atRank A 1 := by omega
  have h₂ := h.2.2.2.2.2 _ h'.2.2.2.1 (by have := h'.2.1; have := h'.1; omega)
    (by have := h'.2.1; omega)
  have h₂' := h'.2.2.2.2.2 _ h.2.2.2.1 (by have := h.2.1; have := h.1; omega)
    (by have := h.2.1; omega)
  exact ⟨he,by omega⟩
end OMA.ShortSpanFL.S2

namespace OMA.ShortSpanFL.S2
open Finset OMA.ShortSpanFL

private def dvd_gcd_of_shift {A : Finset ℕ} {a₁ d : ℕ} (hS : ∀ x ∈ A.erase 0, a₁ ≤ x)
    (hd : ∀ x ∈ A.erase 0, d ∣ x - a₁) (h1 : d ∣ a₁) : d ∣ A.gcd id := by
  apply Finset.dvd_gcd
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxe : x ∈ A.erase 0 := mem_erase.2 ⟨hx0, hx⟩
    have := (Nat.dvd_add_right h1).2 (hd x hxe)
    rwa [Nat.add_sub_cancel' (hS x hxe)] at this

private def p12 : P12 := by
  classical
  intro hG A l a₁ a₂ hk ⟨h0, hl, hle, hgcd⟩ ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩
  have hSa : ∀ x ∈ A.erase 0, a₁ ≤ x :=
    fun x hx => hmin1 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hl0 : l ≠ 0 := by intro h; have := hle a₁ ha1; omega
  have ha1l : a₁ ≤ l := hle a₁ ha1
  refine ⟨fun hlarge hsmall => ?_, fun hdiv => ?_⟩
  · -- (i) reflection and G
    set As := A.image (l - ·) with hAs
    have hinj : Set.InjOn (l - ·) ↑A := by
      intro x hx y hy h; have := hle x hx; have := hle y hy; simp only at h; omega
    have hcard : As.card = A.card := card_image_of_injOn hinj
    have hR := card_R_reflect A l hle
    have hgs : As.gcd id = 1 := by
      apply Nat.dvd_one.1
      rw [← hgcd]
      apply Finset.dvd_gcd
      intro a ha
      have h1 : As.gcd id ∣ l - 0 := gcd_dvd (mem_image.2 ⟨0, h0, rfl⟩)
      have h2 : As.gcd id ∣ l - a := gcd_dvd (mem_image.2 ⟨a, ha, rfl⟩)
      have := Nat.dvd_sub h1 h2
      rwa [Nat.sub_zero, Nat.sub_sub_self (hle a ha)] at this
    have hsec : ∀ b ∈ As, b ≠ l → b + 4 < 2 * As.card := by
      intro b hb hbl
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      have ha0 : a ≠ 0 := by intro h; apply hbl; simp [h]
      have := hmin1 a ha ha0; rw [hcard]; omega
    have := hG As l (by omega) ⟨mem_image.2 ⟨l, hl, by simp⟩, mem_image.2 ⟨0, h0, by simp⟩,
      fun b hb => by obtain ⟨a, -, rfl⟩ := mem_image.1 hb; omega, hgs⟩ (by omega) hsec
    rw [hcard, hR] at this; exact this
  · rcases hdiv with hdiv | hdiv
    · -- (ii)
      set d := ((A.erase 0).image (· - a₁)).gcd id with hd
      have hdx : ∀ x ∈ A.erase 0, d ∣ x - a₁ := fun x hx => gcd_dvd (mem_image.2 ⟨x, hx, rfl⟩)
      set X := (A.erase 0).erase a₁ with hX
      set Y := X.erase l with hY
      have hXmem : ∀ x ∈ X, a₂ ≤ x := fun x hx =>
        hmin2 x (mem_of_mem_erase (mem_of_mem_erase hx)) (ne_of_mem_erase (mem_of_mem_erase hx))
          (ne_of_mem_erase hx)
      have hdisj1 : Disjoint (A.erase 0) (X.image (a₁ + ·)) := by
        rw [disjoint_left]
        intro a ha hax
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hax
        have hxe : x ∈ A.erase 0 := mem_of_mem_erase hx
        have hdvd1 := hdx _ ha
        have hdvd2 := hdx _ hxe
        rw [Nat.add_sub_cancel_left] at hdvd1
        have hd1 : d ∣ a₁ := by
          have := Nat.dvd_sub hdvd1 hdvd2
          rwa [Nat.sub_sub_self (hSa x hxe)] at this
        have := dvd_gcd_of_shift hSa hdx hd1
        rw [hgcd] at this
        have : d = 1 := Nat.dvd_one.1 this
        omega
      have hdisj2 : Disjoint (A.erase 0 ∪ X.image (a₁ + ·)) (Y.image (l + ·)) := by
        rw [disjoint_left]
        intro a ha hay
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hay
        have hyX := mem_of_mem_erase hy
        have := hXmem y hyX
        rcases mem_union.1 ha with h | h
        · have := hle _ (mem_of_mem_erase h); omega
        · obtain ⟨x, hx, hxe⟩ := mem_image.1 h
          have := hle x (mem_of_mem_erase (mem_of_mem_erase hx))
          have hyl := ne_of_mem_erase hy
          have := hle y (mem_of_mem_erase (mem_of_mem_erase hyX))
          omega
      have hsub : (A.erase 0 ∪ X.image (a₁ + ·)) ∪ Y.image (l + ·) ⊆ R A := by
        intro s hs
        rcases mem_union.1 hs with h | h
        · rcases mem_union.1 h with h | h
          · exact mem_R.2 ⟨0, h0, s, mem_of_mem_erase h, (ne_of_mem_erase h).symm, by omega⟩
          · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
            exact mem_R.2 ⟨a₁, ha1, x, mem_of_mem_erase (mem_of_mem_erase hx),
              (ne_of_mem_erase hx).symm, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
          exact mem_R.2 ⟨l, hl, y, mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hy)),
            (ne_of_mem_erase hy).symm, rfl⟩
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
        card_image_of_injective _ (add_right_injective a₁),
        card_image_of_injective _ (add_right_injective l)] at h1
      have hla2 := hle a₂ ha2
      have hlX : l ∈ X := mem_erase.2 ⟨by omega, mem_erase.2 ⟨hl0, hl⟩⟩
      have hcX : X.card = A.card - 2 := by
        rw [hX, card_erase_of_mem (mem_erase.2 ⟨by omega, ha1⟩), card_erase_of_mem h0]; omega
      rw [hY, card_erase_of_mem hlX, hcX, card_erase_of_mem h0] at h1
      omega
    · -- (iii)
      set d := (A.erase l).gcd id with hd
      have hdisj : Disjoint (R (A.erase l)) ((A.erase l).image (l + ·)) := by
        rw [disjoint_left]
        intro s hs hsl
        obtain ⟨u, hu, v, hv, -, rfl⟩ := mem_R.1 hs
        obtain ⟨y, hy, hyl⟩ := mem_image.1 hsl
        have hdl : d ∣ l := by
          have h1 : d ∣ u + v := dvd_add (gcd_dvd hu) (gcd_dvd hv)
          have h2 : d ∣ y := gcd_dvd hy
          rw [← hyl] at h1
          exact (Nat.dvd_add_left h2).1 h1
        have : d ∣ A.gcd id := by
          apply Finset.dvd_gcd
          intro a ha
          by_cases hal : a = l
          · rw [hal]; exact hdl
          · exact gcd_dvd (mem_erase.2 ⟨hal, ha⟩)
        rw [hgcd] at this; have := Nat.dvd_one.1 this; omega
      have hsub : R (A.erase l) ∪ (A.erase l).image (l + ·) ⊆ R A := by
        intro s hs
        rcases mem_union.1 hs with h | h
        · exact R_mono (erase_subset l A) h
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
          exact mem_R.2 ⟨l, hl, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm, rfl⟩
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective l),
        card_erase_of_mem hl] at h1
      have h2 := card_R_ge (A.erase l) (by rw [card_erase_of_mem hl]; omega)
      rw [card_erase_of_mem hl] at h2
      omega

end OMA.ShortSpanFL.S2

namespace OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H1_R1

open Finset OMA.ShortSpanFL OMA.ShortSpanFL.S2

private def translatedRank (A : Finset ℕ) (a₁ j : ℕ) : ℕ := atRank A (j + 1) - a₁

private structure ShortSpanContext (A : Finset ℕ) (l a₁ a₂ : ℕ) : Prop where
  normalized : EngineCtx A l a₁ a₂
  largeTranslatedDiameter : 2 * A.card + a₁ ≤ l + 4
  translatedGcd : ((A.erase 0).image (· - a₁)).gcd id = 1
  prefixGcd : (A.erase l).gcd id = 1
  firstPositive : 3 ≤ a₁
  densePenultimate : translatedRank A a₁ (A.card - 3) < 2 * (A.card - 3)
  inductionBound : BF A.card
  criticalBound : ∀ (B : Finset ℕ) (m : ℕ), 7 < B.card → Normal B m →
    (m + 4 = 2 * B.card ∨ m + 3 = 2 * B.card) → 3 * B.card - 7 ≤ (R B).card
  smallerSecondLargest : G
  baseCases : BC
  locallyDense : F

/-- The final density break is just before the penultimate entry. The translated
prefix ends in the two consecutive values in (6.13) of Wang and Tang. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l a₁ a₂ : ℕ), ShortSpanContext A l a₁ a₂ →
    translatedRank A a₁ (A.card - 4) = 2 * (A.card - 4) →
    translatedRank A a₁ (A.card - 3) = 2 * (A.card - 4) + 1 →
    3 * A.card - 9 ≤ (R (A.erase 0)).card

/-- The final density break occurs earlier. The consecutive pair at ranks
`r` and `r+1` starts the translated dense suffix of (6.15). -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (l a₁ a₂ r : ℕ), ShortSpanContext A l a₁ a₂ →
    2 ≤ r → r < A.card - 4 →
    translatedRank A a₁ r = 2 * r → translatedRank A a₁ (r + 1) = 2 * r + 1 →
    (∀ j, r < j → j ≤ A.card - 3 → translatedRank A a₁ j < 2 * j) →
    3 * A.card - 9 ≤ (R (A.erase 0)).card

theorem main : H1 → H2 → OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1.H1 := by
  classical
  intro hTerminal hInterior A l hk h0 hl hle hg hlarge hsec hBF hcrit hG hBC hF hshort
  have hN : Normal A l := ⟨h0, hl, hle, hg⟩
  have hG' : G := fun B m h7 hn h2 hs => hG B m h7 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 h2 hs
  have hBF' : BF A.card := fun B m h3 hm h7 hn h2 =>
    hBF B m h3 hm h7 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 h2
  rcases engine_setup hG' p12 A l hk hN hlarge hsec hBF' with done | ⟨a₁, a₂, hctx, hspan, htg, hpg⟩
  · exact done
  have h12 := hctx.2.2.2.2.1
  have hgen := hctx.2.2.2.2.2.1
  have hpos := h12.1
  have h12lt := h12.2.1
  have h1mem := h12.2.2.1
  have hmin1 := h12.2.2.2.2.1
  have hmin2 := h12.2.2.2.2.2
  have ha₁ : 3 ≤ a₁ := by
    obtain ⟨x, hx, hxl, hxlarge⟩ := hsec
    have hxshort := hshort a₁ h1mem x hx (by omega) hxl
    omega
  obtain ⟨ha₁rank, ha₂rank⟩ := A12_eq_atRank (by omega) h0 h12
  let b := translatedRank A a₁
  have hbLast : b (A.card - 3) < 2 * (A.card - 3) := by
    have hmax := atRank_max_of_mem hl hle
    have hlt := atRank_strict (A := A) (i := A.card - 2) (j := A.card - 1) (by omega) (by omega)
    rw [hmax] at hlt
    have hbMem : atRank A (A.card - 2) ∈ A := atRank_mem (by omega)
    have hb := hshort a₁ h1mem _ hbMem (by omega) hlt.ne
    change atRank A (A.card - 3 + 1) - a₁ < 2 * (A.card - 3)
    rw [show A.card - 3 + 1 = A.card - 2 by omega]
    omega
  -- Generation of the third positive entry rules out an entirely dense translated tail.
  have hbTwo : 4 ≤ b 2 := by
    have hlt := atRank_strict (A := A) (i := 2) (j := 3) (by omega) (by decide)
    rw [← ha₂rank] at hlt
    have hmem : atRank A 3 ∈ A := atRank_mem (by omega)
    obtain ⟨u, hu, v, hv, huv, hsum⟩ := mem_R.mp
      (hgen _ hmem (by omega) (by omega) (by omega))
    have huMin := hmin1 u (mem_of_mem_erase hu) (ne_of_mem_erase hu)
    have hvMin := hmin1 v (mem_of_mem_erase hv) (ne_of_mem_erase hv)
    change 4 ≤ atRank A 3 - a₁
    by_cases hueq : u = a₁
    · have hv₂ := hmin2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv) (by omega)
      omega
    · have hu₂ := hmin2 u (mem_of_mem_erase hu) (ne_of_mem_erase hu) hueq
      omega
  let failures := (Icc 2 (A.card - 4)).filter (fun j => 2 * j ≤ b j)
  have hnonempty : failures.Nonempty := ⟨2, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, hbTwo⟩⟩
  let r := failures.max' hnonempty
  have hrIn : r ∈ failures := max'_mem failures hnonempty
  have ⟨hrIcc, hrBad⟩ := mem_filter.mp hrIn
  have ⟨hrLo, hrHi⟩ := mem_Icc.mp hrIcc
  have tail_dense (j : ℕ) (hrj : r < j) (hj : j ≤ A.card - 3) : b j < 2 * j := by
    by_cases hlast : j = A.card - 3
    · simpa only [hlast] using hbLast
    · by_contra! hbad
      have hjBad : j ∈ failures := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hbad⟩
      have hjLe : j ≤ r := le_max' failures j hjBad
      omega
  have hbStrict : b r < b (r + 1) := by
    have hlt := atRank_strict (A := A) (i := r + 1) (j := r + 1 + 1) (by omega) (by omega)
    have hlo := atRank_strict (A := A) (i := 1) (j := r + 1) (by omega) (by omega)
    rw [← ha₁rank] at hlo
    change atRank A (r + 1) - a₁ < atRank A (r + 1 + 1) - a₁
    omega
  have hbNextDense := tail_dense (r + 1) (by omega) (by omega)
  have hbR : b r = 2 * r := by omega
  have hbNext : b (r + 1) = 2 * r + 1 := by omega
  have hlocal : ShortSpanContext A l a₁ a₂ := by
    refine ⟨hctx, hspan, htg, hpg, ha₁, hbLast, hBF', ?_, hG', ?_, ?_⟩
    · exact fun B m h7 hn hd => hcrit B m h7 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hd
    · exact fun B m h3 h9 hn hd => hBC B m h3 h9 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hd
    · exact fun B m h3 hn hd => hF B m h3 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hd.1 hd.2
  have hsum : 3 * A.card - 9 ≤ (R (A.erase 0)).card := by
    by_cases hrEnd : r = A.card - 4
    · apply hTerminal A l a₁ a₂ hlocal
      · simpa only [b, hrEnd] using hbR
      · have hEq : r + 1 = A.card - 3 := by omega
        change translatedRank A a₁ (r + 1) = 2 * r + 1 at hbNext
        rw [hEq, hrEnd] at hbNext
        exact hbNext
    · exact hInterior A l a₁ a₂ r hlocal hrLo (by omega) hbR hbNext tail_dense
  have hlift := card_R_erase_zero_add_two h0 h12
  change 3 * A.card - 7 ≤ (R A).card
  omega

end OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H1_R1
