import OMAStatements.S_mo_360297
import Mathlib
open Real Finset

open OMA.S_mo_360297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360297.main) := by
  rintro ⟨c, hc, hmain⟩
  let f0 : Fin (2 ^ 1) → Bool := fun _ => false
  have hnum : walshNumerator f0 = 2 := by decide
  have hnorm : walshNorm f0 = 1 := by
    unfold walshNorm
    rw [hnum]
    norm_num
  let δ : ℝ := 1 / √ (2 ^ 1 : ℕ)
  have hsq2_pos : 0 < √ (2 ^ 1 : ℕ) := sqrt_pos.mpr (by norm_num)
  have hδ : walshNorm f0 = δ * √ (2 ^ 1 : ℕ) := by
    rw [hnorm]
    dsimp only [δ]
    field_simp
  have hε_le : (1 / 4 : ℝ) ≤ 1 - δ := by
    dsimp only [δ]
    have hlt : (4 / 3 : ℝ) ≤ √ (2 ^ 1 : ℕ) := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact sqrt_le_sqrt (by norm_num)
    have hinv : 1 / √ (2 ^ 1 : ℕ) ≤ 3 / 4 := by
      rw [div_le_iff₀ hsq2_pos]; linarith
    linarith
  obtain ⟨g, hham, hgain⟩ := hmain 1 f0 δ (1 / 4) hδ (by norm_num) hε_le
  have hham0 : hamming f0 g = 0 := by
    have hlt1 : (hamming f0 g : ℝ) < 1 := by
      have : (1 / 4 : ℝ) * ((2 ^ 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
      linarith
    have : hamming f0 g < 1 := by exact_mod_cast hlt1
    omega
  have hgf : g = f0 := by
    ext x
    by_contra hne
    have hmem : x ∈ univ.filter (fun y => f0 y ≠ g y) :=
      mem_filter.mpr ⟨mem_univ x, Ne.symm hne⟩
    have hpos : 0 < hamming f0 g := card_pos.mpr ⟨x, hmem⟩
    omega
  rw [hgf] at hgain
  have hpos : 0 < c * (1 / 4 : ℝ) * √ (2 ^ 1 : ℕ) := by positivity
  linarith
