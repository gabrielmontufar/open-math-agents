import OMAStatements.S_mo_361983
import Mathlib
open Real

open OMA.S_mo_361983

private theorem shifted (c : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    let w := (k : ℝ) * π
    let V := fun _ : ℝ => -c * w ^ 2
    let u := fun x : ℝ => sin (w * x)
    Eigenfunction c V 0 u ∧ ∃ x ∈ Set.Ioo (0 : ℝ) 1, u x = 0 := by
  dsimp only
  let w := (k : ℝ) * π
  let u := fun x : ℝ => sin (w*x)
  change Eigenfunction c (fun _ => -c * w ^ 2) 0 u ∧ _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : 0 < w := mul_pos (by linarith) pi_pos
  have hp : π < w := by dsimp [w]; nlinarith [pi_pos]
  have hd (x : ℝ) : HasDerivAt u (cos (w*x) * w) x := by
    simpa [u, Function.comp_def] using (hasDerivAt_sin (w*x)).comp x ((hasDerivAt_id x).const_mul w)
  have d : deriv u = fun x => cos (w*x) * w := funext fun x => (hd x).deriv
  refine ⟨⟨?_, by simp [u], ?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · change sin (w * 1) = 0
    rw [mul_one, sin_eq_zero_iff]
    exact ⟨(k : ℤ), by simp [w]⟩
  · refine ⟨(π / 2) / w, ⟨div_pos (by positivity) hw, (div_lt_iff₀ hw).2 (by linarith [pi_pos])⟩, ?_⟩
    have h : w * (π / 2 / w) = π / 2 := by field_simp
    simp [u, h]
  · intro x hx
    rw [d]
    have h := ((hasDerivAt_cos (w*x)).comp x ((hasDerivAt_id x).const_mul w)).mul_const w
    have h' : deriv (fun y => cos (w*y) * w) x = (-sin (w*x) * (w * 1)) * w := by
      simpa only [Function.comp_def] using h.deriv
    rw [h']
    dsimp [u]
    ring
  · refine ⟨π / w, ⟨div_pos pi_pos hw, (div_lt_iff₀ hw).2 (by simpa using hp)⟩, ?_⟩
    change sin (w * (π / w)) = 0
    rw [show w * (π / w) = π by field_simp, sin_pi]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361983.main) := by
  intro h
  obtain ⟨he, x, hx, hz⟩ := shifted 1 2 (by decide)
  dsimp only at he hz
  have H := h 1 _ one_pos continuous_const 0 _ he
  have hl : {a : ℝ | a < |(0 : ℝ)| ∧ ∃ F v, Eigenfunction 1 (fun _ => -1 * ((2 : ℕ) * π) ^ 2) F v ∧ |F| = a} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, abs_zero]
    rintro ⟨ha, F, v, hv, rfl⟩
    exact (not_lt_of_ge (abs_nonneg F)) ha
  dsimp only at H
  rw [hl] at H
  obtain ⟨hf, hc⟩ := H Set.finite_empty
  rw [Set.ncard_empty, Set.ncard_eq_zero hf] at hc
  have hm : x ∈ {x ∈ Set.Ioo (0 : ℝ) 1 | sin (((2 : ℕ) : ℝ) * π * x) = 0} := ⟨hx, hz⟩
  rw [hc] at hm
  exact hm
