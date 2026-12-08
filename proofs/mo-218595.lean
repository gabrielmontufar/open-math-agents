import OMAStatements.S_mo_218595
import Mathlib
open Real
open Filter Asymptotics

lemma hderiv218 : deriv (fun x : ℝ => 2 - exp (-x)) = fun x => exp (-x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => 2 - exp (-x)) (exp (-x)) x := by
    have h1 : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-x) * (-1)) x :=
      (hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h2 := (hasDerivAt_const x (2:ℝ)).sub h1
    have e : exp (-x) = 0 - exp (-x) * (-1) := by ring
    rw [e]; exact h2
  exact h.deriv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218595.main) := by
  intro h
  have hpos : ∀ x : ℝ, 1 ≤ 2 - exp (-x) ∨ True := fun _ => Or.inr trivial
  have hb : ∀ x : ℝ, 0 ≤ x → 1 ≤ 2 - exp (-x) := by
    intro x hx
    have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have hle2 : ∀ x : ℝ, 2 - exp (-x) ≤ 2 := fun x => by linarith [exp_pos (-x)]
  have hORV : OMA.S_mo_218595.IsORV (fun x : ℝ => 2 - exp (-x)) := by
    refine ⟨⟨0, fun x hx => by linarith [hb x hx]⟩, ?_⟩
    intro c hc
    constructor
    · apply IsBigO.of_bound 2
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 := hb x hx
      have h2 := hle2 (c * x)
      have h3 := hb (c * x) (by positivity)
      rw [norm_of_nonneg (by linarith), norm_of_nonneg (by linarith)]
      linarith
    · apply IsBigO.of_bound 2
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 := hb x hx
      have h2 := hle2 x
      have h3 := hb (c * x) (by positivity)
      rw [norm_of_nonneg (by linarith), norm_of_nonneg (by linarith)]
      linarith
  have key := h (fun x => 2 - exp (-x)) 0 le_rfl
    (fun x hx => by linarith [hb x hx])
    (fun x _ => by fun_prop)
    hORV
    ⟨0, fun x _ => by rw [hderiv218]; exact exp_pos _⟩
    ⟨0, Or.inr (by
      rw [hderiv218]
      intro x _ y _ hxy
      exact exp_le_exp.mpr (by linarith))⟩
  rw [hderiv218] at key
  obtain ⟨_, hθ⟩ := key
  have hO := (hθ 2 (by norm_num)).2
  obtain ⟨C, hC⟩ := hO.bound
  have hev := hC.and ((tendsto_exp_atTop).eventually_gt_atTop C)
  obtain ⟨x, hx1, hx2⟩ := hev.exists
  rw [norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le] at hx1
  have e : exp (-x) = exp x * exp (-(2 * x)) := by
    rw [← exp_add]; congr 1; ring
  rw [e] at hx1
  have hp := exp_pos (-(2 * x))
  nlinarith
