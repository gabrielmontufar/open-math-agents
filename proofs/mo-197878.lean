import OMAStatements.S_mo_197878
import Mathlib

open OMA.S_mo_197878

theorem OMA.solution : type_of% @OMA.S_mo_197878.main:= by
  intro L r h0 h1
  refine ⟨fun x hx => ⟨max r (min x (L - r)), ⟨?_, ?_⟩, ?_, ?_⟩, fun y hy hb => ?_⟩
  · positivity
  · exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
  · intro z hz
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
    constructor <;> cases max_cases r (min x (L - r)) <;> cases min_cases x (L - r) <;> linarith [hx.1, hx.2]
  · rw [Real.dist_eq, abs_le]
    constructor <;> cases max_cases r (min x (L - r)) <;> cases min_cases x (L - r) <;> linarith [hx.1, hx.2]
  · have := (hb (show y - r ∈ Metric.closedBall y r by simp [abs_of_nonneg h0])).1
    rw [Real.dist_eq, abs_sub_comm, sub_zero, abs_of_nonneg hy.1]; linarith
