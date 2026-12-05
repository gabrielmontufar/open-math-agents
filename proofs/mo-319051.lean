import OMAStatements.S_mo_319051
import Mathlib
open OMA.S_mo_319051 MvPolynomial
def f (x : Aff 4) : Aff 3 := ![x 0, (x 0*x 1-1)*x 2, (x 0*x 1-1)*x 3]
def s (u : Aff 1) : Aff 4 := ![0,u 0,0,0]
def b (u : Aff 2) : Aff 4 := ![1,1,u 0,u 1]
def r (x : Aff 4) : Aff 2 := ![x 2,x 3]
theorem OMA.solution : type_of% @OMA.S_mo_319051.main := by
  refine ⟨3, 1, by decide, ![1,-1,1,1], f, fun i => ⟨(![X 0, (X 0*X 1-1)*X 2, (X 0*X 1-1)*X 3] : Fin 3 → MvPolynomial (Fin 4) ℂ) i, fun x => by fin_cases i <;> simp [f]⟩,
    fun t x i => by have := t.ne_zero; fin_cases i <;> simp [f] <;> field_simp,
    ⟨s, fun x _ => x 1, fun i => ⟨(![0, X 0, 0, 0] : Fin 4 → MvPolynomial (Fin 1) ℂ) i, fun x => by fin_cases i <;> simp [s]⟩, fun i => ⟨X 1, fun _ => by simp⟩, fun x => funext fun i => by fin_cases i <;> rfl, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩,
    ![1,0,0], fun h => by simpa using congrFun h 0, b, r, fun i => ⟨(![1, 1, X 0, X 1] : Fin 4 → MvPolynomial (Fin 2) ℂ) i, fun x => by fin_cases i <;> simp [b]⟩,
    fun i => ⟨(![X 2, X 3] : Fin 2 → MvPolynomial (Fin 4) ℂ) i, fun x => by fin_cases i <;> simp [r]⟩, fun x => funext fun i => by fin_cases i <;> rfl, fun x => funext fun i => by fin_cases i <;> simp [f, b]⟩
  · rintro ⟨u, rfl⟩; funext i; fin_cases i <;> simp [f, s]
  · have a := congrFun hx 0; have c := congrFun hx 1; have e := congrFun hx 2
    simp [f] at a; simp [f, a] at c e
    exact ⟨fun _ => x 1, funext fun i => by fin_cases i <;> simp [s, a, c, e]⟩
