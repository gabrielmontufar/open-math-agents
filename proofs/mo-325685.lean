import OMAStatements.S_mo_325685
open Matrix Real

open OMA.S_mo_325685

theorem OMA.solution : type_of% @OMA.S_mo_325685.main := by
  constructor
  · intro n hn
    refine ⟨1, 1, fun _ => 1, isUnit_one, isUnit_one, ?_⟩
    rintro ⟨x, hx⟩
    let i : Fin n := ⟨0, hn⟩
    have h : x i ^ 2 + x i + 1 = 0 := by
      simpa [quadraticResidual] using congrFun hx i
    nlinarith [sq_nonneg (x i + 1/2)]
  · intro n A b d hA
    have hInjective := mulVec_injective_iff_isUnit.mpr hA
    have hfactor (x : Fin n → ℝ) :
        quadraticResidual A (A * diagonal b) (A.mulVec d) x =
          A.mulVec (fun i => x i ^ 2 + b i * x i + d i) := by
      rw [quadraticResidual, ← mulVec_mulVec, ← mulVec_add, ← mulVec_add]
      congr 1
      funext i
      simp [mulVec_diagonal]
    constructor
    · rintro ⟨x, hx⟩ i
      rw [hfactor, ← mulVec_zero A] at hx
      have h : x i ^ 2 + b i * x i + d i = 0 := congrFun (hInjective hx) i
      nlinarith [sq_nonneg (2 * x i + b i)]
    · intro hd
      let x (i : Fin n) := (-b i + √ (b i ^ 2 - 4 * d i)) / 2
      refine ⟨x, ?_⟩
      rw [hfactor, ← mulVec_zero A]
      congr 1
      ext i
      change x i ^ 2 + b i * x i + d i = 0
      dsimp [x]
      nlinarith [sq_sqrt (hd i)]
