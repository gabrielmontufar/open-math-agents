import Mathlib

/-!
# Face counts of unimodular lattice triangulations

Source: https://mathoverflow.net/questions/492446
Credit: @gabrielmontufar
-/

open scoped BigOperators ENNReal

namespace OMA.S_mo_492446

abbrev Space (n : ℕ) := Fin n → ℝ

/-- The simplex with vertices zero and the standard basis vectors scaled by m. -/
def dilatedSimplex (n m : ℕ) : Set (Space n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ (m : ℝ)}

/-- A finite geometric triangulation with integral vertices and the prescribed support. -/
structure LatticeTriangulation (n m : ℕ) where
  complex : Geometry.SimplicialComplex ℝ (Space n)
  finiteFaces : complex.faces.Finite
  support : complex.space = dilatedSimplex n m
  integral : ∀ x ∈ complex.vertices, ∀ i, ∃ z : ℤ, (z : ℝ) = x i
  fullDimensional : ∀ s ∈ complex.facets, s.card = n + 1

/-- Each maximal simplex has normalized volume one. -/
def Unimodular {n m : ℕ} (T : LatticeTriangulation n m) : Prop :=
  ∀ s ∈ T.complex.facets,
    MeasureTheory.volume (convexHull ℝ (↑s : Set (Space n))) = (n.factorial : ℝ≥0∞)⁻¹

noncomputable def faceCount {n m : ℕ} (T : LatticeTriangulation n m) (k : ℕ) : ℕ :=
  {s : Finset (Space n) | s ∈ T.complex.faces ∧ s.card = k + 1}.ncard

theorem main : ∀ (n m : ℕ), 0 < m → ∀ k ≤ n,
    ∀ T U : LatticeTriangulation n m, Unimodular U → faceCount T k ≤ faceCount U k := by
  sorry

end OMA.S_mo_492446
