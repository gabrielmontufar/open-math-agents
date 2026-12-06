import OMAReductions.R_oeis_a338423_R1

/-!
Every subdivided edge of the drawing before clipping has two ends. At a finite
vertex, ends are represented by the directions of the incident half-edges. At
infinity a direction and its signed offset distinguish parallel support lines.

The proper crossings are counted by their multiplicities. In the pair census,
a double, triple, or quadruple crossing contributes 1, 3, or 6. The combination
`4 * pairs - 6 * triples - 16 * quadruples` gives their respective 4, 6, or 8
incident half-edges. The last lemma checks the arithmetic against the parent
statement on all 640 configurations.
-/

namespace OMA.R_oeis_a338423_R1_H2_R1

open OMA.S_oeis_a338423

/-- Double-count the endpoints of the ray edges, including the ends at infinity. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
  let directedEnds : Set (ℂ × ℝ) :=
    {entry | ∃ (j : Fin 4) (k : Fin n),
      let u := direction j k
      (∀ (i : Fin 4) (t : ℝ), i ≠ j → 0 < t →
        source j + (t : ℂ) * u ≠ source i) ∧
      entry = (u, u.re * (source j).im - u.im * (source j).re)}
  let vertexDirections : Set (ℂ × ℂ) :=
    {p | p.1 ∈ vertices n ∧ ∃ (j : Fin 4) (k : Fin n),
      let u := direction j k
      (p.2 = u ∨ p.2 = -u) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ t : ℝ, 0 < t → t < ε → p.1 + (t : ℂ) * p.2 ∈ trace j k}
  let sourceDirections := {p ∈ vertexDirections | p.1 ∈ Set.range source}
  let crossingDirections := {p ∈ vertexDirections | p.1 ∉ Set.range source}
  2 * ((rayEdges n).ncard : ℤ) =
    ((directedEnds.ncard : ℤ) + (sourceDirections.ncard : ℤ)) + (crossingDirections.ncard : ℤ)

/-- Count the directions at the four sources and the distinct oriented ends. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
  let directedEnds : Set (ℂ × ℝ) :=
    {entry | ∃ (j : Fin 4) (k : Fin n),
      let u := direction j k
      (∀ (i : Fin 4) (t : ℝ), i ≠ j → 0 < t →
        source j + (t : ℂ) * u ≠ source i) ∧
      entry = (u, u.re * (source j).im - u.im * (source j).re)}
  let vertexDirections : Set (ℂ × ℂ) :=
    {p | p.1 ∈ vertices n ∧ ∃ (j : Fin 4) (k : Fin n),
      let u := direction j k
      (p.2 = u ∨ p.2 = -u) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ t : ℝ, 0 < t → t < ε → p.1 + (t : ℂ) * p.2 ∈ trace j k}
  let sourceDirections := {p ∈ vertexDirections | p.1 ∈ Set.range source}
  (directedEnds.ncard : ℤ) + (sourceDirections.ncard : ℤ) =
    (8 * (n : ℤ) - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0))

/-- Count the incident half-edges at vertices distinct from the four sources. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
  let vertexDirections : Set (ℂ × ℂ) :=
    {p | p.1 ∈ vertices n ∧ ∃ (j : Fin 4) (k : Fin n),
      let u := direction j k
      (p.2 = u ∨ p.2 = -u) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ t : ℝ, 0 < t → t < ε → p.1 + (t : ℂ) * p.2 ∈ trace j k}
  let crossingDirections := {p ∈ vertexDirections | p.1 ∉ Set.range source}
  let m : ℤ := (n / 2 : ℕ)
  let pairs :=
    if n % 2 = 1 then 6 * m * (m + 1) + (if n % 8 = 3 ∨ n % 8 = 5 then 4 else 0)
    else if n % 8 = 0 then 6 * m ^ 2 - 30 * m + 37
    else if n % 4 = 2 then 6 * m ^ 2 - 10 * m + 5
    else 6 * m ^ 2 - 14 * m + 9
  let triples :=
    if n % 2 = 1 then 4 * ((((3 * n) / 8 : ℕ) : ℤ) - ((n / 4 : ℕ) : ℤ))
    else if n % 8 = 0 then 6 * m - 24 - (if n % 16 = 0 then 8 else 0) +
      (if n % 48 = 0 then 64 else 0)
    else if n % 4 = 2 then 2 * (m - 1) else 2 * (m - 2)
  let quadruples := if n % 8 = 0 then m - 4 + (if n % 24 = 0 then 8 else 0) else 0
  (crossingDirections.ncard : ℤ) = (4 * pairs - 6 * triples - 16 * quadruples)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem ray_edge_arithmetic : ∀ i : Fin 643,
  let n := i.val
  3 ≤ n →
  let m : ℤ := (n / 2 : ℕ)
  let pairs :=
    if n % 2 = 1 then 6 * m * (m + 1) + (if n % 8 = 3 ∨ n % 8 = 5 then 4 else 0)
    else if n % 8 = 0 then 6 * m ^ 2 - 30 * m + 37
    else if n % 4 = 2 then 6 * m ^ 2 - 10 * m + 5
    else 6 * m ^ 2 - 14 * m + 9
  let triples :=
    if n % 2 = 1 then 4 * ((((3 * n) / 8 : ℕ) : ℤ) - ((n / 4 : ℕ) : ℤ))
    else if n % 8 = 0 then 6 * m - 24 - (if n % 16 = 0 then 8 else 0) +
      (if n % 48 = 0 then 64 else 0)
    else if n % 4 = 2 then 2 * (m - 1) else 2 * (m - 2)
  let quadruples := if n % 8 = 0 then m - 4 + (if n % 24 = 0 then 8 else 0) else 0
  let total := (8 * (n : ℤ) - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0)) + (4 * pairs - 6 * triples - 16 * quadruples)
  let x : ℤ := n
  if n % 4 = 2 then total = 2 * (3 * x ^ 2 - 9 * x + 14)
  else if n % 8 = 1 then total = 6 * x ^ 2 + 5 * x - 3
  else if n % 8 = 3 then total = 6 * x ^ 2 + 5 * x - 5
  else if n % 8 = 4 then total = 2 * (3 * x ^ 2 - 13 * x + 28)
  else if n % 8 = 5 then total = 6 * x ^ 2 + 5 * x + 25
  else if n % 8 = 7 then total = 6 * x ^ 2 + 5 * x - 9
  else total = 2 * (3 * x ^ 2 - 39 * x + (match n % 48 with
    | 0 => -60
    | 8 | 40 => 172
    | 16 | 32 => 196
    | _ => 108)) := by
  decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_oeis_a338423_R1.H2 := by
  intro incidence sources crossings
  unfold OMA.R_oeis_a338423_R1.H2
  intro n lo hi
  have h := incidence n lo hi
  have hs := sources n lo hi
  have hc := crossings n lo hi
  dsimp only at h hs hc
  rw [hs, hc] at h
  have arith := ray_edge_arithmetic ⟨n, Nat.lt_succ_of_le hi⟩ lo
  dsimp only at arith ⊢
  rw [← h] at arith
  clear h hs hc
  split_ifs at arith ⊢ <;> try omega
  all_goals
    have residue : n % 48 = 0 ∨ n % 48 = 8 ∨ n % 48 = 16 ∨
        n % 48 = 24 ∨ n % 48 = 32 ∨ n % 48 = 40 := by omega
    rcases residue with hr | hr | hr | hr | hr | hr <;>
      simp [hr] at arith ⊢ <;> omega

end OMA.R_oeis_a338423_R1_H2_R1
