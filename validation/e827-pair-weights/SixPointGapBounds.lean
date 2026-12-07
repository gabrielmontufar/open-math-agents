import Init

namespace RichHyperbola

structure WeightedTie where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  apex : Nat
  positive : Nat
  negative : Nat

structure GapBound where
  pattern : Nat
  numerator : Nat
  denominator : Nat
  ties : List WeightedTie

def intervalIndicator (low high i : Nat) : Int :=
  if low ≤ i ∧ i < high then 1 else 0

def WeightedTie.omits (tie : WeightedTie) (i : Nat) : Bool :=
  decide (i ≠ tie.a ∧ i ≠ tie.b ∧ i ≠ tie.c ∧ i ≠ tie.d ∧ i ≠ tie.apex)

def WeightedTie.valid (tie : WeightedTie) : Bool :=
  decide (tie.a < tie.b ∧ tie.b < tie.c ∧ tie.c < tie.d ∧ tie.d < 6 ∧ tie.apex < 6 ∧
    tie.apex ≠ tie.a ∧ tie.apex ≠ tie.b ∧ tie.apex ≠ tie.c ∧ tie.apex ≠ tie.d)

def GapBound.coefficient (bound : GapBound) (i : Nat) : Int :=
  bound.ties.foldl (fun acc tie =>
    let left := intervalIndicator tie.a tie.b i
    let right := intervalIndicator tie.c tie.d i
    acc + (Int.ofNat bound.denominator)*(Int.ofNat tie.positive-Int.ofNat tie.negative)*(left-right)
      - (Int.ofNat bound.numerator)*(Int.ofNat tie.positive)*left) 0

def GapBound.valid (bound : GapBound) : Bool :=
  decide (bound.ties.length = 6 ∧ 0 < bound.numerator ∧ bound.numerator ≤ bound.denominator) &&
    bound.ties.any (fun tie => decide (0 < tie.positive)) &&
    bound.ties.all WeightedTie.valid &&
    (List.range 6).all (fun i => bound.ties.any (fun tie => tie.omits i)) &&
    (List.range 5).all (fun i => decide (0 ≤ bound.coefficient i))

def sixPointGapBounds : List GapBound := [
  ⟨3, 3, 8,
    [⟨1,2,3,4,0,5,0⟩, ⟨0,2,3,5,1,0,0⟩, ⟨0,1,4,5,2,8,0⟩, ⟨0,1,3,5,4,0,5⟩, ⟨2,3,4,5,0,0,0⟩, ⟨1,2,4,5,3,0,3⟩]⟩,
  ⟨5, 3, 8,
    [⟨1,2,3,4,0,40,0⟩, ⟨0,2,3,5,1,0,0⟩, ⟨0,1,4,5,2,24,0⟩, ⟨0,1,3,4,5,0,15⟩, ⟨2,3,4,5,0,1,0⟩, ⟨1,2,3,5,4,0,25⟩]⟩,
  ⟨16, 3, 8,
    [⟨1,2,3,4,0,9,0⟩, ⟨0,1,2,3,5,0,0⟩, ⟨0,2,4,5,1,15,0⟩, ⟨0,1,3,4,5,1,0⟩, ⟨0,2,3,5,4,0,10⟩, ⟨1,2,4,5,3,0,5⟩]⟩,
  ⟨18, 1, 3,
    [⟨0,2,3,4,1,2,0⟩, ⟨0,1,2,3,5,0,0⟩, ⟨1,2,4,5,0,1,0⟩, ⟨0,1,4,5,3,1,0⟩, ⟨0,2,3,5,4,0,2⟩, ⟨2,3,4,5,1,0,0⟩]⟩,
  ⟨19, 3, 8,
    [⟨0,2,3,4,1,15,0⟩, ⟨0,1,2,3,5,0,0⟩, ⟨1,2,4,5,0,9,0⟩, ⟨0,1,4,5,3,1,0⟩, ⟨0,2,3,5,4,0,10⟩, ⟨1,2,3,4,5,0,5⟩]⟩,
  ⟨36, 3, 8,
    [⟨0,2,3,4,1,15,0⟩, ⟨0,1,2,3,5,0,0⟩, ⟨0,1,4,5,2,9,0⟩, ⟨0,1,3,4,5,0,5⟩, ⟨0,2,3,5,4,0,10⟩, ⟨1,2,4,5,3,1,0⟩]⟩,
  ⟨38, 3, 8,
    [⟨0,1,3,4,2,5,0⟩, ⟨0,2,3,5,1,0,0⟩, ⟨1,2,4,5,0,8,0⟩, ⟨0,1,4,5,3,0,3⟩, ⟨2,3,4,5,0,0,0⟩, ⟨1,2,3,5,4,0,5⟩]⟩,
  ⟨41, 3, 8,
    [⟨0,1,3,4,2,40,0⟩, ⟨0,2,3,5,1,0,0⟩, ⟨1,2,4,5,0,24,0⟩, ⟨0,1,3,5,4,0,25⟩, ⟨2,3,4,5,0,1,0⟩, ⟨1,2,3,4,5,0,15⟩]⟩,
  ⟨46, 3, 8,
    [⟨0,1,3,4,2,195,0⟩, ⟨0,1,2,3,5,5,0⟩, ⟨0,2,4,5,1,312,0⟩, ⟨0,1,4,5,3,0,125⟩, ⟨0,2,3,5,4,0,195⟩, ⟨2,3,4,5,1,8,0⟩]⟩,
  ⟨47, 3, 8,
    [⟨0,1,3,4,2,9,0⟩, ⟨0,1,2,3,5,0,0⟩, ⟨0,2,4,5,1,15,0⟩, ⟨0,1,4,5,3,0,5⟩, ⟨0,2,3,5,4,0,10⟩, ⟨1,2,3,4,5,1,0⟩]⟩,
  ⟨53, 3, 8,
    [⟨0,1,2,3,4,5,0⟩, ⟨0,2,3,5,1,120,0⟩, ⟨0,1,4,5,2,67,0⟩, ⟨0,1,3,5,4,0,120⟩, ⟨2,3,4,5,0,8,0⟩, ⟨1,2,4,5,3,0,75⟩]⟩,
  ⟨56, 1, 3,
    [⟨0,1,2,3,4,0,0⟩, ⟨0,2,3,5,1,3,0⟩, ⟨0,1,4,5,2,0,1⟩, ⟨0,1,3,4,5,0,1⟩, ⟨2,3,4,5,0,0,0⟩, ⟨1,2,3,5,4,0,2⟩]⟩]

theorem six_point_gap_bounds_checked : sixPointGapBounds.all GapBound.valid = true := by decide

theorem six_point_gap_bounds_cover :
    sixPointGapBounds.map GapBound.pattern = [3, 5, 16, 18, 19, 36, 38, 41, 46, 47, 53, 56] := by rfl

theorem six_point_gap_bound_at_least_third :
    sixPointGapBounds.all (fun b => decide (b.denominator ≤ 3*b.numerator)) = true := by decide

end RichHyperbola

#print axioms RichHyperbola.six_point_gap_bounds_checked
#print axioms RichHyperbola.six_point_gap_bounds_cover
#print axioms RichHyperbola.six_point_gap_bound_at_least_third
