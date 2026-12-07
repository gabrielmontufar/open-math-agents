import HyperbolaCertificate

namespace RichHyperbola

def EqualAt {α : Type} (v : Nat → α) (a b c d apex : Nat) : Prop :=
  v (sortCode apex a d) = v (sortCode apex b c)

/-- Crossing comparisons of the algebraic radius value at any of the six indices. -/
def CrossingAtAllApexes {α : Type} (lt : α → α → Prop) (v : Nat → α) : Prop :=
  ∀ {a b c d apex : Nat}, a < b → b < c → c < d → d < 6 → apex < 6 →
    EqualAt v a b c d apex → ∀ i < 6,
      (i < apex → lt (v (sortCode i b c)) (v (sortCode i a d))) ∧
      (apex < i → lt (v (sortCode i a d)) (v (sortCode i b c)))

theorem crossing_cycle_at_three {α : Type} {lt : α → α → Prop} {v : Nat → α}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (cross : CrossingAtAllApexes lt v)
    (first : EqualAt v 1 2 3 4 0)
    (second : EqualAt v 0 1 4 5 3)
    (third : EqualAt v 0 2 3 5 4) : False := by
  have highApex : lt (v (sortCode 3 1 4)) (v (sortCode 3 2 3)) :=
    (cross (a := 1) (b := 2) (c := 3) (d := 4) (apex := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) first 3 (by decide)).2 (by decide)
  have lowApex : lt (v (sortCode 3 2 3)) (v (sortCode 3 0 5)) :=
    (cross (a := 0) (b := 2) (c := 3) (d := 5) (apex := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) third 3 (by decide)).1 (by decide)
  have closes := trans highApex lowApex
  change v (sortCode 3 0 5) = v (sortCode 3 1 4) at second
  rw [second] at closes
  exact irrefl _ closes

theorem crossing_cycle_at_one {α : Type} {lt : α → α → Prop} {v : Nat → α}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (cross : CrossingAtAllApexes lt v)
    (first : EqualAt v 0 2 3 5 1)
    (second : EqualAt v 0 1 4 5 2)
    (third : EqualAt v 1 2 3 4 5) : False := by
  have midToExtreme : lt (v (sortCode 1 2 3)) (v (sortCode 1 1 4)) :=
    (cross (a := 1) (b := 2) (c := 3) (d := 4) (apex := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) third 1 (by decide)).1 (by decide)
  have midToEnd : lt (v (sortCode 1 1 4)) (v (sortCode 1 0 5)) :=
    (cross (a := 0) (b := 1) (c := 4) (d := 5) (apex := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) second 1 (by decide)).1 (by decide)
  have closes := trans midToExtreme midToEnd
  change v (sortCode 1 0 5) = v (sortCode 1 2 3) at first
  rw [first] at closes
  exact irrefl _ closes

end RichHyperbola

#print axioms RichHyperbola.crossing_cycle_at_three
#print axioms RichHyperbola.crossing_cycle_at_one
