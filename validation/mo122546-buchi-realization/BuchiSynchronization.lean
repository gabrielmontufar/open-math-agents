import Init

namespace MO122546

def waiting (first second : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => (waiting first second n || first n) && !second n

def marked (first second : Nat → Bool) (n : Nat) : Bool :=
  second n && (waiting first second n || first n)

def infinitelyOften (event : Nat → Bool) : Prop :=
  ∀ start, ∃ n, start ≤ n ∧ event n = true

private theorem mark_implies_second {first second : Nat → Bool} {n : Nat}
    (hit : marked first second n = true) : second n = true := by
  cases h : second n <;> simp_all [marked]

theorem infinitely_many_marks (first second : Nat → Bool) :
    infinitelyOften (marked first second) ↔ infinitelyOften first ∧ infinitelyOften second := by
  classical
  constructor
  · intro infinitelyMarked
    constructor
    · intro start
      apply Classical.byContradiction
      intro absent
      have firstFalse (n : Nat) (nAfter : start ≤ n) : first n = false := by
        cases h : first n
        · rfl
        · exact False.elim (absent ⟨n, nAfter, h⟩)
      obtain ⟨i, iAfter, markI⟩ := infinitelyMarked start
      have waitFalse (k : Nat) : waiting first second (i + 1 + k) = false := by
        induction k with
        | zero => simp [waiting, mark_implies_second markI]
        | succ k ih =>
            have firstAt := firstFalse (i + 1 + k) (by omega)
            rw [Nat.add_succ, waiting, ih, firstAt]
            rfl
      obtain ⟨j, jAfter, markJ⟩ := infinitelyMarked (i + 1)
      have index : i + 1 + (j - (i + 1)) = j := by omega
      have waitJ : waiting first second j = false := by
        simpa only [index] using waitFalse (j - (i + 1))
      simp [marked, waitJ, firstFalse j (by omega)] at markJ
    · intro start
      obtain ⟨n, after, hit⟩ := infinitelyMarked start
      exact ⟨n, after, mark_implies_second hit⟩
  · rintro ⟨infinitelyFirst, infinitelySecond⟩ start
    apply Classical.byContradiction
    intro absent
    have secondFalse (n : Nat) (after : start ≤ n)
        (ready : (waiting first second n || first n) = true) : second n = false := by
      cases h : second n
      · rfl
      · exact False.elim (absent ⟨n, after, by simp [marked, h, ready]⟩)
    obtain ⟨i, iAfter, firstI⟩ := infinitelyFirst start
    have waitTrue (k : Nat) : waiting first second (i + 1 + k) = true := by
      induction k with
      | zero =>
          have h := secondFalse i iAfter (by simp [firstI])
          simp [waiting, firstI, h]
      | succ k ih =>
          have h := secondFalse (i + 1 + k) (by omega) (by simp [ih])
          rw [Nat.add_succ, waiting, ih, h]
          rfl
    obtain ⟨j, jAfter, secondJ⟩ := infinitelySecond (i + 1)
    have index : i + 1 + (j - (i + 1)) = j := by omega
    have waitJ : waiting first second j = true := by
      simpa only [index] using waitTrue (j - (i + 1))
    have impossible := secondFalse j (by omega) (by simp [waitJ])
    simp [secondJ] at impossible

structure Profile (State : Type) where
  reachable : State → State → Prop
  visitsFinal : State → State → Prop
  acceptsPrefix : State → Prop

def Profile.append {State : Type} (left right : Profile State) : Profile State where
  reachable := fun a c => ∃ b, left.reachable a b ∧ right.reachable b c
  visitsFinal := fun a c =>
    ∃ b, (left.visitsFinal a b ∧ right.reachable b c) ∨
      (left.reachable a b ∧ right.visitsFinal b c)
  acceptsPrefix := fun a =>
    left.acceptsPrefix a ∨ ∃ b, left.reachable a b ∧ right.acceptsPrefix b

theorem profile_append_assoc {State : Type} (first middle last : Profile State) :
    (first.append middle).append last = first.append (middle.append last) := by
  cases first
  cases middle
  cases last
  simp only [Profile.append]
  congr 1
  · funext a c
    apply propext
    constructor
    · rintro ⟨b, ⟨d, first, middle⟩, last⟩
      exact ⟨d, first, ⟨b, middle, last⟩⟩
    · rintro ⟨d, first, ⟨b, middle, last⟩⟩
      exact ⟨b, ⟨d, first, middle⟩, last⟩
  · funext a c
    apply propext
    constructor
    · rintro ⟨b, (⟨⟨d, edge | edge⟩, last⟩ | ⟨⟨d, first, middle⟩, last⟩)⟩
      · exact ⟨d, Or.inl ⟨edge.1, ⟨b, edge.2, last⟩⟩⟩
      · exact ⟨d, Or.inr ⟨edge.1, ⟨b, Or.inl ⟨edge.2, last⟩⟩⟩⟩
      · exact ⟨d, Or.inr ⟨first, ⟨b, Or.inr ⟨middle, last⟩⟩⟩⟩
    · rintro ⟨d, (⟨first, b, middle, last⟩ | ⟨first, b, middleLast⟩)⟩
      · exact ⟨b, Or.inl ⟨⟨d, Or.inl ⟨first, middle⟩⟩, last⟩⟩
      · rcases middleLast with pair | pair
        · exact ⟨b, Or.inl ⟨⟨d, Or.inr ⟨first, pair.1⟩⟩, pair.2⟩⟩
        · exact ⟨b, Or.inr ⟨⟨d, first, pair.1⟩, pair.2⟩⟩
  · funext a
    apply propext
    constructor
    · rintro ((first | ⟨d, first, middle⟩) | ⟨b, ⟨d, first, middle⟩, last⟩)
      · exact Or.inl first
      · exact Or.inr ⟨d, first, Or.inl middle⟩
      · exact Or.inr ⟨d, first, Or.inr ⟨b, middle, last⟩⟩
    · rintro (first | ⟨d, first, middle | ⟨b, middle, last⟩⟩)
      · exact Or.inl (Or.inl first)
      · exact Or.inl (Or.inr ⟨d, first, middle⟩)
      · exact Or.inr ⟨b, ⟨d, first, middle⟩, last⟩

#print axioms infinitely_many_marks
#print axioms profile_append_assoc

end MO122546
