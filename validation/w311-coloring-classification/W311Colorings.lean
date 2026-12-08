import Mathlib

namespace Green14

/-- A bit equal to true denotes the color that forbids three-term progressions. -/
def coloringWords113 : List ℕ := [
  5074325900406684955466587637761,
  5074325900406684955466587637768,
  5074325900406684955466587637769,
  10201871192909789256763483619585,
  10201871192909789256763483619713,
  10201871192909789256780663488769,
  10201871192909789256780663488897,
  10938448840821371114910126179584,
  10938448840821371114910126179600,
  10958255276987027391993924814080,
  10958255276987027391993924814096,
  10958255881449937199308512167168,
  10958255881449937199308512167184,
  25356493758370176117956148503040,
  25356493758370176117964738175488,
  25356493758370176117964738437632,
  50766690400213130104657986191617,
  50766690400213130104675166060801,
  349875047416796902901112169079296,
  349875047416796902901120758751744,
  349875047416796902901120759013888,
  651691560425550370043527765689344,
  5194951311643524545007712053756928,
  5212594510323100820575781696963072,
  5212594510323100820575781696963200,
  5212594510625332275479438990639616,
  5212594510625332275479438990639744,
  5253159329530404161423676199535104,
  5253159329832635616327333493211648,
  5843988418960377998574024094909440
]

/-- Every nonconstant progression of the specified length has a position
    of the opposite color. Positions are numbered from zero. -/
def AvoidsProgression113 (word length : ℕ) (color : Bool) : Prop :=
  ∀ a d : ℕ, 0 < d → a + (length - 1) * d < 113 →
    ∃ t < length, word.testBit (a + t * d) ≠ color

private def checkProgressions (word length : ℕ) (color : Bool) : Bool :=
  (List.range (112 / (length - 1))).all fun offset =>
    let d := offset + 1
    (List.range (113 - (length - 1) * d)).all fun a =>
      !((List.range length).all fun t => word.testBit (a + t * d) == color)

private theorem avoids_of_check {word length : ℕ} {color : Bool} (hLen : 1 < length)
    (hCheck : checkProgressions word length color = true) :
    AvoidsProgression113 word length color := by
  intro a d hd hBound
  have hDiv : d ≤ 112 / (length - 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < length - 1)).2
    rw [Nat.mul_comm]
    omega
  have hOffset : d - 1 ∈ List.range (112 / (length - 1)) :=
    List.mem_range.mpr (by omega)
  have hStep : d - 1 + 1 = d := by omega
  unfold checkProgressions at hCheck
  have hForDifference := List.all_eq_true.mp hCheck (d - 1) hOffset
  dsimp only at hForDifference
  rw [hStep] at hForDifference
  have hStart : a ∈ List.range (113 - (length - 1) * d) :=
    List.mem_range.mpr (by omega)
  have hForStart := List.all_eq_true.mp hForDifference a hStart
  by_contra! hAll
  have hAllTrue : (List.range length).all
      (fun t => word.testBit (a + t * d) == color) = true := by
    apply List.all_eq_true.mpr
    intro t ht
    simp only [hAll t (List.mem_range.mp ht), beq_self_eq_true]
  simp [hAllTrue] at hForStart

private def checkWord (word : ℕ) : Bool :=
  decide (word < 2 ^ 113) && (checkProgressions word 3 true && checkProgressions word 11 false)

set_option maxRecDepth 4000 in
private theorem all_checks_pass : coloringWords113.all checkWord = true := by
  decide +kernel

/-- Each listed word encodes a valid coloring of all 113 positions. -/
theorem listed_coloring_valid {word : ℕ} (h : word ∈ coloringWords113) :
    word < 2 ^ 113 ∧ AvoidsProgression113 word 3 true ∧ AvoidsProgression113 word 11 false := by
  have check := List.all_eq_true.mp all_checks_pass word h
  obtain ⟨hBound, both⟩ := Bool.and_eq_true.mp check
  obtain ⟨hRed, hBlue⟩ := Bool.and_eq_true.mp both
  exact ⟨of_decide_eq_true hBound, avoids_of_check (by decide) hRed, avoids_of_check (by decide) hBlue⟩

theorem coloring_words_length : coloringWords113.length = 30 := by decide

theorem coloring_words_distinct : coloringWords113.Nodup := by decide

private def redCount (word : ℕ) : ℕ :=
  ((List.range 113).filter word.testBit).length

theorem coloring_words_red_histogram :
    [19, 20, 21, 22].map (fun count =>
      (coloringWords113.filter fun w => redCount w == count).length) = [4, 8, 12, 6] := by
  decide +kernel

end Green14

#print axioms Green14.listed_coloring_valid
#print axioms Green14.coloring_words_length
#print axioms Green14.coloring_words_distinct
#print axioms Green14.coloring_words_red_histogram
