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

private def colorMask (word : ℕ) (color : Bool) : ℕ :=
  if color then word else (2 ^ 113 - 1) ^^^ word

private theorem colorMask_bit {word j : ℕ} {color : Bool} (hj : j < 113) :
    (colorMask word color).testBit j = true ↔ word.testBit j = color := by
  cases color
  · have hOnes : (2 ^ 113 - 1 : ℕ).testBit j = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hj
    change (((2 ^ 113 - 1 : ℕ) ^^^ word).testBit j = true) ↔ word.testBit j = false
    rw [Nat.testBit_xor, hOnes]
    cases hBit : word.testBit j <;> decide
  · simp [colorMask]

private def intersection (mask length d : ℕ) : ℕ :=
  (List.range length).foldl (fun acc t => acc &&& (mask >>> (t * d))) mask

private theorem intersection_bit (ts : List ℕ) (mask d a seed : ℕ) :
    ((ts.foldl (fun acc t => acc &&& (mask >>> (t * d))) seed).testBit a) =
      (seed.testBit a && ts.all fun t => mask.testBit (a + t * d)) := by
  induction ts generalizing seed with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_and, Nat.testBit_shiftRight,
      List.all_cons, Nat.add_comm (t * d) a, Bool.and_assoc]

private def checkProgressions (word length : ℕ) (color : Bool) : Bool :=
  (List.range (112 / (length - 1))).all fun offset =>
    intersection (colorMask word color) length (offset + 1) == 0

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
  rw [hStep] at hForDifference
  let mask := colorMask word color
  have hZero : intersection mask length d = 0 := by simpa [mask] using hForDifference
  by_contra! hAll
  have hMono (t : ℕ) (ht : t < length) : mask.testBit (a + t * d) = true := by
    have htMul := Nat.mul_le_mul_right d (show t ≤ length - 1 by omega)
    have hPos : a + t * d < 113 := by omega
    exact (colorMask_bit hPos).2 (hAll t ht)
  have hStart : mask.testBit a = true := by simpa using hMono 0 (by omega)
  have hBits : (List.range length).all (fun t => mask.testBit (a + t * d)) = true := by
    apply List.all_eq_true.mpr
    exact fun t ht => hMono t (List.mem_range.mp ht)
  have hBit := intersection_bit (List.range length) mask d a mask
  change (intersection mask length d).testBit a = _ at hBit
  simp [hZero, hStart, hBits] at hBit

private def checkWord (word : ℕ) : Bool :=
  decide (word < 2 ^ 113) && (checkProgressions word 3 true && checkProgressions word 11 false)

section WordChecks

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- Separate declarations keep the kernel's memory use bounded during certificate checking. -/
private theorem word1_checked : checkWord 5074325900406684955466587637761 = true := by decide +kernel
private theorem word2_checked : checkWord 5074325900406684955466587637768 = true := by decide +kernel
private theorem word3_checked : checkWord 5074325900406684955466587637769 = true := by decide +kernel
private theorem word4_checked : checkWord 10201871192909789256763483619585 = true := by decide +kernel
private theorem word5_checked : checkWord 10201871192909789256763483619713 = true := by decide +kernel
private theorem word6_checked : checkWord 10201871192909789256780663488769 = true := by decide +kernel
private theorem word7_checked : checkWord 10201871192909789256780663488897 = true := by decide +kernel
private theorem word8_checked : checkWord 10938448840821371114910126179584 = true := by decide +kernel
private theorem word9_checked : checkWord 10938448840821371114910126179600 = true := by decide +kernel
private theorem word10_checked : checkWord 10958255276987027391993924814080 = true := by decide +kernel
private theorem word11_checked : checkWord 10958255276987027391993924814096 = true := by decide +kernel
private theorem word12_checked : checkWord 10958255881449937199308512167168 = true := by decide +kernel
private theorem word13_checked : checkWord 10958255881449937199308512167184 = true := by decide +kernel
private theorem word14_checked : checkWord 25356493758370176117956148503040 = true := by decide +kernel
private theorem word15_checked : checkWord 25356493758370176117964738175488 = true := by decide +kernel
private theorem word16_checked : checkWord 25356493758370176117964738437632 = true := by decide +kernel
private theorem word17_checked : checkWord 50766690400213130104657986191617 = true := by decide +kernel
private theorem word18_checked : checkWord 50766690400213130104675166060801 = true := by decide +kernel
private theorem word19_checked : checkWord 349875047416796902901112169079296 = true := by decide +kernel
private theorem word20_checked : checkWord 349875047416796902901120758751744 = true := by decide +kernel
private theorem word21_checked : checkWord 349875047416796902901120759013888 = true := by decide +kernel
private theorem word22_checked : checkWord 651691560425550370043527765689344 = true := by decide +kernel
private theorem word23_checked : checkWord 5194951311643524545007712053756928 = true := by decide +kernel
private theorem word24_checked : checkWord 5212594510323100820575781696963072 = true := by decide +kernel
private theorem word25_checked : checkWord 5212594510323100820575781696963200 = true := by decide +kernel
private theorem word26_checked : checkWord 5212594510625332275479438990639616 = true := by decide +kernel
private theorem word27_checked : checkWord 5212594510625332275479438990639744 = true := by decide +kernel
private theorem word28_checked : checkWord 5253159329530404161423676199535104 = true := by decide +kernel
private theorem word29_checked : checkWord 5253159329832635616327333493211648 = true := by decide +kernel
private theorem word30_checked : checkWord 5843988418960377998574024094909440 = true := by decide +kernel

private theorem all_checks_pass : coloringWords113.all checkWord = true := by
  simp only [coloringWords113, List.all_cons, List.all_nil,
    word1_checked, word2_checked, word3_checked, word4_checked, word5_checked, word6_checked,
    word7_checked, word8_checked, word9_checked, word10_checked, word11_checked, word12_checked,
    word13_checked, word14_checked, word15_checked, word16_checked, word17_checked, word18_checked,
    word19_checked, word20_checked, word21_checked, word22_checked, word23_checked, word24_checked,
    word25_checked, word26_checked, word27_checked, word28_checked, word29_checked, word30_checked,
    Bool.true_and]

end WordChecks

/-- Each listed word encodes a valid coloring of all 113 positions. -/
theorem listed_coloring_valid {word : ℕ} (h : word ∈ coloringWords113) :
    word < 2 ^ 113 ∧ AvoidsProgression113 word 3 true ∧ AvoidsProgression113 word 11 false := by
  have check := List.all_eq_true.mp all_checks_pass word h
  obtain ⟨hBound, both⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨hRed, hBlue⟩ := Bool.and_eq_true_iff.mp both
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
