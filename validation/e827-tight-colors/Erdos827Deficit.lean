import Lean

namespace Erdos827Deficit

theorem pairsOutsideFace {cross inner outside : Nat}
    (crossCap : cross ≤ 5 + outside)
    (innerCap : 2 * inner + cross ≤ 10 + 3 * outside)
    (cover : 10 ≤ cross + inner) : 2 ≤ outside := by
  omega

theorem chargeNoShared {triples weight : Nat}
    (tripleCap : triples ≤ 20) (weightFloor : 4200 ≤ weight) :
    175 * triples ≤ weight := by
  omega

theorem chargeOneShared {triples weight : Nat}
    (tripleCap : triples ≤ 10) (weightFloor : 1995 ≤ weight) :
    175 * triples ≤ weight := by
  omega

theorem chargeTwoSmall {triples weight : Nat}
    (tripleCap : triples ≤ 4) (weightFloor : 700 ≤ weight) :
    175 * triples ≤ weight := by
  omega

theorem chargeTwoLarge {triples weight : Nat}
    (tripleCap : triples ≤ 4) (weightFloor : 525 ≤ weight) :
    175 * triples ≤ weight + 175 := by
  omega

theorem chargeThreeOrMore {triples weight : Nat}
    (tripleCap : triples ≤ 1) (weightFloor : 525 ≤ weight) :
    175 * triples ≤ weight := by
  omega

theorem lowSlackCount {badFour excess partialFive pairs triples exceptional slack : Nat}
    (degreeCount : 4 * badFour ≤ triples + 15540 + 2 * excess + 12 * partialFive)
    (excessCap : 8 * excess ≤ slack) (partialCap : 12 * partialFive ≤ slack)
    (pairCap : 20 * pairs ≤ slack)
    (tripleCharge : 175 * triples ≤ 840 * pairs + 175 * exceptional)
    (exceptionCap : exceptional ≤ 16) :
    400 * badFour ≤ 1555600 + 149 * slack := by
  omega

theorem currentBoundary {parallelograms orthocentric slack : Nat}
    (many : 154 ≤ parallelograms)
    (balance : slack + 596 * parallelograms + 2980 * orthocentric = 94596) :
    orthocentric = 0 ∧ slack ≤ 2812 := by
  omega

theorem excludeCurrentBoundary {badFour parallelograms slack : Nat}
    (many : 154 ≤ parallelograms) (sum : badFour + parallelograms = 5091)
    (balance : slack + 596 * parallelograms = 94596)
    (count : 400 * badFour ≤ 1555600 + 149 * slack) : False := by
  omega

theorem lowerBoundary {parallelograms orthocentric slack : Nat}
    (many : 156 ≤ parallelograms)
    (balance : slack + 596 * parallelograms + 2980 * orthocentric = 95512) :
    orthocentric = 0 ∧ slack ≤ 2812 := by
  omega

theorem excludeLowerBoundary {badFour parallelograms slack : Nat}
    (many : 156 ≤ parallelograms) (sum : badFour + parallelograms = 5092)
    (balance : slack + 596 * parallelograms = 95512)
    (count : 400 * badFour ≤ 1555600 + 149 * slack) : False := by
  omega

end Erdos827Deficit

#print axioms Erdos827Deficit.pairsOutsideFace
#print axioms Erdos827Deficit.lowSlackCount
#print axioms Erdos827Deficit.excludeCurrentBoundary
#print axioms Erdos827Deficit.excludeLowerBoundary
