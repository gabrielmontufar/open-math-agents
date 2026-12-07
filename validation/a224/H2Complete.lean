import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

namespace A224BoxBounds

/-- Lower count fractions bound the quotient from above on an entire interval. -/
theorem upper_quotient {n nMin A k lo den : Nat}
    (hnMin : 0 < nMin) (hden : 0 < den) (hn : nMin ≤ n)
    (hlo : lo*n ≤ den*A) (heq : n*n = k*A*(A-1)+1) :
    k*lo*(lo*nMin-den) < den*den*nMin := by
  have hdiff : (lo*nMin-den)*n ≤ (den*nMin)*(A-1) := calc
    _ = (lo*n)*nMin-den*n := by
      rw [Nat.mul_sub_right_distrib]
      have hreorder : (lo*nMin)*n = (lo*n)*nMin := by ac_rfl
      rw [hreorder]
    _ ≤ (den*A)*nMin-den*n := Nat.sub_le_sub_right (Nat.mul_le_mul_right nMin hlo) _
    _ ≤ (den*A)*nMin-den*nMin :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_left den hn) _
    _ = _ := by
      rw [Nat.mul_sub_left_distrib,Nat.mul_one]
      have hreorder : (den*A)*nMin = (den*nMin)*A := by ac_rfl
      rw [hreorder]
  have hs : (k*lo*(lo*nMin-den))*(n*n) < (den*den*nMin)*(n*n) := calc
    _ = k*((lo*n)*((lo*nMin-den)*n)) := by ac_rfl
    _ ≤ k*((den*A)*((den*nMin)*(A-1))) := Nat.mul_le_mul_left k (Nat.mul_le_mul hlo hdiff)
    _ = (den*den*nMin)*(k*A*(A-1)) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left (by rw [heq]; exact Nat.lt_succ_self _)
      (Nat.mul_pos (Nat.mul_pos hden hden) hnMin)
  exact Nat.lt_of_mul_lt_mul_right hs

/-- Upper count fractions bound the quotient from below on an entire interval. -/
theorem lower_quotient {n nMin A k hi den : Nat}
    (hn : nMin ≤ n) (hhi : den*A ≤ hi*n)
    (heq : n*n = k*A*(A-1)+1) :
    den*den*(nMin*nMin-1) ≤ k*hi*hi*(nMin*nMin) := by
  have hN : nMin*nMin ≤ n*n := Nat.mul_le_mul hn hn
  have hdiff : (nMin*nMin-1)*(n*n) ≤ (n*n-1)*(nMin*nMin) := calc
    _ = (nMin*nMin)*(n*n)-n*n := by rw [Nat.mul_sub_right_distrib,Nat.one_mul]
    _ ≤ (n*n)*(nMin*nMin)-nMin*nMin := by
      rw [Nat.mul_comm (nMin*nMin) (n*n)]
      exact Nat.sub_le_sub_left hN _
    _ = _ := by rw [Nat.mul_sub_right_distrib,Nat.one_mul]
  have hsub : n*n-1 = k*A*(A-1) := by rw [heq,Nat.add_sub_cancel]
  have hhi' : den*(A-1) ≤ hi*n :=
    Nat.le_trans (Nat.mul_le_mul_left den (Nat.sub_le _ _)) hhi
  have hpos : 0 < n*n := by rw [heq]; exact Nat.succ_pos _
  have hscaled : (den*den*(nMin*nMin-1))*(n*n) ≤ (k*hi*hi*(nMin*nMin))*(n*n) := calc
    _ = (den*den)*((nMin*nMin-1)*(n*n)) := by ac_rfl
    _ ≤ (den*den)*((n*n-1)*(nMin*nMin)) := Nat.mul_le_mul_left _ hdiff
    _ = (nMin*nMin)*(k*((den*A)*(den*(A-1)))) := by rw [hsub]; ac_rfl
    _ ≤ (nMin*nMin)*(k*((hi*n)*(hi*n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hhi hhi'))
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hscaled hpos

/-- Nonzero-square correction for a prime power, including the zero residue separately. -/
def correction (p e : Nat) : Nat := if e % 2 = 0 then p+2 else 2*p+1

theorem correction_limits {p e : Nat} (hp : 1 ≤ p) :
    p+2 ≤ correction p e ∧ correction p e ≤ 2*p+1 := by
  have h : p+2 ≤ 2*p+1 := calc
    p+2 = p+1+1 := by rw [Nat.add_assoc]
    _ ≤ p+p+1 := Nat.add_le_add_right (Nat.add_le_add_left hp _) _
    _ = _ := by
      change _ = (1+1)*p+1
      rw [Nat.add_mul,Nat.one_mul]
  by_cases he : e % 2 = 0
  · simp [correction,he,h]
  · simp [correction,he,h]

theorem scaled_correction {p e f : Nat} (hp : 1 ≤ p) (hef : e ≤ f) :
    p^e*correction p f ≤ p^f*correction p e := by
  by_cases heq : e = f
  · simp [heq]
  have hstep : e+1 ≤ f := Nat.lt_of_le_of_ne hef heq
  have hPos : 0 < p := hp
  have hpSq : 1 ≤ p*p := Nat.mul_le_mul hp hp
  have htwice : 2*p+1 ≤ p*(p+2) := calc
    _ ≤ 2*p+p*p := Nat.add_le_add_left hpSq _
    _ = _ := by rw [Nat.mul_add,Nat.mul_comm 2 p,Nat.add_comm]
  calc
    _ ≤ p^e*(2*p+1) := Nat.mul_le_mul_left _ (correction_limits hp).2
    _ ≤ p^e*(p*(p+2)) := Nat.mul_le_mul_left _ htwice
    _ ≤ p^e*(p*correction p e) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (correction_limits hp).1)
    _ = p^(e+1)*correction p e := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hPos hstep)

/-- The density of squares at a fixed odd prime decreases as its exponent grows. -/
theorem count_tail_upper {p e f a b : Nat} (hp : 1 ≤ p) (hef : e ≤ f)
    (ha : 2*(p+1)*a = p*p^e+correction p e)
    (hb : 2*(p+1)*b = p*p^f+correction p f) : p^e*b ≤ p^f*a := by
  have hcor : p^e*correction p f ≤ p^f*correction p e := scaled_correction hp hef
  have hpos : 0 < 2*(p+1) := Nat.mul_pos (by decide) (Nat.succ_pos p)
  apply Nat.le_of_mul_le_mul_left (c := 2*(p+1)) _ hpos
  calc
    _ = p^e*(2*(p+1)*b) := by ac_rfl
    _ = p^e*(p*p^f+correction p f) := by rw [hb]
    _ = p^e*(p*p^f)+p^e*correction p f := by rw [Nat.mul_add]
    _ ≤ p^e*(p*p^f)+p^f*correction p e := Nat.add_le_add_left hcor _
    _ = p^f*(p*p^e+correction p e) := by rw [Nat.mul_add]; ac_rfl
    _ = _ := by rw [← ha]; ac_rfl

/-- Lower bound for the count fraction on a repeated-power interval. -/
theorem variable_base_tail_lower {floor p e a : Nat} (hp : floor ≤ p)
    (ha : 2*(p+1)*a = p*p^e+correction p e) : floor*p^e ≤ 2*(floor+1)*a := by
  have hcoeff : (p+1)*floor ≤ (floor+1)*p := calc
    _ = p*floor+floor := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ p*floor+p := Nat.add_le_add_left hp _
    _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm floor p]
  apply Nat.le_of_mul_le_mul_left (c := p+1) _ (Nat.succ_pos p)
  calc
    _ = ((p+1)*floor)*p^e := by ac_rfl
    _ ≤ ((floor+1)*p)*p^e := Nat.mul_le_mul_right _ hcoeff
    _ ≤ ((floor+1)*p)*p^e+(floor+1)*correction p e := Nat.le_add_right _ _
    _ = (floor+1)*(p*p^e+correction p e) := by rw [Nat.mul_add,Nat.mul_assoc]
    _ = _ := by rw [← ha]; ac_rfl

theorem repeated_density {p e a : Nat} (hp : 3 ≤ p) (he : 2 ≤ e)
    (ha : 2*(p+1)*a = p*p^e+correction p e) : 2*a ≤ p^e := by
  have hp' : 1 ≤ p := Nat.le_trans (by decide) hp
  have hcor : correction p e ≤ p^e := calc
    _ ≤ 2*p+1 := (correction_limits hp').2
    _ ≤ 2*p+p := Nat.add_le_add_left hp' _
    _ = 3*p := by
      change _ = (2+1)*p
      rw [Nat.add_mul,Nat.one_mul]
    _ ≤ p*p := Nat.mul_le_mul_right _ hp
    _ = p^2 := by simp [Nat.pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right hp' he
  apply Nat.le_of_mul_le_mul_left (c := p+1) _ (Nat.succ_pos p)
  calc
    _ = 2*(p+1)*a := by ac_rfl
    _ = p*p^e+correction p e := ha
    _ ≤ p*p^e+p^e := Nat.add_le_add_left hcor _
    _ = _ := by rw [Nat.add_mul,Nat.one_mul]

private theorem fixed_base_tail_upper {p e f a : Nat} (hp : 1 ≤ p) (hef : e ≤ f)
    (ha : 2*(p+1)*a = p*p^f+correction p f) :
    (2*(p+1)*p^e)*a ≤ (p*p^e+correction p e)*p^f := calc
  _ = p^e*(2*(p+1)*a) := by ac_rfl
  _ = p^e*(p*p^f+correction p f) := by rw [ha]
  _ = p^e*(p*p^f)+p^e*correction p f := by rw [Nat.mul_add]
  _ ≤ p^e*(p*p^f)+p^f*correction p e := Nat.add_le_add_left (scaled_correction hp hef) _
  _ = _ := by rw [Nat.add_mul]; ac_rfl

structure Range where
  lower : Nat
  fixed : Bool

def Range.Contains (d : Range) (x : Nat) : Prop :=
  d.lower ≤ x ∧ (d.fixed = true → x = d.lower)

structure CountBounds where
  minModulus : Nat
  loNum : Nat
  loDen : Nat
  hiNum : Nat
  hiDen : Nat

structure CountBounds.Covers (b : CountBounds) (modulus count : Nat) : Prop where
  minPos : 0 < b.minModulus
  loDenPos : 0 < b.loDen
  modulusAtLeast : b.minModulus ≤ modulus
  lowerFraction : b.loNum*modulus ≤ b.loDen*count
  upperFraction : b.hiDen*count ≤ b.hiNum*modulus

def repeatedBounds (base exponent : Range) : CountBounds :=
  let p := base.lower
  let e := exponent.lower
  let u := p^e
  let n := p*u+correction p e
  let d := 2*(p+1)*u
  if base.fixed then
    if exponent.fixed then ⟨u,n,d,n,d⟩ else ⟨u,p,2*(p+1),n,d⟩
  else ⟨u,p,2*(p+1),1,2⟩

theorem repeatedBounds_covers {base exponent : Range} {p e a : Nat}
    (hpMin : 3 ≤ base.lower) (heMin : 2 ≤ exponent.lower)
    (hp : base.Contains p) (he : exponent.Contains e)
    (ha : 2*(p+1)*a = p*p^e+correction p e) :
    (repeatedBounds base exponent).Covers (p^e) a := by
  have hMin : 0 < base.lower := Nat.lt_of_lt_of_le (by decide : 0 < 3) hpMin
  have hpPos : 0 < p := Nat.lt_of_lt_of_le hMin hp.1
  have huPos : 0 < base.lower^exponent.lower := Nat.pow_pos hMin
  have hu : base.lower^exponent.lower ≤ p^e :=
    Nat.le_trans (Nat.pow_le_pow_left hp.1 _) (Nat.pow_le_pow_right hpPos he.1)
  have hden : 0 < 2*(base.lower+1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
  by_cases hb : base.fixed = true
  · have hpEq := hp.2 hb
    by_cases hf : exponent.fixed = true
    · have heEq := he.2 hf
      have hs : (p*p^e+correction p e)*p^e = (2*(p+1)*p^e)*a := by rw [← ha]; ac_rfl
      simp only [repeatedBounds,if_pos hb,if_pos hf,← hpEq,← heEq]
      exact ⟨Nat.pow_pos hpPos, Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos p)) (Nat.pow_pos hpPos),
        Nat.le_refl _,Nat.le_of_eq hs,Nat.le_of_eq hs.symm⟩
    · simp only [repeatedBounds,if_pos hb,if_neg hf]
      refine ⟨huPos,hden,hu,variable_base_tail_lower hp.1 ha,?_⟩
      change (2*(base.lower+1)*base.lower^exponent.lower)*a ≤
        (base.lower*base.lower^exponent.lower+correction base.lower exponent.lower)*p^e
      rw [← hpEq]
      exact fixed_base_tail_upper hpPos he.1 ha
  · simp only [repeatedBounds,if_neg hb]
    refine ⟨huPos,hden,hu,variable_base_tail_lower hp.1 ha,?_⟩
    change 2*a ≤ 1*p^e
    rw [Nat.one_mul]
    exact repeated_density (Nat.le_trans hpMin hp.1) (Nat.le_trans heMin he.1) ha

def firstPowerBounds (prime : Range) : CountBounds :=
  let r := prime.lower
  if prime.fixed then ⟨r,r+1,2*r,r+1,2*r⟩ else ⟨r,1,2,r+1,2*r⟩

theorem firstPowerBounds_covers {prime : Range} {r a : Nat}
    (hMin : 0 < prime.lower) (hr : prime.Contains r) (ha : 2*a = r+1) :
    (firstPowerBounds prime).Covers r a := by
  have htop : (2*prime.lower)*a ≤ (prime.lower+1)*r := calc
    _ = prime.lower*(2*a) := by ac_rfl
    _ = prime.lower*(r+1) := by rw [ha]
    _ = prime.lower*r+prime.lower := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ prime.lower*r+r := Nat.add_le_add_left hr.1 _
    _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  by_cases hf : prime.fixed = true
  · have hrEq := hr.2 hf
    simp only [firstPowerBounds,if_pos hf,← hrEq]
    have heq : (r+1)*r = (2*r)*a := by rw [← ha]; ac_rfl
    exact ⟨Nat.lt_of_lt_of_le hMin hr.1,Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le hMin hr.1),
      Nat.le_refl _,Nat.le_of_eq heq,Nat.le_of_eq heq.symm⟩
  · simp only [firstPowerBounds,if_neg hf]
    refine ⟨hMin,(by decide : 0 < 2),hr.1,?_,htop⟩
    change 1*r ≤ 2*a
    rw [Nat.one_mul,ha]
    exact Nat.le_add_right _ _

def CountBounds.combine (a b c : CountBounds) : CountBounds :=
  ⟨a.minModulus*b.minModulus*c.minModulus,a.loNum*b.loNum*c.loNum,a.loDen*b.loDen*c.loDen,
    a.hiNum*b.hiNum*c.hiNum,a.hiDen*b.hiDen*c.hiDen⟩

theorem CountBounds.Covers.combine {a b c : CountBounds} {u v w x y z : Nat}
    (ha : a.Covers u x) (hb : b.Covers v y) (hc : c.Covers w z) :
    (a.combine b c).Covers (u*v*w) (x*y*z) := by
  constructor
  · exact Nat.mul_pos (Nat.mul_pos ha.minPos hb.minPos) hc.minPos
  · exact Nat.mul_pos (Nat.mul_pos ha.loDenPos hb.loDenPos) hc.loDenPos
  · exact Nat.mul_le_mul (Nat.mul_le_mul ha.modulusAtLeast hb.modulusAtLeast) hc.modulusAtLeast
  · dsimp only [CountBounds.combine]
    calc
      _ = (a.loNum*u)*(b.loNum*v)*(c.loNum*w) := by ac_rfl
      _ ≤ (a.loDen*x)*(b.loDen*y)*(c.loDen*z) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha.lowerFraction hb.lowerFraction) hc.lowerFraction
      _ = _ := by ac_rfl
  · dsimp only [CountBounds.combine]
    calc
      _ = (a.hiDen*x)*(b.hiDen*y)*(c.hiDen*z) := by ac_rfl
      _ ≤ (a.hiNum*u)*(b.hiNum*v)*(c.hiNum*w) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha.upperFraction hb.upperFraction) hc.upperFraction
      _ = _ := by ac_rfl

def CountBounds.permits (b : CountBounds) (k : Nat) : Bool :=
  decide (b.hiDen*b.hiDen*(b.minModulus*b.minModulus-1) ≤ k*b.hiNum*b.hiNum*(b.minModulus*b.minModulus)
      ∧ k*b.loNum*(b.loNum*b.minModulus-b.loDen) < b.loDen*b.loDen*b.minModulus)

theorem CountBounds.Covers.permits_of_eq {a : CountBounds} {n A k : Nat}
    (h : a.Covers n A) (heq : n*n = k*A*(A-1)+1) : a.permits k = true := by
  unfold CountBounds.permits
  rw [decide_eq_true_eq]
  exact ⟨lower_quotient h.modulusAtLeast h.upperFraction heq,
    upper_quotient h.minPos h.loDenPos h.modulusAtLeast h.lowerFraction heq⟩

/-- The upper endpoint test for the prime of exponent one is sound on the full tail. -/
theorem lastPrime_lt_cut {m A r cut k hi den : Nat} (hden : 0 < den)
    (hhi : den*A ≤ hi*m)
    (hwindow : 4*((m*r)*(m*r)) < k*((A*(r+1))*(A*(r+1))))
    (hcut : k*((hi*(cut+1))*(hi*(cut+1))) ≤ 4*((den*cut)*(den*cut))) : r < cut := by
  have hscaled : (4*((den*r)*(den*r)))*(m*m) < (k*((hi*(r+1))*(hi*(r+1))))*(m*m) := calc
    _ = (den*den)*(4*((m*r)*(m*r))) := by ac_rfl
    _ < (den*den)*(k*((A*(r+1))*(A*(r+1)))) :=
      Nat.mul_lt_mul_of_pos_left hwindow (Nat.mul_pos hden hden)
    _ = (k*((r+1)*(r+1)))*((den*A)*(den*A)) := by ac_rfl
    _ ≤ (k*((r+1)*(r+1)))*((hi*m)*(hi*m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hhi hhi)
    _ = _ := by ac_rfl
  have hcurrent := Nat.lt_of_mul_lt_mul_right hscaled
  apply Nat.lt_of_not_ge
  intro hrc
  have hratio : cut*(r+1) ≤ r*(cut+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one,Nat.mul_comm cut r]
    exact Nat.add_le_add_left hrc _
  have hscaledCut :
      (k*((hi*(r+1))*(hi*(r+1))))*((cut+1)*(cut+1)) ≤
        (4*((den*r)*(den*r)))*((cut+1)*(cut+1)) := calc
    _ = (k*((hi*(cut+1))*(hi*(cut+1))))*((r+1)*(r+1)) := by ac_rfl
    _ ≤ (4*((den*cut)*(den*cut)))*((r+1)*(r+1)) := Nat.mul_le_mul_right _ hcut
    _ = (4*(den*den))*((cut*(r+1))*(cut*(r+1))) := by ac_rfl
    _ ≤ (4*(den*den))*((r*(cut+1))*(r*(cut+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hratio hratio)
    _ = _ := by ac_rfl
  exact Nat.not_lt_of_ge
    (Nat.le_of_mul_le_mul_right hscaledCut (Nat.mul_pos (Nat.succ_pos cut) (Nat.succ_pos cut))) hcurrent

def lastDenominator (floor r : Nat) : Nat := (r+1)*(floor*(r+1)-2)

private theorem lastDenominator_mono_ratio {floor r cut : Nat} (hfloor : 2 ≤ floor)
    (hrc : r ≤ cut) : (r*r)*lastDenominator floor cut ≤ (cut*cut)*lastDenominator floor r := by
  have h1 : r*(cut+1) ≤ cut*(r+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one,Nat.mul_comm r cut]
    exact Nat.add_le_add_left hrc _
  have hexpand (x : Nat) : floor*(x+1)-2 = floor*x+(floor-2) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_assoc hfloor]
  have h2 : r*(floor*(cut+1)-2) ≤ cut*(floor*(r+1)-2) := calc
    _ = (floor*(r*cut))+r*(floor-2) := by rw [hexpand,Nat.mul_add]; ac_rfl
    _ ≤ (floor*(r*cut))+cut*(floor-2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hrc) _
    _ = _ := by rw [hexpand,Nat.mul_add]; ac_rfl
  unfold lastDenominator
  calc
    _ = (r*(cut+1))*(r*(floor*(cut+1)-2)) := by ac_rfl
    _ ≤ (cut*(r+1))*(cut*(floor*(r+1)-2)) := Nat.mul_le_mul h1 h2
    _ = _ := by ac_rfl

/-- The lower endpoint test for the prime of exponent one is sound below the cut. -/
theorem lastPrime_gt_cut {m A r cut k lo den amin : Nat} (hden : 0 < den)
    (hcutPos : 0 < cut) (hmin : 2 ≤ amin) (hA : amin ≤ A)
    (hlo : lo*m ≤ den*A)
    (hwindow : k*(A*(r+1))*(A*(r+1)-2) < 4*((m*r)*(m*r)))
    (hcut : 4*(den*den)*amin*(cut*cut) ≤ k*(lo*lo)*lastDenominator amin cut) : cut < r := by
  have haCmp : A*(amin*(r+1)-2) ≤ amin*(A*(r+1)-2) := calc
    _ = (A*amin)*(r+1)-A*2 := by rw [Nat.mul_sub_left_distrib,Nat.mul_assoc]
    _ ≤ (amin*A)*(r+1)-amin*2 := by
      rw [Nat.mul_comm A amin]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right 2 hA) _
    _ = _ := by rw [Nat.mul_sub_left_distrib,Nat.mul_assoc]
  have hamPos : 0 < amin := Nat.lt_of_lt_of_le (by decide : 0 < 2) hmin
  have hscaled :
      (k*(lo*lo)*lastDenominator amin r)*(m*m) < (4*(den*den)*amin*(r*r))*(m*m) := calc
    _ = (k*lastDenominator amin r)*((lo*m)*(lo*m)) := by ac_rfl
    _ ≤ (k*lastDenominator amin r)*((den*A)*(den*A)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hlo hlo)
    _ = ((den*den)*(k*A*(r+1)))*(A*(amin*(r+1)-2)) := by unfold lastDenominator; ac_rfl
    _ ≤ ((den*den)*(k*A*(r+1)))*(amin*(A*(r+1)-2)) := Nat.mul_le_mul_left _ haCmp
    _ = ((den*den)*amin)*(k*(A*(r+1))*(A*(r+1)-2)) := by ac_rfl
    _ < ((den*den)*amin)*(4*((m*r)*(m*r))) :=
      Nat.mul_lt_mul_of_pos_left hwindow (Nat.mul_pos (Nat.mul_pos hden hden) hamPos)
    _ = _ := by ac_rfl
  have hcurrent := Nat.lt_of_mul_lt_mul_right hscaled
  apply Nat.lt_of_not_ge
  intro hrc
  have hlarge : 2 < amin*(cut+1) :=
    Nat.lt_of_lt_of_le (by decide : 2 < 2*2) (Nat.mul_le_mul hmin (Nat.add_le_add_right hcutPos 1))
  have hpos : 0 < lastDenominator amin cut := Nat.mul_pos (Nat.succ_pos cut) (Nat.sub_pos_of_lt hlarge)
  have hscaledCut :
      (4*(den*den)*amin*(r*r))*lastDenominator amin cut ≤
        (k*(lo*lo)*lastDenominator amin r)*lastDenominator amin cut := calc
    _ = (4*(den*den)*amin)*((r*r)*lastDenominator amin cut) := by ac_rfl
    _ ≤ (4*(den*den)*amin)*((cut*cut)*lastDenominator amin r) :=
      Nat.mul_le_mul_left _ (lastDenominator_mono_ratio hmin hrc)
    _ = (4*(den*den)*amin*(cut*cut))*lastDenominator amin r := by ac_rfl
    _ ≤ (k*(lo*lo)*lastDenominator amin cut)*lastDenominator amin r := Nat.mul_le_mul_right _ hcut
    _ = _ := by ac_rfl
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right hscaledCut hpos) hcurrent

end A224BoxBounds

namespace A224LastPrimeWindow

private theorem quotient_above_square {n A k : Nat} (hA : 2 ≤ A) (hk : 0 < k)
    (h : n*n = k*A*(A-1)+1) : n*n < k*(A*A) := by
  have hOne : 1 ≤ A := Nat.le_trans (by decide) hA
  have hkr : 1 < k*A :=
    Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.mul_le_mul (Nat.succ_le_of_lt hk) hA)
  calc
    n*n = k*A*(A-1)+1 := h
    _ < k*A*(A-1)+k*A := Nat.add_lt_add_left hkr _
    _ = (k*A)*((A-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = k*(A*A) := by rw [Nat.sub_add_cancel hOne, Nat.mul_assoc]

/-- Compare the last prime-power count with the count at exponent two. -/
theorem repeated_window {m a r u b b2 c k : Nat}
    (hr : 0 < r) (hk : 0 < k) (hA : 2 ≤ a*b)
    (hcount : 2*(r+1)*b = r*u+c)
    (hcount2 : 2*(r+1)*b2 = r*(r*r)+(r+2))
    (hCorrection : (r*r)*c ≤ (r+2)*u)
    (hMargin : 2*(r+1) < a*c)
    (heq : (m*u)*(m*u) = k*(a*b)*(a*b-1)+1) :
    (m*m)*((r*r)*(r*r)) < k*((a*b2)*(a*b2)) ∧
      k*((a*r)*(a*r)) < (2*(r+1))*(2*(r+1))*(m*m) := by
  let d := 2*(r+1)
  let A := a*b
  let n := m*u
  have hd : 0 < d := Nat.mul_pos (by decide) (Nat.succ_pos r)
  have hApos : 0 < A := Nat.lt_of_lt_of_le (by decide : 0 < 2) hA
  have hr4 : 0 < (r*r)*(r*r) := Nat.mul_pos (Nat.mul_pos hr hr) (Nat.mul_pos hr hr)
  have hDensity : (r*r)*b ≤ u*b2 := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ hd
    calc
      d*((r*r)*b) = (r*r)*(d*b) := by ac_rfl
      _ = (r*r)*(r*u)+(r*r)*c := by rw [hcount, Nat.mul_add]
      _ ≤ (r*r)*(r*u)+(r+2)*u := Nat.add_le_add_left hCorrection _
      _ = u*(r*(r*r)+(r+2)) := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
      _ = d*(u*b2) := by rw [← hcount2]; ac_rfl
  have hSq := Nat.mul_le_mul_left a hDensity
  have hLower : ((m*m)*((r*r)*(r*r)))*(u*u) < (k*((a*b2)*(a*b2)))*(u*u) := calc
    _ = (n*n)*((r*r)*(r*r)) := by dsimp only [n]; ac_rfl
    _ < (k*(A*A))*((r*r)*(r*r)) := Nat.mul_lt_mul_of_pos_right (quotient_above_square hA hk heq) hr4
    _ = k*((a*((r*r)*b))*(a*((r*r)*b))) := by dsimp only [A]; ac_rfl
    _ ≤ k*((a*(u*b2))*(a*(u*b2))) := Nat.mul_le_mul_left k (Nat.mul_le_mul hSq hSq)
    _ = _ := by ac_rfl
  have hcountA : d*A = (a*r)*u + a*c := calc
    _ = a*(d*b) := by dsimp only [A]; ac_rfl
    _ = _ := by rw [hcount, Nat.mul_add, ← Nat.mul_assoc]
  have hLarge : a*r*u < d*(A-1) := by
    rw [Nat.mul_sub_left_distrib, hcountA, Nat.mul_one]
    exact Nat.lt_sub_iff_add_lt.mpr (Nat.add_lt_add_left hMargin _)
  have hLarge' : a*r*u ≤ d*A :=
    Nat.le_trans (Nat.le_of_lt hLarge) (Nat.mul_le_mul_left d (Nat.sub_le _ _))
  have hProd : (a*r*u)*(a*r*u) < (d*A)*(d*(A-1)) := calc
    _ ≤ (d*A)*(a*r*u) := Nat.mul_le_mul_right _ hLarge'
    _ < _ := Nat.mul_lt_mul_of_pos_left hLarge (Nat.mul_pos hd hApos)
  have hUpper : (k*((a*r)*(a*r)))*(u*u) < (d*d*(m*m))*(u*u) := calc
    _ = k*((a*r*u)*(a*r*u)) := by ac_rfl
    _ < k*((d*A)*(d*(A-1))) := Nat.mul_lt_mul_of_pos_left hProd hk
    _ = (d*d)*(k*A*(A-1)) := by ac_rfl
    _ < (d*d)*(n*n) :=
      Nat.mul_lt_mul_of_pos_left (by rw [heq]; exact Nat.lt_succ_self _) (Nat.mul_pos hd hd)
    _ = _ := by dsimp only [n]; ac_rfl
  exact ⟨Nat.lt_of_mul_lt_mul_right hLower, Nat.lt_of_mul_lt_mul_right hUpper⟩

/-- Cleared quotient bounds when the exponent of the largest prime is one. -/
theorem first_power_window {m a r b k : Nat} (hk : 0 < k) (hA : 2 ≤ a*b)
    (hcount : 2*b = r+1)
    (heq : (m*r)*(m*r) = k*(a*b)*(a*b-1)+1) :
    4*((m*r)*(m*r)) < k*((a*(r+1))*(a*(r+1))) ∧
      k*(a*(r+1))*(a*(r+1)-2) < 4*((m*r)*(m*r)) := by
  let A := a*b
  let n := m*r
  change n*n = k*A*(A-1)+1 at heq
  have hd : 2*A = a*(r+1) := calc
    _ = a*(2*b) := by dsimp only [A]; ac_rfl
    _ = _ := by rw [hcount]
  have hs : 2*(A-1) = a*(r+1)-2 := by rw [Nat.mul_sub_left_distrib, hd, Nat.mul_one]
  constructor
  · calc
      4*(n*n) < 4*(k*(A*A)) :=
        Nat.mul_lt_mul_of_pos_left (quotient_above_square hA hk heq) (by decide)
      _ = k*((2*A)*(2*A)) := by
        change (2*2)*(k*(A*A)) = _
        ac_rfl
      _ = _ := by rw [hd]
  · calc
      k*(a*(r+1))*(a*(r+1)-2) = k*(2*A)*(2*(A-1)) := by rw [hd, hs]
      _ = 4*(k*A*(A-1)) := by
        change _ = (2*2)*(k*A*(A-1))
        ac_rfl
      _ < 4*(n*n) :=
        Nat.mul_lt_mul_of_pos_left (by rw [heq]; exact Nat.lt_succ_self _) (by decide)

/-- A positive solution of the last-prime quadratic gives an integer discriminant witness. -/
theorem square_discriminant {a b c x : Nat} (hc : 0 < c)
    (h : a*(x*x) = b*x+c) : ∃ t : Nat, t*t = b*b+4*a*c := by
  have hx : b*x < (a*x)*x := by
    rw [Nat.mul_assoc, h]
    simpa only [Nat.add_zero] using Nat.add_lt_add_left hc (b*x)
  have hbx : b ≤ 2*a*x := calc
    b ≤ a*x := Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hx)
    _ = 1*a*x := by rw [Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1 ≤ 2))
  let t := 2*a*x-b
  have htb : t+b = 2*a*x := Nat.sub_add_cancel hbx
  have hsq : (t+b)*(t+b) = 2*b*(t+b)+4*a*c := calc
    _ = (2*a*x)*(2*a*x) := by rw [htb]
    _ = (4*a)*(a*(x*x)) := by
      change _ = ((2*2)*a)*(a*(x*x))
      ac_rfl
    _ = (4*a)*(b*x+c) := by rw [h]
    _ = _ := by
      rw [Nat.mul_add, htb]
      change ((2*2)*a)*(b*x)+4*a*c = (2*b)*(2*a*x)+4*a*c
      ac_rfl
  have twice (y z : Nat) : (2*y)*z = y*z+y*z := by
    change ((1+1)*y)*z = _
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
  have hcancel : t*t+(b*t+b*t+b*b) = (b*b+4*a*c)+(b*t+b*t+b*b) := calc
    _ = (t+b)*(t+b) := by simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
    _ = 2*b*(t+b)+4*a*c := hsq
    _ = _ := by rw [Nat.mul_add, twice b t, twice b b]; ac_rfl
  exact ⟨t, Nat.add_right_cancel hcancel⟩

private theorem doubled_count_square {A : Nat} (ha : 1 ≤ A) :
    (2*A-1)*(2*A-1) = 4*A*(A-1)+1 := by
  let a := A-1
  have hA : a+1 = A := Nat.sub_add_cancel ha
  have hsub : 2*A-1 = 2*a+1 := calc
    _ = 2*(a+1)-1 := by rw [hA]
    _ = _ := by rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  have hdouble : 2*a+2*a = 4*a := by
    change _ = (2+2)*a
    rw [Nat.add_mul]
  calc
    _ = (2*a+1)*(2*a+1) := by rw [hsub]
    _ = (2*a)*(2*a)+(2*a+2*a)+1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      ac_rfl
    _ = 4*(a+1)*a+1 := by
      rw [hdouble,Nat.mul_add 4 a 1,Nat.mul_one,Nat.add_mul (4*a) 4 a]
      change (2*a)*(2*a)+(2*2)*a+1 = ((2*2)*a)*a+(2*2)*a+1
      ac_rfl
    _ = _ := by rw [hA]

/-- Every divisor of the squared modulus imposes the quotient's square congruence. -/
theorem quotient_residue_of_dvd_square {n A k p : Nat} (hp : 1 < p) (nh : p ∣ n*n)
    (ha : 1 ≤ A) (hk : 4 ≤ k) (h : n*n = k*A*(A-1)+1) :
    ¬p ∣ k ∧ ((k*(2*A-1))*(k*(2*A-1))) % p = (k*(k-4)) % p := by
  have hnot : ¬p ∣ k := by
    intro hpk
    obtain ⟨v,hv⟩ := hpk
    have hz : p ∣ k*A*(A-1) := by
      refine ⟨v*A*(A-1), ?_⟩
      rw [hv]
      ac_rfl
    have hn0 := Nat.mod_eq_zero_of_dvd nh
    rw [h,Nat.add_mod,Nat.mod_eq_zero_of_dvd hz,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hp] at hn0
    exact Nat.noConfusion hn0
  have hconst : k*(k-4)+4*k = k*k := by
    rw [Nat.mul_comm 4 k,← Nat.mul_add,Nat.sub_add_cancel hk]
  have hexp : (k*(2*A-1))*(k*(2*A-1))+4*k = (4*k)*(n*n)+k*k := calc
    _ = (k*k)*((2*A-1)*(2*A-1))+4*k := by ac_rfl
    _ = (k*k)*(4*A*(A-1)+1)+4*k := by rw [doubled_count_square ha]
    _ = (4*k)*(k*A*(A-1)+1)+k*k := by
      simp only [Nat.mul_add,Nat.mul_one]
      ac_rfl
    _ = _ := by rw [h]
  have hid : (k*(2*A-1))*(k*(2*A-1)) = (4*k)*(n*n)+k*(k-4) := by
    have hsum : (k*(2*A-1))*(k*(2*A-1))+4*k = ((4*k)*(n*n)+k*(k-4))+4*k := by
      rw [hexp,Nat.add_assoc,hconst]
    exact Nat.add_right_cancel hsum
  have hd : p ∣ (4*k)*(n*n) := by
    obtain ⟨v,hv⟩ := nh
    refine ⟨4*k*v, ?_⟩
    rw [hv]
    ac_rfl
  exact ⟨hnot, by rw [hid,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.zero_add,Nat.mod_mod]⟩

theorem quotient_residue {n A k p : Nat} (hp : 1 < p) (hpn : p ∣ n)
    (ha : 1 ≤ A) (hk : 4 ≤ k) (h : n*n = k*A*(A-1)+1) :
    ¬p ∣ k ∧ ((k*(2*A-1))*(k*(2*A-1))) % p = (k*(k-4)) % p := by
  apply quotient_residue_of_dvd_square hp ?_ ha hk h
  obtain ⟨v,hv⟩ := hpn
  exact ⟨v*n, by rw [hv]; ac_rfl⟩

private def binaryModPowFuel (a p : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | f+1, e =>
    if e = 0 then 1 % p
    else
      let v := binaryModPowFuel a p f (e/2)
      let w := (v*v) % p
      if e%2 = 0 then w else (w*a) % p

/-- Reduce after each multiplication and allow one recursive call per bit of the exponent. -/
def binaryModPow (a e p : Nat) : Nat := binaryModPowFuel a p (e.log2+1) e

private theorem binaryModPowFuel_eq (a p f e : Nat) (hf : e < 2^f) :
    binaryModPowFuel a p f e = a^e % p := by
  induction f generalizing e with
  | zero =>
    have he : e = 0 := Nat.lt_one_iff.mp hf
    simp [binaryModPowFuel, he]
  | succ f ih =>
    rw [binaryModPowFuel]
    by_cases he : e = 0
    · simp [he]
    have half : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by simpa only [Nat.pow_succ] using hf)
    simp only [if_neg he,ih (e/2) half]
    have hprod : ((a^(e/2)%p)*(a^(e/2)%p))%p = (a^(e/2+e/2))%p :=
      (Nat.mul_mod _ _ _).symm.trans (congrArg (fun x => x%p) (Nat.pow_add a (e/2) (e/2)).symm)
    have hexp : (e/2+e/2)+(e%2) = e := calc
      _ = e%2+2*(e/2) := by
        change _ = e%2+(1+1)*(e/2)
        rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      _ = _ := Nat.mod_add_div e 2
    by_cases hpar : e%2 = 0
    · rw [if_pos hpar,hprod]
      rw [hpar,Nat.add_zero] at hexp
      exact congrArg (fun x => a^x%p) hexp
    have hpar' : e%2 = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt e (by decide))) (Nat.pos_of_ne_zero hpar)
    rw [if_neg hpar,hprod]
    calc
      _ = (a^(e/2+e/2)*a)%p := by
        rw [Nat.mul_mod (a^(e/2+e/2)%p) a p,Nat.mod_mod,←Nat.mul_mod]
      _ = a^(e/2+e/2+1)%p := by rw [Nat.pow_succ]
      _ = _ := by rw [hpar'] at hexp; exact congrArg (fun x => a^x%p) hexp

theorem binaryModPow_eq (a e p : Nat) : binaryModPow a e p = a^e % p :=
  binaryModPowFuel_eq a p (e.log2+1) e Nat.lt_log2_self

end A224LastPrimeWindow

namespace A224CofactorCertificate

def leading (m a k : Nat) : Nat := 4*(m*m)-k*(a*a)
def linear (a k : Nat) : Nat := 2*k*a*(a-1)
def constantTerm (a k : Nat) : Nat := k*a*(a-2)+4

def discriminant (m a k : Nat) : Nat :=
  (linear a k)*(linear a k)+4*(leading m a k)*(constantTerm a k)

/-- Clear the last-prime count and isolate the quadratic in its base. -/
theorem cofactor_quadratic {m a r b k : Nat} (ha : 2 ≤ a) (hb : 2*b = r+1)
    (heq : (m*r)*(m*r) = k*(a*b)*(a*b-1)+1) :
    leading m a k*(r*r) = linear a k*r+constantTerm a k := by
  have hlinear : 2*(a-1) = a+(a-2) := calc
    _ = 2*a-2 := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    _ = (a+a)-2 := by
      change (1+1)*a-2 = _
      rw [Nat.add_mul,Nat.one_mul]
    _ = _ := Nat.add_sub_assoc ha a
  have hDouble : 2*(a*b) = a*(r+1) := by rw [← hb]; ac_rfl
  have hDoubleSub : 2*(a*b-1) = a*(r+1)-2 :=
    by rw [Nat.mul_sub_left_distrib,Nat.mul_one,hDouble]
  have hproduct : (a*(r+1))*(a*(r+1)-2) =
      (a*a)*(r*r)+2*a*(a-1)*r+a*(a-2) := calc
    _ = (a*r+a)*(a*r+(a-2)) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_assoc ha]
    _ = (a*a)*(r*r)+(a*r)*(a+(a-2))+a*(a-2) := by
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    _ = _ := by rw [← hlinear]; ac_rfl
  have hsum : (4*(m*m))*(r*r) = (k*(a*a))*(r*r)+(linear a k*r+constantTerm a k) := calc
    _ = 4*((m*r)*(m*r)) := by ac_rfl
    _ = 4*(k*(a*b)*(a*b-1)+1) := by rw [heq]
    _ = k*(2*(a*b))*(2*(a*b-1))+4 := by
      rw [Nat.mul_add,Nat.mul_one]
      change (2*2)*(k*(a*b)*(a*b-1)) +4 = _
      ac_rfl
    _ = k*(a*(r+1))*(a*(r+1)-2)+4 := by rw [hDouble,hDoubleSub]
    _ = _ := by
      rw [Nat.mul_assoc k, hproduct]
      simp only [Nat.mul_add,linear,constantTerm]
      ac_rfl
  unfold leading
  rw [Nat.mul_sub_right_distrib,hsum,Nat.add_comm ((k*(a*a))*(r*r)),Nat.add_sub_cancel]

theorem gap_not_square {d root : Nat} (hlo : root*root < d) (hhi : d < (root+1)*(root+1)) :
    ¬∃ t : Nat, t*t = d := by
  intro hex
  obtain ⟨t, ht⟩ := hex
  by_cases hl : t ≤ root
  · have h := Nat.mul_le_mul hl hl
    rw [ht] at h
    exact Nat.not_lt_of_ge h hlo
  · have hs : root+1 ≤ t := Nat.lt_of_not_ge hl
    have h := Nat.mul_le_mul hs hs
    rw [ht] at h
    exact Nat.not_lt_of_ge h hhi

def count (p e : Nat) : Nat := (p*p^e+A224BoxBounds.correction p e)/(2*(p+1))

theorem count_eq {p e a : Nat} (h : 2*(p+1)*a = p*p^e+A224BoxBounds.correction p e) : count p e = a := by
  unfold count
  rw [← h]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _))

structure Row where
  p : Nat
  q : Nat
  e : Nat
  f : Nat
  k : Nat
  root : Nat

def Row.check (row : Row) : Bool :=
  let m := row.p^row.e*row.q^row.f
  let a := count row.p row.e*count row.q row.f
  let d := discriminant m a row.k
  decide (2 ≤ a ∧ row.root*row.root < d ∧ d < (row.root+1)*(row.root+1))

/-- A checked row excludes all possible last-prime bases for that fixed cofactor. -/
theorem Row.no_solution {row : Row} (checked : row.check = true) {r a b c : Nat}
    (ha : 2*(row.p+1)*a = row.p*row.p^row.e+A224BoxBounds.correction row.p row.e)
    (hb : 2*(row.q+1)*b = row.q*row.q^row.f+A224BoxBounds.correction row.q row.f)
    (hc : 2*c = r+1)
    (heq : (row.p^row.e*row.q^row.f*r)*(row.p^row.e*row.q^row.f*r) =
      row.k*(a*b*c)*(a*b*c-1)+1) : False := by
  unfold Row.check at checked
  simp only [count_eq ha,count_eq hb,decide_eq_true_eq] at checked
  have hquad := cofactor_quadratic checked.1 hc heq
  have hpos : 0 < constantTerm (a*b) row.k :=
    Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_left _ _)
  have hs := A224LastPrimeWindow.square_discriminant hpos hquad
  exact gap_not_square checked.2.1 checked.2.2 hs

end A224CofactorCertificate

namespace A224PrimeGaps

open A224BoxBounds

def NoProperDivisor (n : Nat) : Prop := ∀ d : Nat, 1 < d → d < n → n%d ≠ 0

/-- Each entry certifies that one value in the odd progression is composite. -/
def check (start : Nat) : List Nat → Bool
  | [] => true
  | d :: rest => decide (1 < d ∧ d < start ∧ start%d = 0) && check (start+2) rest

def next (start : Nat) (factors : List Nat) : Nat := start+2*factors.length

theorem next_le {start x : Nat} {factors : List Nat} (validated : check start factors = true)
    (hx : start ≤ x) (hparity : x%2 = start%2) (hprime : NoProperDivisor x) : next start factors ≤ x := by
  induction factors generalizing start with
  | nil => simpa [next] using hx
  | cons d ds ih =>
    simp only [check,Bool.and_eq_true] at validated
    have hdiv := of_decide_eq_true validated.1
    have hne : x ≠ start := by
      intro heq
      subst x
      exact hprime d hdiv.1 hdiv.2.1 hdiv.2.2
    have hstep : start+2 ≤ x := by omega
    have hparity' : x%2 = (start+2)%2 := by omega
    have h := ih validated.2 hstep hparity'
    simpa [next,List.length_cons,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def pin (range : Range) : Range := ⟨range.lower,true⟩

def tail (range : Range) : Range := ⟨range.lower+1,false⟩

theorem pin_or_tail {range : Range} {x : Nat} (hx : range.Contains x) :
    (pin range).Contains x ∨ (tail range).Contains x := by
  by_cases h : x = range.lower
  · exact Or.inl ⟨hx.1,fun _ => h⟩
  · have hlt : range.lower < x := Nat.lt_of_le_of_ne hx.1 (fun eq => h eq.symm)
    exact Or.inr ⟨hlt,fun eq => by contradiction⟩

def primeTail (range : Range) (factors : List Nat) : Range := ⟨next (range.lower+2) factors,false⟩

theorem pin_or_prime_tail {range : Range} {x : Nat} {factors : List Nat}
    (hx : range.Contains x) (hstart : range.lower%2 = 1) (hodd : x%2 = 1)
    (hprime : NoProperDivisor x) (hgap : check (range.lower+2) factors = true) :
    (pin range).Contains x ∨ (primeTail range factors).Contains x := by
  by_cases h : x = range.lower
  · exact Or.inl ⟨hx.1,fun _ => h⟩
  · have hlower := hx.1
    have hstep : range.lower+2 ≤ x := by omega
    have hparity : x%2 = (range.lower+2)%2 := by omega
    exact Or.inr ⟨next_le hgap hstep hparity hprime,fun eq => by contradiction⟩

def oddInterval (lo hi : Nat) : List Nat :=
  (List.range ((hi-lo)/2+1)).map (fun i => lo+2*i)

/-- The explicit list for a narrowed interval covers every point of its parity. -/
theorem mem_oddInterval {lo hi x : Nat} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hparity : x%2 = lo%2) : x ∈ oddInterval lo hi := by
  unfold oddInterval
  apply List.mem_map.mpr
  refine ⟨(x-lo)/2,List.mem_range.mpr (by omega),?_⟩
  omega

end A224PrimeGaps

namespace A224H1Cover

open A224BoxBounds A224CofactorCertificate

inductive Axis where
  | p | q | r | e | f
  deriving DecidableEq

def Axis.isPrime : Axis → Bool
  | .p | .q | .r => true
  | .e | .f => false

structure Point where
  p : Nat
  q : Nat
  r : Nat
  e : Nat
  f : Nat
  k : Nat
  a : Nat
  b : Nat
  c : Nat

def Point.get (x : Point) : Axis → Nat
  | .p => x.p
  | .q => x.q
  | .r => x.r
  | .e => x.e
  | .f => x.f

def residueAllows (p k : Nat) : Bool :=
  let z := k*(k-4)
  let v := A224LastPrimeWindow.binaryModPow z (p/2) p
  ((k%p != 0) && (v == 0 || v == 1)) && (z%p != 0 || z%(p*p) == 0)

/-- These are the necessary conditions supplied by the original H1 equation and primality. -/
structure Point.Valid (x : Point) : Prop where
  pLower : 3 ≤ x.p
  pUpper : x.p < 389
  pq : x.p < x.q
  qr : x.q < x.r
  eLower : 2 ≤ x.e
  fLower : 2 ≤ x.f
  high : 2 < x.e ∨ 2 < x.f
  kLower : 25 < x.k
  kUpper : x.k < 214
  nonsquare : ¬∃ t : Nat, t*t = x.k
  odd : ∀ i, i.isPrime = true → x.get i % 2 = 1
  prime : ∀ i, i.isPrime = true → A224PrimeGaps.NoProperDivisor (x.get i)
  residue : ∀ i, i.isPrime = true → residueAllows (x.get i) x.k = true
  cofactors : 2 ≤ x.a*x.b
  countP : 2*(x.p+1)*x.a = x.p*x.p^x.e+correction x.p x.e
  countQ : 2*(x.q+1)*x.b = x.q*x.q^x.f+correction x.q x.f
  countR : 2*x.c = x.r+1
  equation : (x.p^x.e*x.q^x.f*x.r)*(x.p^x.e*x.q^x.f*x.r) =
    x.k*(x.a*x.b*x.c)*(x.a*x.b*x.c-1)+1

structure Box where
  p : Range
  q : Range
  r : Range
  e : Range
  f : Range

def Box.get (b : Box) : Axis → Range
  | .p => b.p
  | .q => b.q
  | .r => b.r
  | .e => b.e
  | .f => b.f

def Box.set (b : Box) (range : Range) : Axis → Box
  | .p => { b with p := range }
  | .q => { b with q := range }
  | .r => { b with r := range }
  | .e => { b with e := range }
  | .f => { b with f := range }

def Box.Contains (b : Box) (x : Point) : Prop := ∀ i, (b.get i).Contains (x.get i)

private theorem get_set_same (b : Box) (i : Axis) (r : Range) : (b.set r i).get i = r := by
  cases i <;> rfl

private theorem get_set_other (b : Box) {i j : Axis} (r : Range) (hne : j ≠ i) :
    (b.set r i).get j = b.get j := by
  cases i <;> cases j <;> first | rfl | contradiction

theorem Box.Contains.set {b : Box} {x : Point} {i : Axis} {r : Range}
    (h : b.Contains x) (hi : r.Contains (x.get i)) : (b.set r i).Contains x := by
  intro j
  by_cases heq : j = i
  · subst j
    rw [get_set_same]
    exact hi
  · rw [get_set_other _ _ heq]
    exact h j

private def raise (r : Range) (floor : Nat) : Range := ⟨max r.lower floor,r.fixed⟩

private theorem contains_raise {r : Range} {floor x : Nat} (h : r.Contains x) (hf : floor ≤ x) :
    (raise r floor).Contains x := by
  refine ⟨Nat.max_le.mpr ⟨h.1,hf⟩,?_⟩
  intro hfixed
  have he := h.2 hfixed
  exact Nat.le_antisymm (he ▸ Nat.le_max_left _ _) (Nat.max_le.mpr ⟨h.1,hf⟩)

def Box.tighten (b : Box) : Box :=
  let q := raise b.q (b.p.lower+2)
  { b with q := q, r := raise b.r (q.lower+2) }

theorem Box.Contains.tighten {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid) : b.tighten.Contains x := by
  have hpOdd := v.odd .p rfl
  have hqOdd := v.odd .q rfl
  have hrOdd := v.odd .r rfl
  change x.p%2=1 at hpOdd
  change x.q%2=1 at hqOdd
  change x.r%2=1 at hrOdd
  have hp := (h .p).1
  change b.p.lower ≤ x.p at hp
  have hpq := v.pq
  have hqr := v.qr
  have hq : (raise b.q (b.p.lower+2)).Contains x.q := contains_raise (h .q) (by omega)
  have hqFloor := hq.1
  have hr : (raise b.r ((raise b.q (b.p.lower+2)).lower+2)).Contains x.r :=
    contains_raise (h .r) (by omega)
  intro i
  cases i
  · exact h .p
  · exact hq
  · exact hr
  · exact h .e
  · exact h .f

def Box.Ready (b : Box) : Prop :=
  3 ≤ b.p.lower ∧ 3 ≤ b.q.lower ∧ 0 < b.r.lower ∧ 2 ≤ b.e.lower ∧ 2 ≤ b.f.lower

instance (b : Box) : Decidable b.Ready := inferInstanceAs
  (Decidable (3 ≤ b.p.lower ∧ 3 ≤ b.q.lower ∧ 0 < b.r.lower ∧ 2 ≤ b.e.lower ∧ 2 ≤ b.f.lower))

def Box.bounds (b : Box) : CountBounds :=
  (repeatedBounds b.p b.e).combine (repeatedBounds b.q b.f) (firstPowerBounds b.r)

theorem Box.permits_of_valid {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid)
    (hready : b.Ready) : b.bounds.permits x.k = true := by
  have hp := repeatedBounds_covers hready.1 hready.2.2.2.1 (h .p) (h .e) v.countP
  have hq := repeatedBounds_covers hready.2.1 hready.2.2.2.2 (h .q) (h .f) v.countQ
  have hr := firstPowerBounds_covers hready.2.2.1 (h .r) v.countR
  exact (hp.combine hq hr).permits_of_eq v.equation

def Box.residueAt (b : Box) (i : Axis) (k : Nat) : Bool :=
  if (b.get i).fixed && i.isPrime then residueAllows (b.get i).lower k else true

theorem Box.residueAt_of_valid {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid) (i : Axis) :
    b.residueAt i x.k = true := by
  unfold Box.residueAt
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rw [← (h i).2 hc.1]
    exact v.residue i hc.2
  · rfl

structure Cell where
  box : Box
  quotients : List Nat

def Cell.Contains (s : Cell) (x : Point) : Prop := s.box.Contains x ∧ x.k ∈ s.quotients

def Cell.reduce (s : Cell) : Cell :=
  let b := s.box.tighten
  let ks := s.quotients.filter (fun k =>
    (if b.Ready then b.bounds.permits k else true) &&
      b.residueAt .p k && b.residueAt .q k && b.residueAt .r k)
  ⟨b,ks⟩

theorem Cell.Contains.reduce {s : Cell} {x : Point} (hx : s.Contains x) (v : x.Valid) : s.reduce.Contains x := by
  have hb := hx.1.tighten v
  refine ⟨hb,List.mem_filter.mpr ⟨hx.2,?_⟩⟩
  have hP := Box.residueAt_of_valid hb v .p
  have hQ := Box.residueAt_of_valid hb v .q
  have hR := Box.residueAt_of_valid hb v .r
  have hk : (if s.box.tighten.Ready then s.box.tighten.bounds.permits x.k else true) = true := by
    by_cases hReady : s.box.tighten.Ready
    · rw [if_pos hReady]
      exact Box.permits_of_valid hb v hReady
    · rw [if_neg hReady]
  simp only [hk,hP,hQ,hR,Bool.true_and]

def Cell.split (s : Cell) (i : Axis) (first rest : Range) : List Cell :=
  [⟨s.box.set first i,s.quotients⟩,⟨s.box.set rest i,s.quotients⟩]

theorem Cell.Contains.split {s : Cell} {x : Point} {i : Axis} {first rest : Range}
    (hx : s.Contains x) (h : first.Contains (x.get i) ∨ rest.Contains (x.get i)) :
    ∃ c ∈ s.split i first rest, c.Contains x := by
  rcases h with h | h
  · exact ⟨_,List.mem_cons_self, hx.1.set h,hx.2⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,hx.1.set h,hx.2⟩

private def unitBounds : CountBounds := ⟨1,1,1,1,1⟩

def Box.cofactor (b : Box) : CountBounds :=
  (repeatedBounds b.p b.e).combine (repeatedBounds b.q b.f) unitBounds

theorem Box.cofactor_covers {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid) (hReady : b.Ready) :
    b.cofactor.Covers (x.p^x.e*x.q^x.f) (x.a*x.b) := by
  have hp := repeatedBounds_covers hReady.1 hReady.2.2.2.1 (h .p) (h .e) v.countP
  have hq := repeatedBounds_covers hReady.2.1 hReady.2.2.2.2 (h .q) (h .f) v.countQ
  have hunit : unitBounds.Covers 1 1 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  simpa only [Box.cofactor,Nat.mul_one,Point.get] using hp.combine hq hunit

private def minCofactorCount (b : CountBounds) : Nat := max 2 (b.loNum*b.minModulus/b.loDen)

private theorem minCofactorCount_le {b : CountBounds} {m a : Nat}
    (h : b.Covers m a) (ha : 2 ≤ a) : minCofactorCount b ≤ a := by
  have hmul : b.loNum*b.minModulus ≤ b.loDen*a :=
    Nat.le_trans (Nat.mul_le_mul_left _ h.modulusAtLeast) h.lowerFraction
  have hdiv := Nat.div_le_div_right (c := b.loDen) hmul
  rw [Nat.mul_div_cancel_left _ h.loDenPos] at hdiv
  exact Nat.max_le.mpr ⟨ha,hdiv⟩

private theorem Point.Valid.firstWindow {x : Point} (v : x.Valid) :
    4*((x.p^x.e*x.q^x.f*x.r)*(x.p^x.e*x.q^x.f*x.r)) <
      x.k*((x.a*x.b*(x.r+1))*(x.a*x.b*(x.r+1))) ∧
    x.k*(x.a*x.b*(x.r+1))*(x.a*x.b*(x.r+1)-2) <
      4*((x.p^x.e*x.q^x.f*x.r)*(x.p^x.e*x.q^x.f*x.r)) := by
  have hc : 0 < x.c := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have h := v.countR
    rw [hzero,Nat.mul_zero] at h
    exact Nat.noConfusion h
  exact A224LastPrimeWindow.first_power_window
    (Nat.lt_of_lt_of_le (by decide : 0 < 25) (Nat.le_of_lt v.kLower))
    (Nat.mul_le_mul v.cofactors hc) v.countR v.equation

def Box.WindowCheck (b : Box) (k lo hi : Nat) : Prop :=
  let c := b.cofactor
  let amin := minCofactorCount c
  let lt := lo-1
  let ht := hi+1
  (lo ≤ b.r.lower ∨ (0 < lt ∧
    4*(c.loDen*c.loDen)*amin*(lt*lt) ≤ k*(c.loNum*c.loNum)*lastDenominator amin lt)) ∧
  k*((c.hiNum*(ht+1))*(c.hiNum*(ht+1))) ≤ 4*((c.hiDen*ht)*(c.hiDen*ht))

instance (b : Box) (k lo hi : Nat) : Decidable (b.WindowCheck k lo hi) := by
  unfold Box.WindowCheck
  infer_instance

theorem Box.last_in_window {b : Box} {x : Point} {lo hi : Nat} (h : b.Contains x) (v : x.Valid)
    (hReady : b.Ready) (hcheck : b.WindowCheck x.k lo hi) : lo ≤ x.r ∧ x.r ≤ hi := by
  have hc := b.cofactor_covers h v hReady
  have hCountMin := minCofactorCount_le hc v.cofactors
  have hwin := v.firstWindow
  have hden : 0 < b.cofactor.hiDen := by
    have hPositive (p e : Range) (hp : 3 ≤ p.lower) : 0 < (repeatedBounds p e).hiDen := by
      unfold repeatedBounds
      split
      · split <;> exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
          (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp))
      · exact (by decide : 0 < 2)
    exact Nat.mul_pos (Nat.mul_pos (hPositive _ _ hReady.1) (hPositive _ _ hReady.2.1))
      (by decide : 0 < 1)
  constructor
  · rcases hcheck.1 with hlo | hlo
    · exact Nat.le_trans hlo (h .r).1
    · have hs : lo-1 < x.r := lastPrime_gt_cut hc.loDenPos hlo.1 (Nat.le_max_left _ _) hCountMin
        hc.lowerFraction hwin.2 hlo.2
      omega
  · exact Nat.le_of_lt_succ (lastPrime_lt_cut hden hc.upperFraction hwin.1 hcheck.2)

def Box.ExcludesCofactor (b : Box) (k : Nat) : Prop :=
  4*(b.cofactor.loDen*b.cofactor.loDen) ≤ k*(b.cofactor.loNum*b.cofactor.loNum)

instance (b : Box) (k : Nat) : Decidable (b.ExcludesCofactor k) := by
  unfold Box.ExcludesCofactor
  infer_instance

theorem Box.no_solution_of_cofactor_exclusion {b : Box} {x : Point} (h : b.Contains x)
    (v : x.Valid) (hReady : b.Ready) (hx : b.ExcludesCofactor x.k) : False := by
  have hquad := cofactor_quadratic v.cofactors v.countR v.equation
  let m := x.p^x.e*x.q^x.f
  let a := x.a*x.b
  let k := x.k
  have hlead : k*(a*a) < 4*(m*m) := by
    apply Nat.lt_of_not_ge
    intro hn
    change leading m a k*(x.r*x.r) = linear a k*x.r+constantTerm a k at hquad
    have hz : leading m a k = 0 := Nat.sub_eq_zero_of_le hn
    have hfour : 4 ≤ linear a k*x.r+constantTerm a k :=
      Nat.le_trans (show 4 ≤ constantTerm a k from Nat.le_add_left _ _) (Nat.le_add_left _ _)
    rw [← hquad,hz,Nat.zero_mul] at hfour
    exact (by decide : ¬4 ≤ 0) hfour
  let bc := b.cofactor
  have hc := b.cofactor_covers h v hReady
  have hs : (k*(bc.loNum*bc.loNum))*(m*m) < (4*(bc.loDen*bc.loDen))*(m*m) := calc
    _ = k*((bc.loNum*m)*(bc.loNum*m)) := by ac_rfl
    _ ≤ k*((bc.loDen*a)*(bc.loDen*a)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul hc.lowerFraction hc.lowerFraction)
    _ = (bc.loDen*bc.loDen)*(k*(a*a)) := by ac_rfl
    _ < (bc.loDen*bc.loDen)*(4*(m*m)) :=
      Nat.mul_lt_mul_of_pos_left hlead (Nat.mul_pos hc.loDenPos hc.loDenPos)
    _ = _ := by ac_rfl
  exact Nat.not_lt_of_ge hx (Nat.lt_of_mul_lt_mul_right hs)

private def coveredCases {α : Type} (check : Nat → α → Bool) (ks : List Nat)
    (rows : List (Nat × α)) : Bool :=
  ks.all (fun k => rows.any (fun row => (row.1 == k) && check k row.2))

private theorem checkedCase {α : Type} {check : Nat → α → Bool} {ks : List Nat}
    {rows : List (Nat × α)} {k : Nat} (h : coveredCases check ks rows = true) (hk : k ∈ ks) :
    ∃ a, (k,a) ∈ rows ∧ check k a = true := by
  have hn := List.all_eq_true.mp h k hk
  obtain ⟨⟨i,a⟩, hi, ha⟩ := List.any_eq_true.mp hn
  simp only [Bool.and_eq_true,beq_iff_eq] at ha
  exact ⟨a,ha.1 ▸ hi,ha.2⟩

def Box.FixedCofactors (b : Box) : Prop :=
  b.p.fixed = true ∧ b.q.fixed = true ∧ b.e.fixed = true ∧ b.f.fixed = true

instance (b : Box) : Decidable b.FixedCofactors := by unfold Box.FixedCofactors; infer_instance

def Box.checkCofactor (b : Box) (k root : Nat) : Bool :=
  (Row.mk b.p.lower b.q.lower b.e.lower b.f.lower k root).check

theorem Box.no_solution_of_row {b : Box} {x : Point} {root : Nat} (h : b.Contains x) (v : x.Valid)
    (hFixed : b.FixedCofactors) (hRow : b.checkCofactor x.k root = true) : False := by
  have hp := (h .p).2 hFixed.1
  have hq := (h .q).2 hFixed.2.1
  have he := (h .e).2 hFixed.2.2.1
  have hf := (h .f).2 hFixed.2.2.2
  change x.p = b.p.lower at hp
  change x.q = b.q.lower at hq
  change x.e = b.e.lower at he
  change x.f = b.f.lower at hf
  have hChecked : (Row.mk x.p x.q x.e x.f x.k root).check = true := by
    simpa only [hp,hq,he,hf,Box.checkCofactor] using hRow
  exact Row.no_solution hChecked v.countP v.countQ v.countR v.equation

inductive LastSpec where
  | excluded
  | interval (lo hi : Nat)

def LastSpec.check (b : Box) (k : Nat) : LastSpec → Bool
  | .excluded => decide (b.ExcludesCofactor k)
  | .interval lo hi => decide (b.WindowCheck k lo hi)

private def firstOdd (n : Nat) : Nat := if n%2 = 1 then n else n+1

def LastSpec.cells (b : Box) (k : Nat) : LastSpec → List Cell
  | .excluded => []
  | .interval lo hi =>
    let first := firstOdd lo
    if hi < first then []
    else (A224PrimeGaps.oddInterval first hi).map (fun r => ⟨b.set ⟨r,true⟩ .r,[k]⟩)

theorem LastSpec.covers {b : Box} {x : Point} {s : LastSpec} (h : b.Contains x) (v : x.Valid)
    (hReady : b.Ready) (hSpec : s.check b x.k = true) : ∃ c ∈ s.cells b x.k, c.Contains x := by
  cases s with
  | excluded => exact False.elim (b.no_solution_of_cofactor_exclusion h v hReady (of_decide_eq_true hSpec))
  | interval lo hi =>
    have ⟨hl,hh⟩ := b.last_in_window h v hReady (of_decide_eq_true hSpec)
    have ho := v.odd .r rfl
    change x.r%2 = 1 at ho
    have hfirst : firstOdd lo ≤ x.r ∧ (firstOdd lo)%2 = 1 := by
      unfold firstOdd
      split <;> omega
    have hm := A224PrimeGaps.mem_oddInterval hfirst.1 hh (ho.trans hfirst.2.symm)
    have hnonempty : ¬ hi < firstOdd lo := Nat.not_lt_of_ge (Nat.le_trans hfirst.1 hh)
    simp only [LastSpec.cells,if_neg hnonempty]
    let cell : Cell := ⟨b.set ⟨x.r,true⟩ .r,[x.k]⟩
    exact ⟨cell,List.mem_map.mpr ⟨x.r,hm,rfl⟩,
      h.set (show (Range.mk x.r true).Contains (x.get .r) from ⟨Nat.le_refl _,fun _ => rfl⟩),List.mem_cons_self⟩

def LastSpec.prunedCells (b : Box) (k : Nat) (s : LastSpec) : List Cell :=
  (s.cells b k).filter (fun c => c.box.residueAt .r k)

theorem LastSpec.covers_pruned {b : Box} {x : Point} {s : LastSpec} (h : b.Contains x)
    (v : x.Valid) (hReady : b.Ready) (hSpec : s.check b x.k = true) :
    ∃ c ∈ s.prunedCells b x.k, c.Contains x := by
  obtain ⟨c, hc, hx⟩ := s.covers h v hReady hSpec
  exact ⟨c, List.mem_filter.mpr ⟨hc, c.box.residueAt_of_valid hx.1 v .r⟩, hx⟩

def Cell.Closed (s : Cell) : Prop :=
  s.quotients = [] ∨ 389 ≤ s.box.p.lower ∨
    (s.box.e.fixed = true ∧ s.box.f.fixed = true ∧ s.box.e.lower = 2 ∧ s.box.f.lower = 2)

instance (s : Cell) : Decidable s.Closed := by unfold Cell.Closed; infer_instance

theorem Cell.no_solution_of_closed {s : Cell} {x : Point} (h : s.Contains x) (v : x.Valid)
    (hClosed : s.Closed) : False := by
  rcases hClosed with hnil | hp | he
  · have hk := h.2
    rw [hnil] at hk
    exact List.not_mem_nil hk
  · exact Nat.not_lt_of_ge (Nat.le_trans hp (h.1 .p).1) v.pUpper
  · have heq := (h.1 .e).2 he.1
    have hfq := (h.1 .f).2 he.2.1
    change x.e = s.box.e.lower at heq
    change x.f = s.box.f.lower at hfq
    have hh := v.high
    rw [heq,hfq,he.2.2.1,he.2.2.2] at hh
    exact hh.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _)

def Cell.filterCofactor (s : Cell) : Cell :=
  if s.box.Ready then { s with quotients := s.quotients.filter (fun k => decide (¬s.box.ExcludesCofactor k)) }
  else s

theorem Cell.Contains.filterCofactor {s : Cell} {x : Point} (h : s.Contains x) (v : x.Valid) :
    s.filterCofactor.Contains x := by
  unfold Cell.filterCofactor
  by_cases hReady : s.box.Ready
  · rw [if_pos hReady]
    refine ⟨h.1,List.mem_filter.mpr ⟨h.2,?_⟩⟩
    rw [decide_eq_true_eq]
    intro hx
    exact s.box.no_solution_of_cofactor_exclusion h.1 v hReady hx
  · rwa [if_neg hReady]

def Cell.prepare (s : Cell) : Cell := s.reduce.filterCofactor

theorem Cell.Contains.prepare {s : Cell} {x : Point} (h : s.Contains x) (v : x.Valid) :
    s.prepare.Contains x := (h.reduce v).filterCofactor v

inductive Step where
  | reject
  | split (axis : Axis)
  | splitPrime (axis : Axis) (gap : List Nat)
  | skip (axis : Axis) (gap : List Nat)
  | cofactors (roots : List (Nat × Nat))
  | restrictLast (ranges : List (Nat × LastSpec))
  | restrictLastPruned (ranges : List (Nat × LastSpec))

def Step.successors (op : Step) (s : Cell) : Option (List Cell) :=
  let t := s.prepare
  match op with
  | .reject => if t.Closed then some [] else none
  | .split i => some (t.split i (A224PrimeGaps.pin (t.box.get i)) (A224PrimeGaps.tail (t.box.get i)))
  | .splitPrime i gap =>
    let r := t.box.get i
    if i.isPrime = true ∧ r.lower%2 = 1 ∧ A224PrimeGaps.check (r.lower+2) gap = true then
      some (t.split i (A224PrimeGaps.pin r) (A224PrimeGaps.primeTail r gap))
    else none
  | .skip i gap =>
    let r := t.box.get i
    if i.isPrime = true ∧ r.lower%2 = 1 ∧ A224PrimeGaps.check r.lower gap = true then
      some [⟨t.box.set (raise r (A224PrimeGaps.next r.lower gap)) i,t.quotients⟩]
    else none
  | .cofactors roots =>
    if t.box.FixedCofactors ∧ coveredCases t.box.checkCofactor t.quotients roots = true then
      some []
    else none
  | .restrictLast ranges =>
    if t.box.Ready ∧ coveredCases (LastSpec.check t.box) t.quotients ranges = true then
      some (ranges.flatMap (fun row => row.2.cells t.box row.1))
    else none
  | .restrictLastPruned ranges =>
    if t.box.Ready ∧ coveredCases (LastSpec.check t.box) t.quotients ranges = true then
      some (ranges.flatMap (fun row => row.2.prunedCells t.box row.1))
    else none

theorem Step.preserves {op : Step} {s : Cell} {children : List Cell} {x : Point}
    (h : s.Contains x) (v : x.Valid) (hs : op.successors s = some children) :
    ∃ c ∈ children, c.Contains x := by
  have ht := h.prepare v
  cases op with
  | reject =>
    simp only [Step.successors] at hs
    split at hs
    · exact False.elim (Cell.no_solution_of_closed ht v ‹_›)
    · contradiction
  | split i =>
    have hm := A224PrimeGaps.pin_or_tail (ht.1 i)
    simp only [Step.successors,Option.some.injEq] at hs
    rw [← hs]
    exact ht.split hm
  | splitPrime i gap =>
    simp only [Step.successors] at hs
    split at hs
    · rename_i hCheck
      cases hs
      exact ht.split (A224PrimeGaps.pin_or_prime_tail (ht.1 i) hCheck.2.1
        (v.odd i hCheck.1) (v.prime i hCheck.1) hCheck.2.2)
    · contradiction
  | skip i gap =>
    simp only [Step.successors] at hs
    split at hs
    · rename_i hCheck
      cases hs
      have hpar := (v.odd i hCheck.1).trans hCheck.2.1.symm
      have hNext := A224PrimeGaps.next_le hCheck.2.2 (ht.1 i).1 hpar (v.prime i hCheck.1)
      exact ⟨_,List.mem_cons_self,ht.1.set (contains_raise (ht.1 i) hNext),ht.2⟩
    · contradiction
  | cofactors roots =>
    simp only [Step.successors] at hs
    split at hs
    · rename_i hCheck
      obtain ⟨root,_,hRow⟩ := checkedCase hCheck.2 ht.2
      exact False.elim (Box.no_solution_of_row ht.1 v hCheck.1 hRow)
    · contradiction
  | restrictLast ranges =>
    simp only [Step.successors] at hs
    split at hs
    · rename_i hCheck
      cases hs
      obtain ⟨spec,hmem,hSpec⟩ := checkedCase hCheck.2 ht.2
      obtain ⟨c,hc,hx⟩ := LastSpec.covers ht.1 v hCheck.1 hSpec
      exact ⟨c,List.mem_flatMap.mpr ⟨(x.k,spec),hmem,hc⟩,hx⟩
    · contradiction
  | restrictLastPruned ranges =>
    simp only [Step.successors] at hs
    split at hs
    · rename_i hCheck
      cases hs
      obtain ⟨spec,hmem,hSpec⟩ := checkedCase hCheck.2 ht.2
      obtain ⟨c,hc,hx⟩ := LastSpec.covers_pruned ht.1 v hCheck.1 hSpec
      exact ⟨c,List.mem_flatMap.mpr ⟨(x.k,spec),hmem,hc⟩,hx⟩
    · contradiction

def replay : List Step → List Cell → Option (List Cell)
  | [], cells => some cells
  | _ :: _, [] => none
  | step :: rest, s :: cells => (step.successors s).bind (fun next => replay rest (next ++ cells))

/-- Each accepted replay carries every witness into one of its remaining cells. -/
theorem replay_preserves {code : List Step} {before after : List Cell} {x : Point}
    (h : replay code before = some after) (v : x.Valid)
    (hw : ∃ s ∈ before, s.Contains x) : ∃ s ∈ after, s.Contains x := by
  induction code generalizing before with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    rw [← h]
    exact hw
  | cons op rest ih =>
    cases before with
    | nil => contradiction
    | cons s cells =>
      cases hs : op.successors s with
      | none => simp [replay,hs] at h
      | some children =>
        have hrest : replay rest (children ++ cells) = some after := by simpa [replay,hs] using h
        apply ih hrest
        obtain ⟨c,hc,hx⟩ := hw
        rcases List.mem_cons.mp hc with heq | htail
        · subst c
          obtain ⟨d,hd,hy⟩ := op.preserves hx v hs
          exact ⟨d,List.mem_append.mpr (Or.inl hd),hy⟩
        · exact ⟨c,List.mem_append.mpr (Or.inr htail),hx⟩

theorem replay_excludes {code : List Step} {before : List Cell} {x : Point}
    (h : replay code before = some []) (v : x.Valid) (hw : ∃ s ∈ before, s.Contains x) : False := by
  obtain ⟨s,hs,_⟩ := replay_preserves h v hw
  exact List.not_mem_nil hs

def eligibleQuotients : List Nat :=
  (List.range 214).filter fun k => decide (25 < k) &&
    (List.range 15).all (fun t => decide (t*t ≠ k))

def root : Cell := ⟨⟨⟨3,false⟩,⟨5,false⟩,⟨7,false⟩,⟨2,false⟩,⟨2,false⟩⟩,eligibleQuotients⟩

theorem root_contains {x : Point} (v : x.Valid) : root.Contains x := by
  have hpOdd := v.odd .p rfl
  have hqOdd := v.odd .q rfl
  have hrOdd := v.odd .r rfl
  change x.p%2=1 at hpOdd
  change x.q%2=1 at hqOdd
  change x.r%2=1 at hrOdd
  have hp := v.pLower
  have hpq := v.pq
  have hqr := v.qr
  have hq : 5 ≤ x.q := by omega
  have hr : 7 ≤ x.r := by omega
  constructor
  · intro i
    cases i
    · exact ⟨hp,fun hf => by contradiction⟩
    · exact ⟨hq,fun hf => by contradiction⟩
    · exact ⟨hr,fun hf => by contradiction⟩
    · exact ⟨v.eLower,fun hf => by contradiction⟩
    · exact ⟨v.fLower,fun hf => by contradiction⟩
  · change x.k ∈ eligibleQuotients
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr v.kUpper,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨v.kLower,List.all_eq_true.mpr ?_⟩
    intro t _
    rw [decide_eq_true_eq]
    exact fun ht => v.nonsquare ⟨t,ht⟩

theorem replay_root_excludes {code : List Step} {x : Point}
    (h : replay code [root] = some []) (v : x.Valid) : False :=
  replay_excludes h v ⟨root,List.mem_cons_self,root_contains v⟩

end A224H1Cover

namespace A224RepeatedWindows

open A224BoxBounds

def secondNumerator (r : Nat) : Nat := r*r-(r-2)

def powerBounds (base exponent : Range) : CountBounds :=
  if exponent.lower = 1 ∧ exponent.fixed = true then firstPowerBounds base
  else repeatedBounds base exponent

theorem powerBounds_covers {base exponent : Range} {p e a : Nat}
    (hp : 3 ≤ base.lower) (shape : 2 ≤ exponent.lower ∨ (exponent.lower = 1 ∧ exponent.fixed = true))
    (pIn : base.Contains p) (eIn : exponent.Contains e)
    (hCount : 2*(p+1)*a = p*p^e+correction p e) : (powerBounds base exponent).Covers (p^e) a := by
  by_cases first : exponent.lower = 1 ∧ exponent.fixed = true
  · have he : e = 1 := (eIn.2 first.2).trans first.1
    subst e
    have hEq : (p+1)*(2*a) = (p+1)*(p+1) := calc
      _ = 2*(p+1)*a := by ac_rfl
      _ = p*p+2*p+1 := by simpa only [Nat.pow_one, show correction p 1 = 2*p+1 by rfl, Nat.add_assoc] using hCount
      _ = _ := by
        change p*p+(1+1)*p+1 = _
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
        ac_rfl
    simp only [powerBounds,if_pos first,Nat.pow_one]
    exact firstPowerBounds_covers (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) pIn
      (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) hEq)
  · rw [powerBounds,if_neg first]
    exact repeatedBounds_covers hp (shape.resolve_right first) pIn eIn hCount

theorem twice_second_count {r b : Nat} (hr : 2 ≤ r)
    (hCount : 2*(r+1)*b = r*(r*r)+(r+2)) : 2*b = secondNumerator r := by
  have hGap : (r+1)*(r-2)+(r+2) = r*r := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hsub : 2+t-2 = t := by omega
    rw [hsub]
    simp only [Nat.mul_add,Nat.add_mul]
    omega
  have hNum : (r+1)*secondNumerator r = r*(r*r)+(r+2) := by
    unfold secondNumerator
    rw [Nat.mul_sub_left_distrib,Nat.add_mul,Nat.one_mul]
    omega
  apply Nat.eq_of_mul_eq_mul_left (n := r+1) (Nat.succ_pos r)
  rw [hNum, ← hCount]
  ac_rfl

theorem scaled_window {r b m a k : Nat} {bounds : CountBounds} (hr : 2 ≤ r)
    (cover : bounds.Covers m a) (upperDenPos : 0 < bounds.hiDen)
    (hCount : 2*(r+1)*b = r*(r*r)+(r+2))
    (hLower : (m*m)*((r*r)*(r*r)) < k*((a*b)*(a*b)))
    (hUpper : k*((a*r)*(a*r)) < (2*(r+1))*(2*(r+1))*(m*m)) :
    4*((bounds.hiDen*(r*r))*(bounds.hiDen*(r*r))) <
      k*((bounds.hiNum*secondNumerator r)*(bounds.hiNum*secondNumerator r)) ∧
    k*((bounds.loNum*r)*(bounds.loNum*r)) <
      4*((bounds.loDen*(r+1))*(bounds.loDen*(r+1))) := by
  have hNum := twice_second_count hr hCount
  constructor
  · have hFactor : 0 < 4*(bounds.hiDen*bounds.hiDen) :=
      Nat.mul_pos (by decide) (Nat.mul_pos upperDenPos upperDenPos)
    apply Nat.lt_of_mul_lt_mul_right (a := m*m)
    calc
      _ = (4*(bounds.hiDen*bounds.hiDen))*((m*m)*((r*r)*(r*r))) := by ac_rfl
      _ < (4*(bounds.hiDen*bounds.hiDen))*(k*((a*b)*(a*b))) := Nat.mul_lt_mul_of_pos_left hLower hFactor
      _ = k*((bounds.hiDen*a)*(bounds.hiDen*a))*((2*b)*(2*b)) := by
        change ((2*2)*(bounds.hiDen*bounds.hiDen))*(k*((a*b)*(a*b))) = _
        ac_rfl
      _ ≤ k*((bounds.hiNum*m)*(bounds.hiNum*m))*((2*b)*(2*b)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul cover.upperFraction cover.upperFraction))
      _ = _ := by rw [hNum]; ac_rfl
  · have hFactor : 0 < bounds.loDen*bounds.loDen := Nat.mul_pos cover.loDenPos cover.loDenPos
    apply Nat.lt_of_mul_lt_mul_right (a := m*m)
    calc
      _ = k*((bounds.loNum*m)*(bounds.loNum*m))*(r*r) := by ac_rfl
      _ ≤ k*((bounds.loDen*a)*(bounds.loDen*a))*(r*r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul cover.lowerFraction cover.lowerFraction))
      _ = (bounds.loDen*bounds.loDen)*(k*((a*r)*(a*r))) := by ac_rfl
      _ < (bounds.loDen*bounds.loDen)*((2*(r+1))*(2*(r+1))*(m*m)) :=
        Nat.mul_lt_mul_of_pos_left hUpper hFactor
      _ = _ := by
        change _ = (2*2)*((bounds.loDen*(r+1))*(bounds.loDen*(r+1)))*(m*m)
        ac_rfl

/-- The repeated-prime upper density at exponent two increases with the odd base. -/
theorem second_density_monotone {x y : Nat} (hx : 4 ≤ x) (hxy : x ≤ y) :
    secondNumerator x*(y*y) ≤ secondNumerator y*(x*x) := by
  have hTail : (y-2)*(x*x) ≤ (x-2)*(y*y) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hxy
    have ht : x+t-2 = (x-2)+t := by omega
    have hx' : x ≤ (x-2)+(x-2) := by omega
    calc
      _ = (x-2)*(x*x)+(t*x)*x := by rw [ht,Nat.add_mul]; ac_rfl
      _ ≤ (x-2)*(x*x)+(t*x)*((x-2)+(x-2)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hx') _
      _ = (x-2)*(x*x+(t*x+x*t)) := by simp only [Nat.mul_add]; ac_rfl
      _ ≤ (x-2)*(x*x+(t*x+x*t)+t*t) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = _ := by simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
  unfold secondNumerator
  rw [Nat.mul_sub_right_distrib (x*x) (x-2) (y*y),
    Nat.mul_sub_right_distrib (y*y) (y-2) (x*x),Nat.mul_comm (x*x) (y*y)]
  exact Nat.sub_le_sub_left hTail _

theorem gt_cut {r cut hi den k : Nat} (hr : 4 ≤ r)
    (hWindow : 4*((den*(r*r))*(den*(r*r))) < k*((hi*secondNumerator r)*(hi*secondNumerator r)))
    (hCut : k*((hi*secondNumerator cut)*(hi*secondNumerator cut)) ≤
      4*((den*(cut*cut))*(den*(cut*cut)))) : cut < r := by
  apply Nat.lt_of_not_ge
  intro hrc
  have hCutPos : 0 < cut := Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_trans hr hrc)
  have hSquare : 0 < (cut*cut)*(cut*cut) := Nat.mul_pos (Nat.mul_pos hCutPos hCutPos) (Nat.mul_pos hCutPos hCutPos)
  have hCross := Nat.mul_le_mul_left hi (second_density_monotone hr hrc)
  have hImpossible : 4*((den*(r*r))*(den*(r*r)))*((cut*cut)*(cut*cut)) <
      4*((den*(r*r))*(den*(r*r)))*((cut*cut)*(cut*cut)) := calc
    _ < k*((hi*secondNumerator r)*(hi*secondNumerator r))*((cut*cut)*(cut*cut)) :=
      Nat.mul_lt_mul_of_pos_right hWindow hSquare
    _ = k*((hi*(secondNumerator r*(cut*cut)))*(hi*(secondNumerator r*(cut*cut)))) := by ac_rfl
    _ ≤ k*((hi*(secondNumerator cut*(r*r)))*(hi*(secondNumerator cut*(r*r)))) :=
      Nat.mul_le_mul_left k (Nat.mul_le_mul hCross hCross)
    _ = k*((hi*secondNumerator cut)*(hi*secondNumerator cut))*((r*r)*(r*r)) := by ac_rfl
    _ ≤ 4*((den*(cut*cut))*(den*(cut*cut)))*((r*r)*(r*r)) := Nat.mul_le_mul_right _ hCut
    _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ hImpossible

theorem lt_cut {r cut lo den k : Nat}
    (hWindow : k*((lo*r)*(lo*r)) < 4*((den*(r+1))*(den*(r+1))))
    (hCut : 4*((den*(cut+1))*(den*(cut+1))) ≤ k*((lo*cut)*(lo*cut))) : r < cut := by
  apply Nat.lt_of_not_ge
  intro hcr
  have hCross : cut*(r+1) ≤ r*(cut+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one,Nat.mul_comm cut r]
    exact Nat.add_le_add_left hcr _
  have hScaled := Nat.mul_le_mul_left lo hCross
  have hPos : 0 < (cut+1)*(cut+1) := Nat.mul_pos (Nat.succ_pos cut) (Nat.succ_pos cut)
  have hImpossible : 4*((den*(cut+1))*(den*(cut+1)))*((r+1)*(r+1)) <
      4*((den*(cut+1))*(den*(cut+1)))*((r+1)*(r+1)) := calc
    _ ≤ k*((lo*cut)*(lo*cut))*((r+1)*(r+1)) := Nat.mul_le_mul_right _ hCut
    _ = k*((lo*(cut*(r+1)))*(lo*(cut*(r+1)))) := by ac_rfl
    _ ≤ k*((lo*(r*(cut+1)))*(lo*(r*(cut+1)))) := Nat.mul_le_mul_left k (Nat.mul_le_mul hScaled hScaled)
    _ = k*((lo*r)*(lo*r))*((cut+1)*(cut+1)) := by ac_rfl
    _ < 4*((den*(r+1))*(den*(r+1)))*((cut+1)*(cut+1)) := Nat.mul_lt_mul_of_pos_right hWindow hPos
    _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ hImpossible

end A224RepeatedWindows

namespace A224RepeatedDiscriminant

open A224BoxBounds

structure Quadratic where
  leading : Nat
  linear : Nat
  constant : Nat

def coefficients (d m B C k : Nat) : Quadratic :=
  ⟨(d*m)*(d*m)-k*(B*B), k*B*(C+(C-d)), k*C*(C-d)+d*d⟩

def Quadratic.discriminant (q : Quadratic) : Nat :=
  q.linear*q.linear+4*q.leading*q.constant

/-- An affine count gives a quadratic in the last prime power. -/
theorem affine_quadratic {d m u A B C k : Nat} (hC : d ≤ C)
    (hCount : d*A = B*u+C) (hEq : (m*u)*(m*u) = k*A*(A-1)+1) :
    let q := coefficients d m B C k
    q.leading*(u*u) = q.linear*u+q.constant := by
  have hSub : d*(A-1) = B*u+(C-d) := by
    rw [Nat.mul_sub_left_distrib,hCount,Nat.mul_one,Nat.add_sub_assoc hC]
  have hProduct : (B*u+C)*(B*u+(C-d)) =
      (B*B)*(u*u)+(B*(C+(C-d)))*u+C*(C-d) := by
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl
  have hScaled : ((d*m)*(d*m))*(u*u) = (k*(B*B))*(u*u)+
      (k*B*(C+(C-d))*u+(k*C*(C-d)+d*d)) := calc
    _ = (d*d)*((m*u)*(m*u)) := by ac_rfl
    _ = (d*d)*(k*A*(A-1)+1) := by rw [hEq]
    _ = k*(d*A)*(d*(A-1))+d*d := by
      simp only [Nat.mul_add,Nat.mul_one]
      ac_rfl
    _ = _ := by
      rw [hCount,hSub,Nat.mul_assoc k,hProduct]
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
  dsimp only [coefficients]
  rw [Nat.mul_sub_right_distrib,hScaled,Nat.add_comm ((k*(B*B))*(u*u)),Nat.add_sub_cancel]

theorem power_quadratic {r g m a b k : Nat} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (hb : 2*(r+1)*b = r*r^g+correction r g)
    (hEq : (m*r^g)*(m*r^g) = k*(a*b)*(a*b-1)+1) :
    let q := coefficients (2*(r+1)) m (a*r) (a*correction r g) k
    q.leading*(r^g*r^g) = q.linear*r^g+q.constant := by
  have hc : r+2 ≤ correction r g := by unfold correction; split <;> omega
  have hMargin : 2*(r+1) ≤ a*correction r g := Nat.mul_le_mul ha (Nat.le_trans (by omega) hc)
  have hCount : 2*(r+1)*(a*b) = (a*r)*r^g+a*correction r g := calc
    _ = a*(2*(r+1)*b) := by ac_rfl
    _ = _ := by rw [hb,Nat.mul_add,Nat.mul_assoc]
  exact affine_quadratic hMargin hCount hEq

/-- One discriminant check excludes every exponent with the same count correction. -/
theorem no_power_of_gap {r g m a b k j : Nat} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (hb : 2*(r+1)*b = r*r^g+correction r g)
    (hEq : (m*r^g)*(m*r^g) = k*(a*b)*(a*b-1)+1)
    (hGap : let q := coefficients (2*(r+1)) m (a*r) (a*correction r g) k
            j*j < q.discriminant ∧ q.discriminant < (j+1)*(j+1)) : False := by
  let d := 2*(r+1)
  let q := coefficients d m (a*r) (a*correction r g) k
  have hd : 0 < d := Nat.mul_pos (by decide) (Nat.succ_pos r)
  have hPositive : 0 < q.constant :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hd hd) (Nat.le_add_left _ _)
  have hSquare : ∃ t : Nat, t*t = q.discriminant :=
    A224LastPrimeWindow.square_discriminant hPositive (power_quadratic hr ha hb hEq)
  exact A224CofactorCertificate.gap_not_square hGap.1 hGap.2 hSquare

theorem same_discriminant_of_parity {r g h m a k : Nat} (hp : g%2 = h%2) :
    (coefficients (2*(r+1)) m (a*r) (a*correction r g) k).discriminant =
      (coefficients (2*(r+1)) m (a*r) (a*correction r h) k).discriminant := by
  simp only [correction, hp]

structure Row where
  p : Nat
  q : Nat
  e : Nat
  f : Nat
  r : Nat
  k : Nat
  parity : Nat
  root : Nat

def Row.check (row : Row) : Bool :=
  let m := row.p^row.e*row.q^row.f
  let a := A224CofactorCertificate.count row.p row.e*A224CofactorCertificate.count row.q row.f
  let q := coefficients (2*(row.r+1)) m (a*row.r) (a*correction row.r row.parity) row.k
  decide (1 ≤ row.r ∧ 2 ≤ a ∧ row.root*row.root < q.discriminant ∧
    q.discriminant < (row.root+1)*(row.root+1))

theorem Row.no_solution {row : Row} (checked : row.check = true) {g a b c : Nat}
    (hParity : g%2 = row.parity%2)
    (ha : 2*(row.p+1)*a = row.p*row.p^row.e+correction row.p row.e)
    (hb : 2*(row.q+1)*b = row.q*row.q^row.f+correction row.q row.f)
    (hc : 2*(row.r+1)*c = row.r*row.r^g+correction row.r g)
    (hEq : (row.p^row.e*row.q^row.f*row.r^g)*(row.p^row.e*row.q^row.f*row.r^g) =
      row.k*(a*b*c)*(a*b*c-1)+1) : False := by
  unfold Row.check at checked
  simp only [A224CofactorCertificate.count_eq ha,A224CofactorCertificate.count_eq hb,
    decide_eq_true_eq] at checked
  have hDisc := same_discriminant_of_parity (r := row.r) (m := row.p^row.e*row.q^row.f)
    (a := a*b) (k := row.k) hParity
  exact no_power_of_gap checked.1 checked.2.1 hc hEq (by
    dsimp only
    simpa only [hDisc] using checked.2.2)

end A224RepeatedDiscriminant

namespace A224H2Cover

open A224BoxBounds A224RepeatedWindows

inductive Axis where
  | p | q | r | e | f | g
  deriving DecidableEq

def Axis.isPrime : Axis → Bool
  | .p | .q | .r => true
  | .e | .f | .g => false

structure Point where
  p : Nat
  q : Nat
  r : Nat
  e : Nat
  f : Nat
  g : Nat
  k : Nat
  a : Nat
  b : Nat
  c : Nat
  secondCount : Nat

def Point.get (x : Point) : Axis → Nat
  | .p => x.p
  | .q => x.q
  | .r => x.r
  | .e => x.e
  | .f => x.f
  | .g => x.g

structure Point.Valid (x : Point) : Prop where
  pLower : 3 ≤ x.p
  pUpper : x.p < 389
  pq : x.p < x.q
  qr : x.q < x.r
  ePos : 0 < x.e
  fPos : 0 < x.f
  gLower : 2 ≤ x.g
  notBothOne : ¬(x.e = 1 ∧ x.f = 1)
  high : 2 < x.e ∨ 2 < x.f ∨ 2 < x.g
  kLower : 25 < x.k
  kUpper : x.k < 214
  nonsquare : ¬∃ t : Nat, t*t = x.k
  odd : ∀ i, i.isPrime = true → x.get i % 2 = 1
  prime : ∀ i, i.isPrime = true → A224PrimeGaps.NoProperDivisor (x.get i)
  residue : ∀ i, i.isPrime = true → A224H1Cover.residueAllows (x.get i) x.k = true
  cofactors : 2 ≤ x.a*x.b
  lastCountPos : 1 ≤ x.c
  countP : 2*(x.p+1)*x.a = x.p*x.p^x.e+correction x.p x.e
  countQ : 2*(x.q+1)*x.b = x.q*x.q^x.f+correction x.q x.f
  countR : 2*(x.r+1)*x.c = x.r*x.r^x.g+correction x.r x.g
  countR2 : 2*(x.r+1)*x.secondCount = x.r*(x.r*x.r)+(x.r+2)
  equation : (x.p^x.e*x.q^x.f*x.r^x.g)*(x.p^x.e*x.q^x.f*x.r^x.g) =
    x.k*(x.a*x.b*x.c)*(x.a*x.b*x.c-1)+1

theorem Point.Valid.spaced {x : Point} (v : x.Valid) : x.p+2 ≤ x.q ∧ x.q+2 ≤ x.r := by
  have hp : x.p%2=1 := v.odd .p rfl
  have hq : x.q%2=1 := v.odd .q rfl
  have hr : x.r%2=1 := v.odd .r rfl
  have hpq := v.pq
  have hqr := v.qr
  omega

theorem Point.Valid.rLower {x : Point} (v : x.Valid) : 7 ≤ x.r := by
  have hp := v.pLower
  obtain ⟨hq,hr⟩ := v.spaced
  omega

theorem Point.Valid.repeatedWindow {x : Point} (v : x.Valid) :
    let m := x.p^x.e*x.q^x.f
    let a := x.a*x.b
    (m*m)*((x.r*x.r)*(x.r*x.r)) < x.k*((a*x.secondCount)*(a*x.secondCount)) ∧
    x.k*((a*x.r)*(a*x.r)) < (2*(x.r+1))*(2*(x.r+1))*(m*m) := by
  have hr : 1 ≤ x.r := Nat.le_trans (by decide) v.rLower
  have hk : 0 < x.k := Nat.lt_trans (by decide) v.kLower
  have hCount := Nat.mul_le_mul v.cofactors v.lastCountPos
  rw [Nat.mul_one] at hCount
  have hScale := scaled_correction (p := x.r) (e := 2) hr v.gLower
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
    show correction x.r 2 = x.r+2 by rfl] at hScale
  rw [Nat.mul_comm (x.r^x.g) (x.r+2)] at hScale
  have hMargin : 2*(x.r+1) < (x.a*x.b)*correction x.r x.g :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide))
      (Nat.mul_le_mul v.cofactors (correction_limits hr).1)
  exact A224LastPrimeWindow.repeated_window hr hk hCount v.countR v.countR2 hScale hMargin v.equation

structure Box where
  p : Range
  q : Range
  r : Range
  e : Range
  f : Range
  g : Range

def Box.get (b : Box) : Axis → Range
  | .p => b.p
  | .q => b.q
  | .r => b.r
  | .e => b.e
  | .f => b.f
  | .g => b.g

def Box.set (b : Box) (range : Range) : Axis → Box
  | .p => { b with p := range }
  | .q => { b with q := range }
  | .r => { b with r := range }
  | .e => { b with e := range }
  | .f => { b with f := range }
  | .g => { b with g := range }

def Box.Contains (b : Box) (x : Point) : Prop := ∀ i, (b.get i).Contains (x.get i)

private theorem get_set_same (b : Box) (i : Axis) (r : Range) : (b.set r i).get i = r := by
  cases i <;> rfl

private theorem get_set_other (b : Box) {i j : Axis} (r : Range) (hne : j ≠ i) :
    (b.set r i).get j = b.get j := by
  cases i <;> cases j <;> first | rfl | contradiction

theorem Box.Contains.set {b : Box} {x : Point} {i : Axis} {r : Range}
    (h : b.Contains x) (hi : r.Contains (x.get i)) : (b.set r i).Contains x := by
  intro j
  by_cases heq : j = i
  · subst j
    rw [get_set_same]
    exact hi
  · rw [get_set_other _ _ heq]
    exact h j

def raise (r : Range) (floor : Nat) : Range := ⟨max r.lower floor,r.fixed⟩

theorem contains_raise {r : Range} {floor x : Nat} (h : r.Contains x) (hf : floor ≤ x) :
    (raise r floor).Contains x := by
  refine ⟨Nat.max_le.mpr ⟨h.1,hf⟩,?_⟩
  intro hfixed
  have he := h.2 hfixed
  exact Nat.le_antisymm (he ▸ Nat.le_max_left _ _) (Nat.max_le.mpr ⟨h.1,hf⟩)

def Box.tighten (b : Box) : Box :=
  let q := raise b.q (b.p.lower+2)
  { b with q := q, r := raise b.r (q.lower+2) }

theorem Box.Contains.tighten {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid) : b.tighten.Contains x := by
  obtain ⟨hpq,hqr⟩ := v.spaced
  have hp : b.p.lower ≤ x.p := (h .p).1
  have hq : (raise b.q (b.p.lower+2)).Contains x.q := contains_raise (h .q) (by omega)
  have hqFloor := hq.1
  have hr : (raise b.r ((raise b.q (b.p.lower+2)).lower+2)).Contains x.r :=
    contains_raise (h .r) (by omega)
  intro i
  cases i
  · exact h .p
  · exact hq
  · exact hr
  · exact h .e
  · exact h .f
  · exact h .g

def ExpRange (s : Range) : Prop := 2 ≤ s.lower ∨ (s.lower = 1 ∧ s.fixed = true)

instance (s : Range) : Decidable (ExpRange s) := by unfold ExpRange; infer_instance

def Box.Ready (b : Box) : Prop :=
  3 ≤ b.p.lower ∧ 3 ≤ b.q.lower ∧ 3 ≤ b.r.lower ∧ ExpRange b.e ∧ ExpRange b.f ∧ 2 ≤ b.g.lower

instance (b : Box) : Decidable b.Ready := by unfold Box.Ready; infer_instance

def Box.bounds (b : Box) : CountBounds :=
  (powerBounds b.p b.e).combine (powerBounds b.q b.f) (repeatedBounds b.r b.g)

theorem Box.permits_of_valid {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid)
    (ready : b.Ready) : b.bounds.permits x.k = true := by
  obtain ⟨hp,hq,hr,he,hf,hg⟩ := ready
  have hP := powerBounds_covers hp he (h .p) (h .e) v.countP
  have hQ := powerBounds_covers hq hf (h .q) (h .f) v.countQ
  have hR := repeatedBounds_covers hr hg (h .r) (h .g) v.countR
  exact (hP.combine hQ hR).permits_of_eq v.equation

def Box.residueAt (b : Box) (i : Axis) (k : Nat) : Bool :=
  if (b.get i).fixed && i.isPrime then A224H1Cover.residueAllows (b.get i).lower k else true

theorem Box.residueAt_of_valid {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid) (i : Axis) :
    b.residueAt i x.k = true := by
  unfold Box.residueAt
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rw [← (h i).2 hc.1]
    exact v.residue i hc.2
  · rfl

def Box.residueAfter (b : Box) (parent : Option Box) (i : Axis) (k : Nat) : Bool :=
  match parent with
  | none => b.residueAt i k
  | some old =>
    if (old.get i).fixed && (old.get i).lower == (b.get i).lower then true else b.residueAt i k

theorem Box.residueAfter_of_valid {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid)
    (parent : Option Box) (i : Axis) : b.residueAfter parent i x.k = true := by
  cases parent with
  | none => exact Box.residueAt_of_valid h v i
  | some old =>
    simp only [Box.residueAfter]
    split
    · rfl
    · exact Box.residueAt_of_valid h v i

structure Cell where
  box : Box
  quotients : List Nat

def Cell.Contains (s : Cell) (x : Point) : Prop := s.box.Contains x ∧ x.k ∈ s.quotients

def Cell.reduce (s : Cell) (parent : Option Box) : Cell :=
  let b := s.box.tighten
  let ks := s.quotients.filter (fun k =>
    (if b.Ready then b.bounds.permits k else true) && b.residueAfter parent .p k && b.residueAfter parent .q k && b.residueAfter parent .r k)
  ⟨b,ks⟩

theorem Cell.Contains.reduce {s : Cell} {x : Point} (h : s.Contains x) (v : x.Valid)
    (parent : Option Box) : (s.reduce parent).Contains x := by
  have hb := h.1.tighten v
  refine ⟨hb,List.mem_filter.mpr ⟨h.2,?_⟩⟩
  have hk : (if s.box.tighten.Ready then s.box.tighten.bounds.permits x.k else true) = true := by
    by_cases hReady : s.box.tighten.Ready
    · rw [if_pos hReady]
      exact Box.permits_of_valid hb v hReady
    · rw [if_neg hReady]
  simp only [hk,Box.residueAfter_of_valid hb v parent .p,Box.residueAfter_of_valid hb v parent .q,
    Box.residueAfter_of_valid hb v parent .r,Bool.true_and]

def SmallFixed (r : Range) : Prop := r.fixed = true ∧ r.lower ≤ 2

instance (r : Range) : Decidable (SmallFixed r) := by unfold SmallFixed; infer_instance

def Cell.Closed (s : Cell) : Prop :=
  s.quotients = [] ∨ 389 ≤ s.box.p.lower ∨
    (SmallFixed s.box.e ∧ SmallFixed s.box.f ∧ SmallFixed s.box.g)

instance (s : Cell) : Decidable s.Closed := by unfold Cell.Closed; infer_instance

theorem Cell.no_solution_of_closed {s : Cell} {x : Point} (h : s.Contains x) (v : x.Valid)
    (closed : s.Closed) : False := by
  rcases closed with hnil | hp | ⟨he,hf,hg⟩
  · have hk := h.2
    rw [hnil] at hk
    exact List.not_mem_nil hk
  · exact Nat.not_lt_of_ge (Nat.le_trans hp (h.1 .p).1) v.pUpper
  · have heq : x.e = s.box.e.lower := (h.1 .e).2 he.1
    have hfq : x.f = s.box.f.lower := (h.1 .f).2 hf.1
    have hgq : x.g = s.box.g.lower := (h.1 .g).2 hg.1
    have hE : x.e ≤ 2 := by rw [heq]; exact he.2
    have hF : x.f ≤ 2 := by rw [hfq]; exact hf.2
    have hG : x.g ≤ 2 := by rw [hgq]; exact hg.2
    exact v.high.elim (Nat.not_lt_of_ge hE) (fun hfg => hfg.elim (Nat.not_lt_of_ge hF) (Nat.not_lt_of_ge hG))

def Cell.normalize (s : Cell) (parent : Option Box) : Option Cell :=
  let t := s.reduce parent
  if t.Closed then none else some t

theorem Cell.normalize_preserves {s : Cell} {x : Point} (h : s.Contains x) (v : x.Valid) (parent : Option Box) :
    ∃ t, s.normalize parent = some t ∧ t.Contains x := by
  have ht := h.reduce v parent
  refine ⟨s.reduce parent,?_,ht⟩
  unfold Cell.normalize
  rw [if_neg (Cell.no_solution_of_closed ht v)]

def Witness (cells : List Cell) (x : Point) : Prop := ∃ s ∈ cells, s.Contains x

theorem Witness.normalized {cells : List Cell} {x : Point} (h : Witness cells x) (v : x.Valid)
    (parent : Option Box) : Witness (cells.filterMap fun s => s.normalize parent) x := by
  obtain ⟨s,hs,hw⟩ := h
  obtain ⟨t,ht,hx⟩ := s.normalize_preserves hw v parent
  exact ⟨t,List.mem_filterMap.mpr ⟨s,hs,ht⟩,hx⟩

def Cell.split (s : Cell) (i : Axis) (first rest : Range) : List Cell :=
  [⟨s.box.set first i,s.quotients⟩,⟨s.box.set rest i,s.quotients⟩]

theorem Cell.Contains.split {s : Cell} {x : Point} {i : Axis} {first rest : Range}
    (h : s.Contains x) (split : first.Contains (x.get i) ∨ rest.Contains (x.get i)) :
    Witness (s.split i first rest) x := by
  rcases split with hfirst | hrest
  · exact ⟨_, List.mem_cons_self, h.1.set hfirst, h.2⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.1.set hrest, h.2⟩

end A224H2Cover

namespace A224H2Cover

open A224BoxBounds A224RepeatedWindows

private def unitBounds : CountBounds := ⟨1,1,1,1,1⟩

def Box.cofactor (b : Box) : CountBounds :=
  (powerBounds b.p b.e).combine (powerBounds b.q b.f) unitBounds

theorem Box.cofactor_covers {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid)
    (ready : b.Ready) : b.cofactor.Covers (x.p^x.e*x.q^x.f) (x.a*x.b) := by
  have hP := powerBounds_covers ready.1 ready.2.2.2.1 (h .p) (h .e) v.countP
  have hQ := powerBounds_covers ready.2.1 ready.2.2.2.2.1 (h .q) (h .f) v.countQ
  have unit : unitBounds.Covers 1 1 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  simpa only [Box.cofactor,Nat.mul_one,Point.get] using hP.combine hQ unit

def Box.WindowReady (b : Box) : Prop := b.Ready ∧ 0 < b.cofactor.hiDen

instance (b : Box) : Decidable b.WindowReady := by unfold Box.WindowReady; infer_instance

private def square (n : Nat) : Nat := n*n

private theorem Box.scaled_of_valid {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid)
    (ready : b.WindowReady) :
    let c := b.cofactor
    4*square (c.hiDen*(x.r*x.r)) < x.k*square (c.hiNum*secondNumerator x.r) ∧
    x.k*square (c.loNum*x.r) < 4*square (c.loDen*(x.r+1)) := by
  obtain ⟨hlo,hhi⟩ := v.repeatedWindow
  exact scaled_window (Nat.le_trans (by decide) v.rLower) (b.cofactor_covers h v ready.1)
    ready.2 v.countR2 hlo hhi

def Box.TooLow (b : Box) (k : Nat) : Prop :=
  let c := b.cofactor
  k*square c.hiNum ≤ 4*square c.hiDen

instance (b : Box) (k : Nat) : Decidable (b.TooLow k) := by unfold Box.TooLow; infer_instance

theorem Box.excludes_too_low {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid)
    (ready : b.WindowReady) (low : b.TooLow x.k) : False := by
  let c := b.cofactor
  have hw := (b.scaled_of_valid h v ready).1
  apply Nat.not_lt_of_ge _ hw
  have hnum : c.hiNum*secondNumerator x.r ≤ c.hiNum*(x.r*x.r) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc
    _ ≤ x.k*square (c.hiNum*(x.r*x.r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hnum hnum)
    _ = (x.k*square c.hiNum)*square (x.r*x.r) := by unfold square; ac_rfl
    _ ≤ (4*square c.hiDen)*square (x.r*x.r) := Nat.mul_le_mul_right _ low
    _ = _ := by unfold square; ac_rfl

def Box.WindowCheck (b : Box) (k lo hi : Nat) : Prop :=
  let c := b.cofactor
  (lo ≤ b.r.lower ∨
    k*square (c.hiNum*secondNumerator (lo-1)) ≤ 4*square (c.hiDen*((lo-1)*(lo-1)))) ∧
  4*square (c.loDen*(hi+2)) ≤ k*square (c.loNum*(hi+1))

instance (b : Box) (k lo hi : Nat) : Decidable (b.WindowCheck k lo hi) := by
  unfold Box.WindowCheck
  infer_instance

theorem Box.last_in_window {b : Box} {x : Point} {lo hi : Nat} (h : b.Contains x) (v : x.Valid)
    (ready : b.WindowReady) (check : b.WindowCheck x.k lo hi) : lo ≤ x.r ∧ x.r ≤ hi := by
  obtain ⟨lower,upper⟩ := check
  obtain ⟨hlo,hhi⟩ := b.scaled_of_valid h v ready
  constructor
  · rcases lower with hbase | hcut
    · exact Nat.le_trans hbase (h .r).1
    · have hlt := A224RepeatedWindows.gt_cut (Nat.le_trans (by decide) v.rLower) hlo hcut
      omega
  · have hlt := A224RepeatedWindows.lt_cut hhi upper
    omega

inductive LastSpec where
  | tooLow
  | interval (lo hi : Nat)

def LastSpec.check (b : Box) (k : Nat) : LastSpec → Bool
  | .tooLow => decide (b.TooLow k)
  | .interval lo hi => decide (b.WindowCheck k lo hi)

private def firstOdd (n : Nat) : Nat := if n%2 = 1 then n else n+1

def LastSpec.cells (b : Box) (k : Nat) : LastSpec → List Cell
  | .tooLow => []
  | .interval lo hi =>
    let first := firstOdd lo
    if hi < first then []
    else (A224PrimeGaps.oddInterval first hi).map (fun r => ⟨b.set ⟨r,true⟩ .r,[k]⟩)

theorem LastSpec.covers {b : Box} {x : Point} {s : LastSpec} (h : b.Contains x) (v : x.Valid)
    (ready : b.WindowReady) (checked : s.check b x.k = true) : Witness (s.cells b x.k) x := by
  cases s with
  | tooLow => exact False.elim (b.excludes_too_low h v ready (of_decide_eq_true checked))
  | interval lo hi =>
    obtain ⟨hlo,hhi⟩ := b.last_in_window h v ready (of_decide_eq_true checked)
    have ho : x.r%2 = 1 := v.odd .r rfl
    have hfirst : firstOdd lo ≤ x.r ∧ (firstOdd lo)%2 = 1 := by
      unfold firstOdd
      split <;> omega
    have hm := A224PrimeGaps.mem_oddInterval hfirst.1 hhi (ho.trans hfirst.2.symm)
    have hnonempty := Nat.not_lt_of_ge (Nat.le_trans hfirst.1 hhi)
    simp only [LastSpec.cells,if_neg hnonempty]
    let cell : Cell := ⟨b.set ⟨x.r,true⟩ .r,[x.k]⟩
    exact ⟨cell,List.mem_map.mpr ⟨x.r,hm,rfl⟩,
      h.set (show (Range.mk x.r true).Contains (x.get .r) from ⟨Nat.le_refl _,fun _ => rfl⟩),List.mem_cons_self⟩

def Box.Fixed (b : Box) : Prop :=
  b.p.fixed = true ∧ b.q.fixed = true ∧ b.r.fixed = true ∧ b.e.fixed = true ∧ b.f.fixed = true

instance (b : Box) : Decidable b.Fixed := by unfold Box.Fixed; infer_instance

private theorem Box.fixed_values {b : Box} {x : Point} (h : b.Contains x) (fixed : b.Fixed) :
    x.p = b.p.lower ∧ x.q = b.q.lower ∧ x.r = b.r.lower ∧ x.e = b.e.lower ∧ x.f = b.f.lower := by
  obtain ⟨hp,hq,hr,he,hf⟩ := fixed
  exact ⟨(h .p).2 hp,(h .q).2 hq,(h .r).2 hr,(h .e).2 he,(h .f).2 hf⟩

def Box.TooHigh (b : Box) (k : Nat) : Prop :=
  let m := b.p.lower^b.e.lower*b.q.lower^b.f.lower
  let a := A224CofactorCertificate.count b.p.lower b.e.lower * A224CofactorCertificate.count b.q.lower b.f.lower
  (2*(b.r.lower+1))*(2*(b.r.lower+1))*(m*m) ≤ k*square (a*b.r.lower)

instance (b : Box) (k : Nat) : Decidable (b.TooHigh k) := by unfold Box.TooHigh; infer_instance

theorem Box.excludes_too_high {b : Box} {x : Point} (h : b.Contains x) (v : x.Valid)
    (fixed : b.Fixed) (high : b.TooHigh x.k) : False := by
  obtain ⟨hp,hq,hr,he,hf⟩ := b.fixed_values h fixed
  simp only [Box.TooHigh,← hp,← hq,← hr,← he,← hf,square,
    A224CofactorCertificate.count_eq v.countP,A224CofactorCertificate.count_eq v.countQ] at high
  exact Nat.not_lt_of_ge high v.repeatedWindow.2

def Box.rowCheck (b : Box) (k parity root : Nat) : Bool :=
  (A224RepeatedDiscriminant.Row.mk b.p.lower b.q.lower b.e.lower b.f.lower b.r.lower k parity root).check

theorem Box.excludes_row {b : Box} {x : Point} {parity root : Nat} (h : b.Contains x) (v : x.Valid)
    (fixed : b.Fixed) (hpar : x.g%2 = parity%2) (checked : b.rowCheck x.k parity root = true) : False := by
  obtain ⟨hp,hq,hr,he,hf⟩ := b.fixed_values h fixed
  have hrow : (A224RepeatedDiscriminant.Row.mk x.p x.q x.e x.f x.r x.k parity root).check = true := by
    simpa only [Box.rowCheck,← hp,← hq,← hr,← he,← hf] using checked
  exact A224RepeatedDiscriminant.Row.no_solution hrow hpar v.countP v.countQ v.countR v.equation

inductive RootSpec where
  | tooHigh
  | single (root : Nat)
  | both (evenRoot oddRoot : Nat)

def RootSpec.check (b : Box) (k : Nat) : RootSpec → Bool
  | .tooHigh => decide (b.TooHigh k)
  | .single root => b.g.fixed && b.rowCheck k (b.g.lower%2) root
  | .both evenRoot oddRoot => b.rowCheck k 0 evenRoot && b.rowCheck k 1 oddRoot

theorem RootSpec.excludes {b : Box} {x : Point} {s : RootSpec} (h : b.Contains x) (v : x.Valid)
    (fixed : b.Fixed) (checked : s.check b x.k = true) : False := by
  cases s with
  | tooHigh => exact b.excludes_too_high h v fixed (of_decide_eq_true checked)
  | single root =>
    simp only [RootSpec.check,Bool.and_eq_true] at checked
    obtain ⟨hg,hrow⟩ := checked
    have heq : x.g = b.g.lower := (h .g).2 hg
    exact b.excludes_row h v fixed (by rw [heq,Nat.mod_mod]) hrow
  | both evenRoot oddRoot =>
    simp only [RootSpec.check,Bool.and_eq_true] at checked
    obtain ⟨hEven,hOdd⟩ := checked
    by_cases heq : x.g%2 = 0
    · exact b.excludes_row h v fixed heq hEven
    · have hOne : x.g%2 = 1 := by have := Nat.mod_lt x.g (by decide : 0 < 2); omega
      exact b.excludes_row h v fixed hOne hOdd

end A224H2Cover

namespace A224H2Cover

open A224BoxBounds

private def covered {α : Type} (check : Nat → α → Bool) (ks : List Nat)
    (rows : List (Nat × α)) : Bool :=
  ks.all (fun k => rows.any (fun row => (row.1 == k) && check k row.2))

private theorem covered_case {α : Type} {check : Nat → α → Bool} {ks : List Nat}
    {rows : List (Nat × α)} {k : Nat} (h : covered check ks rows = true) (hk : k ∈ ks) :
    ∃ a, (k,a) ∈ rows ∧ check k a = true := by
  obtain ⟨⟨i,a⟩, hi, ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp h k hk)
  simp only [Bool.and_eq_true,beq_iff_eq] at ha
  exact ⟨a,ha.1 ▸ hi,ha.2⟩

inductive Step where
  | split (axis : Axis)
  | prime (axis : Axis) (gap : List Nat)
  | skip (axis : Axis) (gap : List Nat)
  | composite (axis : Axis) (factor : Nat)
  | last (rows : List LastSpec)
  | quadratic (rows : List RootSpec)

def Step.children (op : Step) (s : Cell) : Option (List Cell) :=
  match op with
  | .split i => some (s.split i (A224PrimeGaps.pin (s.box.get i)) (A224PrimeGaps.tail (s.box.get i)))
  | .prime i gap =>
    let r := s.box.get i
    if i.isPrime = true ∧ r.lower%2 = 1 ∧ A224PrimeGaps.check (r.lower+2) gap = true then
      some (s.split i (A224PrimeGaps.pin r) (A224PrimeGaps.primeTail r gap))
    else none
  | .skip i gap =>
    let r := s.box.get i
    if i.isPrime = true ∧ r.lower%2 = 1 ∧ A224PrimeGaps.check r.lower gap = true then
      some [⟨s.box.set (raise r (A224PrimeGaps.next r.lower gap)) i,s.quotients⟩]
    else none
  | .composite i d =>
    let r := s.box.get i
    if i.isPrime = true ∧ r.fixed = true ∧ 1 < d ∧ d < r.lower ∧ r.lower%d = 0 then some [] else none
  | .last rows =>
    let claims := s.quotients.zip rows
    if s.box.WindowReady ∧ covered (LastSpec.check s.box) s.quotients claims = true then
      some (claims.flatMap (fun row => row.2.cells s.box row.1))
    else none
  | .quadratic rows =>
    if s.box.Fixed ∧ covered (RootSpec.check s.box) s.quotients (s.quotients.zip rows) = true then some [] else none

theorem Step.children_preserve {op : Step} {s : Cell} {children : List Cell} {x : Point}
    (h : s.Contains x) (v : x.Valid) (hs : op.children s = some children) : Witness children x := by
  cases op with
  | split i =>
    simp only [Step.children,Option.some.injEq] at hs
    rw [← hs]
    exact h.split (A224PrimeGaps.pin_or_tail (h.1 i))
  | prime i gap =>
    simp only [Step.children] at hs
    split at hs
    · rename_i hCheck
      cases hs
      exact h.split (A224PrimeGaps.pin_or_prime_tail (h.1 i) hCheck.2.1
        (v.odd i hCheck.1) (v.prime i hCheck.1) hCheck.2.2)
    · contradiction
  | skip i gap =>
    simp only [Step.children] at hs
    split at hs
    · rename_i hCheck
      cases hs
      have hParity := (v.odd i hCheck.1).trans hCheck.2.1.symm
      have hNext := A224PrimeGaps.next_le hCheck.2.2 (h.1 i).1 hParity (v.prime i hCheck.1)
      exact ⟨_,List.mem_cons_self,h.1.set (contains_raise (h.1 i) hNext),h.2⟩
    · contradiction
  | composite i d =>
    simp only [Step.children] at hs
    split at hs
    · rename_i hCheck
      obtain ⟨hi,hfixed,hlo,hup,hd⟩ := hCheck
      have hp := v.prime i hi
      rw [(h.1 i).2 hfixed] at hp
      exact False.elim (hp d hlo hup hd)
    · contradiction
  | last rows =>
    simp only [Step.children] at hs
    split at hs
    · rename_i hCheck
      cases hs
      obtain ⟨spec,hmem,hSpec⟩ := covered_case hCheck.2 h.2
      obtain ⟨c,hc,hx⟩ := LastSpec.covers h.1 v hCheck.1 hSpec
      exact ⟨c,List.mem_flatMap.mpr ⟨(x.k,spec),hmem,hc⟩,hx⟩
    · contradiction
  | quadratic rows =>
    simp only [Step.children] at hs
    split at hs
    · rename_i hCheck
      obtain ⟨spec,_,hSpec⟩ := covered_case hCheck.2 h.2
      exact False.elim (RootSpec.excludes h.1 v hCheck.1 hSpec)
    · contradiction

def Step.successors (op : Step) (s : Cell) : Option (List Cell) :=
  (op.children s).map (List.filterMap fun t => t.normalize (some s.box))

theorem Step.preserves {op : Step} {s : Cell} {children : List Cell} {x : Point}
    (h : s.Contains x) (v : x.Valid) (hs : op.successors s = some children) : Witness children x := by
  cases hc : op.children s with
  | none => simp [Step.successors,hc] at hs
  | some raw =>
    simp only [Step.successors,hc,Option.map_some,Option.some.injEq] at hs
    rw [← hs]
    exact (op.children_preserve h v hc).normalized v (some s.box)

def replay : List Step → List Cell → Option (List Cell)
  | [], cells => some cells
  | _ :: _, [] => none
  | step :: rest, s :: cells => (step.successors s).bind (fun next => replay rest (next ++ cells))

theorem replay_preserves {code : List Step} {before after : List Cell} {x : Point}
    (h : replay code before = some after) (v : x.Valid) (hw : Witness before x) : Witness after x := by
  induction code generalizing before with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    rw [← h]
    exact hw
  | cons op rest ih =>
    cases before with
    | nil => contradiction
    | cons s cells =>
      cases hs : op.successors s with
      | none => simp [replay,hs] at h
      | some children =>
        have hrest : replay rest (children ++ cells) = some after := by simpa [replay,hs] using h
        apply ih hrest
        obtain ⟨c,hc,hx⟩ := hw
        rcases List.mem_cons.mp hc with heq | htail
        · subst c
          obtain ⟨d,hd,hy⟩ := op.preserves hx v hs
          exact ⟨d,List.mem_append.mpr (Or.inl hd),hy⟩
        · exact ⟨c,List.mem_append.mpr (Or.inr htail),hx⟩

def Covers (before after : List Cell) : Prop :=
  ∀ {x : Point}, x.Valid → Witness before x → Witness after x

theorem Covers.trans {first middle last : List Cell} (h₁ : Covers first middle)
    (h₂ : Covers middle last) : Covers first last := fun v w => h₂ v (h₁ v w)

theorem Covers.ofReplay {code : List Step} {before after : List Cell}
    (h : replay code before = some after) : Covers before after := fun v w => replay_preserves h v w

def root (e f : Range) : Cell :=
  ⟨⟨⟨3,false⟩,⟨5,false⟩,⟨7,false⟩,e,f,⟨2,false⟩⟩,A224H1Cover.eligibleQuotients⟩

def roots : List Cell := [root ⟨1,true⟩ ⟨2,false⟩,root ⟨2,false⟩ ⟨1,true⟩,root ⟨2,false⟩ ⟨2,false⟩]

def initial : List Cell := roots.filterMap fun s => s.normalize none

private theorem root_contains {x : Point} {e f : Range} (v : x.Valid)
    (he : e.Contains x.e) (hf : f.Contains x.f) : (root e f).Contains x := by
  obtain ⟨hpq,hqr⟩ := v.spaced
  have hp := v.pLower
  constructor
  · intro i
    cases i
    · exact ⟨hp,fun h => by contradiction⟩
    · exact ⟨by change 5 ≤ x.q; omega,fun h => by contradiction⟩
    · exact ⟨v.rLower,fun h => by contradiction⟩
    · exact he
    · exact hf
    · exact ⟨v.gLower,fun h => by contradiction⟩
  · change x.k ∈ A224H1Cover.eligibleQuotients
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr v.kUpper,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨v.kLower,List.all_eq_true.mpr ?_⟩
    intro t _
    rw [decide_eq_true_eq]
    exact fun h => v.nonsquare ⟨t,h⟩

theorem initial_witness {x : Point} (v : x.Valid) : Witness initial x := by
  apply Witness.normalized _ v none
  have hE := v.ePos
  have hF := v.fPos
  have pinOne {n : Nat} (hn : n = 1) : (Range.mk 1 true).Contains n := ⟨Nat.le_of_eq hn.symm,fun _ => hn⟩
  have tailTwo {n : Nat} (hn : 2 ≤ n) : (Range.mk 2 false).Contains n :=
    ⟨hn,fun impossible => by cases impossible⟩
  by_cases he : x.e = 1
  · have hf : x.f ≠ 1 := fun hf => v.notBothOne ⟨he,hf⟩
    exact ⟨_,List.mem_cons_self,root_contains v (pinOne he) (tailTwo (by omega))⟩
  · have he' : (Range.mk 2 false).Contains x.e := tailTwo (by omega)
    by_cases hf : x.f = 1
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,root_contains v he' (pinOne hf)⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),root_contains v he'
        (tailTwo (by omega))⟩

theorem Covers.excludes {x : Point} (h : Covers initial []) (v : x.Valid) : False := by
  obtain ⟨s,hs,_⟩ := h v (initial_witness v)
  exact List.not_mem_nil hs

end A224H2Cover

namespace A224H1Link

open A224H1Cover A224BoxBounds A224CofactorCertificate A224LastPrimeWindow

/-- The equality negated in H1 of the three-prime reduction. -/
def Cleared (p q r e f k : Nat) : Prop :=
  let d := 8*(p+1)*(q+1)*(r+1)
  let s := (p*p^e+(if Even e then p+2 else 2*p+1)) *
    (q*q^f+(if Even f then q+2 else 2*q+1)) *
    (r*r+(if Even (1 : Nat) then r+2 else 2*r+1))
  d^2*((p^e*q^f*r)^2-1) = k*s*(s-d)

theorem correction_even (p e : Nat) :
    correction p e = if Even e then p+2 else 2*p+1 := by
  by_cases h : Even e
  · simp [correction, Nat.even_iff.mp h, h]
  · have hm : e%2 ≠ 0 := fun hz => h (Nat.even_iff.mpr hz)
    simp only [correction, if_neg h, if_neg hm]

theorem integral_count {p : Nat} (hp : p%2 = 1) (e : Nat) :
    2*(p+1) ∣ p*p^e+correction p e := by
  let m := p/2
  have hm : p = 2*m+1 := by dsimp [m]; omega
  induction e using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, ?_⟩
    simp [correction]
    omega
  | one =>
    refine ⟨m+1, ?_⟩
    simp only [pow_one, show correction p 1 = 2*p+1 by rfl]
    rw [hm]
    ring
  | more e ih _ =>
    have hm2 : (e+2)%2 = e%2 := by omega
    have hcorr : correction p (e+2) = correction p e := by simp only [correction, hm2]
    have hsq : p^2 = 1+2*(p+1)*m := by rw [hm]; ring
    have hpow : p*p^(e+2) = p*p^e + (2*(p+1))*(p*p^e*m) := by
      rw [pow_add, hsq]
      ring
    rw [hcorr, hpow, add_right_comm (p*p^e)]
    exact dvd_add ih (dvd_mul_right _ _)

theorem count_at_least_two {p e a : Nat} (hp : 3 ≤ p) (he : 2 ≤ e)
    (h : 2*(p+1)*a = p*p^e+correction p e) : 2 ≤ a := by
  have hlo : 9*p ≤ p*p^e := by
    have h9 : 9 ≤ p^2 := Nat.pow_le_pow_left hp 2
    have hexp : p^2 ≤ p^e := Nat.pow_le_pow_right (by omega) he
    simpa only [mul_comm 9] using Nat.mul_le_mul_left p (h9.trans hexp)
  by_contra ha
  have ha' : a ≤ 1 := by omega
  have hle := Nat.mul_le_mul_left (2*(p+1)) ha'
  rw [h, mul_one] at hle
  omega

private theorem recover_equation {p q r e f k a b c : Nat} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (ha : 2*(p+1)*a = p*p^e+correction p e)
    (hb : 2*(q+1)*b = q*q^f+correction q f) (hc : 2*c = r+1)
    (h : Cleared p q r e f k) :
    let n := p^e*q^f*r
    n*n = k*(a*b*c)*(a*b*c-1)+1 := by
  let d := 8*(p+1)*(q+1)*(r+1)
  let s := (p*p^e+correction p e)*(q*q^f+correction q f)*(r*r+(2*r+1))
  let n := p^e*q^f*r
  let A := a*b*c
  have hcleared : d^2*(n^2-1) = k*s*(s-d) := by
    simpa only [Cleared, d, s, n, correction_even, if_neg (show ¬Even (1 : Nat) by decide)] using h
  have hrc : 2*(r+1)*c = r*r+(2*r+1) := calc
    _ = (r+1)*(2*c) := by ac_rfl
    _ = _ := by rw [hc]; ring
  have hs : d*A = s := calc
    _ = (2*(p+1)*a)*(2*(q+1)*b)*(2*(r+1)*c) := by
      change (2*2*2)*(p+1)*(q+1)*(r+1)*(a*b*c) = _
      ac_rfl
    _ = _ := by rw [ha, hb, hrc]
  have hsSub : d*(A-1) = s-d := by rw [Nat.mul_sub_left_distrib, hs, Nat.mul_one]
  have hscaled : d^2*(n*n-1) = d^2*(k*A*(A-1)) := calc
    _ = d^2*(n^2-1) := by rw [pow_two n]
    _ = k*s*(s-d) := hcleared
    _ = _ := by rw [← hsSub, ← hs, pow_two d]; ac_rfl
  have hd0 : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos p)) (Nat.succ_pos q)) (Nat.succ_pos r)
  have hd : 0 < d^2 := Nat.pow_pos hd0
  have hsub := Nat.eq_of_mul_eq_mul_left hd hscaled
  have hn0 : 0 < n := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hq)) hr
  have hn : 1 ≤ n*n := Nat.mul_pos hn0 hn0
  exact (Nat.sub_add_cancel hn).symm.trans (congrArg (· + 1) hsub)

private theorem fermat {p : Nat} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    a^(p-1) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let u := Units.mk0 a ha
  have h : u^Fintype.card ((ZMod p)ˣ) = 1 := pow_card_eq_one
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h
  simpa [u] using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) h

theorem residue_of_divisor {n A k p : Nat} (hp : p.Prime) (hodd : p%2 = 1)
    (hd : p ∣ n) (hA : 1 ≤ A) (hk : 4 ≤ k) (heq : n*n = k*A*(A-1)+1) :
    residueAllows p k = true := by
  obtain ⟨hkdiv, hsq⟩ := quotient_residue hp.one_lt hd hA hk heq
  have hkmod : k%p ≠ 0 := fun hm => hkdiv (Nat.dvd_of_mod_eq_zero hm)
  let z := k*(k-4)
  let w := k*(2*A-1)
  have hwz : (w : ZMod p)*(w : ZMod p) = (z : ZMod p) := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' (w*w) z p).2 hsq
  have hz : (z : ZMod p)^(p/2) = 0 ∨ (z : ZMod p)^(p/2) = 1 := by
    by_cases hw : (w : ZMod p) = 0
    · have hexp : p/2 ≠ 0 := by have := hp.one_lt; omega
      exact Or.inl (by rw [← hwz, hw, zero_mul, zero_pow hexp])
    · have hexp : 2*(p/2) = p-1 := by omega
      exact Or.inr (by rw [← hwz, ← pow_two, ← pow_mul, hexp]; exact fermat hp hw)
  have hz' : z^(p/2)%p = 0 ∨ z^(p/2)%p = 1 := by
    rcases hz with hz | hz
    · left
      have hval := congrArg (fun v : ZMod p => v.val) hz
      simpa only [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_zero] using hval
    · right
      have hval := congrArg (fun v : ZMod p => v.val) hz
      simpa only [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt hp.one_lt] using hval
  have hcheck : (z%p != 0 || z%(p*p) == 0) = true := by
    by_cases hzero : z%p = 0
    · have hwDvd : p ∣ w := hp.dvd_of_dvd_pow (show p ∣ w^2 from by
        rw [pow_two]; exact Nat.dvd_of_mod_eq_zero (hsq.trans hzero))
      have hpp : 1 < p*p := Nat.lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul hp.two_le hp.two_le)
      have hs2 := (quotient_residue_of_dvd_square hpp (mul_dvd_mul hd hd) hA hk heq).2
      have hz2 : z%(p*p) = 0 := hs2.symm.trans (Nat.mod_eq_zero_of_dvd (mul_dvd_mul hwDvd hwDvd))
      simp [hz2]
    · simp [hzero]
  change (((k%p != 0) && (binaryModPow z (p/2) p == 0 || binaryModPow z (p/2) p == 1)) &&
    (z%p != 0 || z%(p*p) == 0)) = true
  rw [binaryModPow_eq,hcheck]
  rcases hz' with hv | hv <;> simp [hkmod,hv]

theorem prime_has_no_proper_divisor {p : Nat} (hp : p.Prime) :
    A224PrimeGaps.NoProperDivisor p := by
  intro d hd1 hdp hmod
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hmod) with hd | hd <;> omega

theorem exists_valid {p q r e f k : Nat} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hp389 : p < 389)
    (he : 1 < e) (hf : 1 < f) (hhigh : 2 < e ∨ 2 < f)
    (hk25 : 25 < k) (hk214 : k < 214) (hns : ¬IsSquare k) (h : Cleared p q r e f k) :
    ∃ x : Point, x.Valid ∧ x.p = p := by
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqOdd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hrOdd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  let n := p^e*q^f*r
  let a := count p e
  let b := count q f
  let c := (r+1)/2
  let x : Point := ⟨p,q,r,e,f,k,a,b,c⟩
  have ha : 2*(p+1)*a = p*p^e+correction p e := Nat.mul_div_cancel' (integral_count hpOdd e)
  have hb : 2*(q+1)*b = q*q^f+correction q f := Nat.mul_div_cancel' (integral_count hqOdd f)
  have hc : 2*c = r+1 := by dsimp [c]; omega
  have hA : 2 ≤ a*b := by
    have ha2 := count_at_least_two hp3 (by omega) ha
    have hb2 := count_at_least_two (by omega) (by omega) hb
    exact (show 2 ≤ 2*2 by decide).trans (Nat.mul_le_mul ha2 hb2)
  have hn : n*n = k*(a*b*c)*(a*b*c-1)+1 := recover_equation hp.pos hq.pos hr.pos ha hb hc h
  have axisPrime (i : Axis) (hi : i.isPrime = true) : (x.get i).Prime := by
    cases i
    · exact hp
    · exact hq
    · exact hr
    · cases hi
    · cases hi
  have axisOdd (i : Axis) (hi : i.isPrime = true) : x.get i % 2 = 1 := by
    cases i
    · exact hpOdd
    · exact hqOdd
    · exact hrOdd
    · cases hi
    · cases hi
  have axisDiv (i : Axis) (hi : i.isPrime = true) : x.get i ∣ n := by
    cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    · exact dvd_mul_left _ _
    · cases hi
    · cases hi
  have hCount : 1 ≤ a*b*c := Nat.mul_pos (by omega) (by dsimp [c]; omega)
  refine ⟨x, ⟨hp3,hp389,hpq,hqr,by exact he,by exact hf,hhigh,hk25,hk214,?_,axisOdd,
    ?_,?_,hA,ha,hb,hc,hn⟩,rfl⟩
  · rintro ⟨t, ht⟩
    exact hns ⟨t,ht.symm⟩
  · exact fun i hi => prime_has_no_proper_divisor (axisPrime i hi)
  · exact fun i hi => residue_of_divisor (axisPrime i hi) (axisOdd i hi) (axisDiv i hi)
      hCount (show 4 ≤ k from by omega) hn

theorem H1_of_noValid (excluded : ∀ x : Point, x.Valid → False) :
    ∀ p q r e f k : Nat, p.Prime → q.Prime → r.Prime →
      3 ≤ p → p < q → q < r → p < 389 → 1 < e → 1 < f → (2 < e ∨ 2 < f) →
      25 < k → k < 214 → ¬IsSquare k → ¬Cleared p q r e f k := by
  intro p q r e f k hp hq hr hp3 hpq hqr hp389 he hf hhigh hk25 hk214 hns hh
  obtain ⟨x, valid, _⟩ := exists_valid hp hq hr hp3 hpq hqr hp389 he hf hhigh hk25 hk214 hns hh
  exact excluded x valid

end A224H1Link

namespace A224H2Link

open A224H2Cover A224BoxBounds A224CofactorCertificate

def Cleared (p q r e f g k : Nat) : Prop :=
  let d := 8*(p+1)*(q+1)*(r+1)
  let s := (p*p^e+(if Even e then p+2 else 2*p+1)) *
    (q*q^f+(if Even f then q+2 else 2*q+1)) *
    (r*r^g+(if Even g then r+2 else 2*r+1))
  d^2*((p^e*q^f*r^g)^2-1) = k*s*(s-d)

private theorem count_pos {p e a : Nat} (hp : 0 < p)
    (h : 2*(p+1)*a = p*p^e+correction p e) : 1 ≤ a := by
  have hn : 0 < p*p^e := Nat.mul_pos hp (Nat.pow_pos hp)
  by_cases ha : a = 0
  · rw [ha,Nat.mul_zero] at h
    omega
  · exact Nat.pos_of_ne_zero ha

private theorem recover_equation {p q r e f g k a b c : Nat} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (ha : 2*(p+1)*a = p*p^e+correction p e)
    (hb : 2*(q+1)*b = q*q^f+correction q f) (hc : 2*(r+1)*c = r*r^g+correction r g)
    (h : Cleared p q r e f g k) :
    let n := p^e*q^f*r^g
    n*n = k*(a*b*c)*(a*b*c-1)+1 := by
  let d := 8*(p+1)*(q+1)*(r+1)
  let s := (p*p^e+correction p e)*(q*q^f+correction q f)*(r*r^g+correction r g)
  let n := p^e*q^f*r^g
  let A := a*b*c
  have hcleared : d^2*(n^2-1) = k*s*(s-d) := by
    simpa only [Cleared, d, s, n, A224H1Link.correction_even] using h
  have hs : d*A = s := calc
    _ = (2*(p+1)*a)*(2*(q+1)*b)*(2*(r+1)*c) := by
      change (2*2*2)*(p+1)*(q+1)*(r+1)*(a*b*c) = _
      ac_rfl
    _ = _ := by rw [ha,hb,hc]
  have hsSub : d*(A-1) = s-d := by rw [Nat.mul_sub_left_distrib,hs,Nat.mul_one]
  have hscaled : d^2*(n*n-1) = d^2*(k*A*(A-1)) := calc
    _ = d^2*(n^2-1) := by rw [pow_two n]
    _ = k*s*(s-d) := hcleared
    _ = _ := by rw [← hsSub,← hs,pow_two d]; ac_rfl
  have hd : 0 < d^2 := Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.succ_pos p)) (Nat.succ_pos q)) (Nat.succ_pos r))
  have hsub := Nat.eq_of_mul_eq_mul_left hd hscaled
  have hn0 : 0 < n := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hq)) (Nat.pow_pos hr)
  have hn : 1 ≤ n*n := Nat.mul_pos hn0 hn0
  exact (Nat.sub_add_cancel hn).symm.trans (congrArg (· + 1) hsub)

theorem exists_valid {p q r e f g k : Nat} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hp389 : p < 389)
    (he : 0 < e) (hf : 0 < f) (hg : 1 < g) (hnot : ¬(e=1 ∧ f=1))
    (hhigh : 2 < e ∨ 2 < f ∨ 2 < g) (hk25 : 25 < k) (hk214 : k < 214) (hns : ¬IsSquare k)
    (h : Cleared p q r e f g k) : ∃ x : Point, x.Valid := by
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqOdd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hrOdd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  let n := p^e*q^f*r^g
  let a := count p e
  let b := count q f
  let c := count r g
  let b2 := count r 2
  let x : Point := ⟨p,q,r,e,f,g,k,a,b,c,b2⟩
  have ha : 2*(p+1)*a = p*p^e+correction p e := Nat.mul_div_cancel' (A224H1Link.integral_count hpOdd e)
  have hb : 2*(q+1)*b = q*q^f+correction q f := Nat.mul_div_cancel' (A224H1Link.integral_count hqOdd f)
  have hc : 2*(r+1)*c = r*r^g+correction r g := Nat.mul_div_cancel' (A224H1Link.integral_count hrOdd g)
  have hb2 : 2*(r+1)*b2 = r*(r*r)+(r+2) := by
    have h2 : 2*(r+1)*b2 = r*r^2+correction r 2 := Nat.mul_div_cancel' (A224H1Link.integral_count hrOdd 2)
    simpa only [pow_two,show correction r 2 = r+2 from rfl] using h2
  have hc1 := count_pos hr.pos hc
  have hA : 2 ≤ a*b := by
    by_cases he2 : 2 ≤ e
    · simpa only [Nat.mul_one] using Nat.mul_le_mul (A224H1Link.count_at_least_two hp3 he2 ha) (count_pos hq.pos hb)
    · have he1 : e = 1 := by omega
      have hf1 : f ≠ 1 := fun bad => hnot ⟨he1,bad⟩
      have hb2 := A224H1Link.count_at_least_two (p := q) (by omega) (by omega) hb
      simpa only [Nat.one_mul] using Nat.mul_le_mul (count_pos hp.pos ha) hb2
  have hn : n*n = k*(a*b*c)*(a*b*c-1)+1 := recover_equation hp.pos hq.pos hr.pos ha hb hc h
  have axisPrime (i : Axis) (hi : i.isPrime = true) : (x.get i).Prime := by
    cases i
    · exact hp
    · exact hq
    · exact hr
    · cases hi
    · cases hi
    · cases hi
  have axisOdd (i : Axis) (hi : i.isPrime = true) : x.get i % 2 = 1 := by
    cases i
    · exact hpOdd
    · exact hqOdd
    · exact hrOdd
    · cases hi
    · cases hi
    · cases hi
  have axisDiv (i : Axis) (hi : i.isPrime = true) : x.get i ∣ n := by
    cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    · exact dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _
    · cases hi
    · cases hi
    · cases hi
  have hCount : 1 ≤ a*b*c := Nat.mul_le_mul (Nat.le_trans (show 1 ≤ 2 from by decide) hA) hc1
  refine ⟨x, ⟨hp3,hp389,hpq,hqr,he,hf,hg,hnot,hhigh,hk25,hk214,?_,axisOdd,?_,?_,hA,hc1,ha,hb,hc,hb2,hn⟩⟩
  · rintro ⟨t,ht⟩
    exact hns ⟨t,ht.symm⟩
  · exact fun i hi => A224H1Link.prime_has_no_proper_divisor (axisPrime i hi)
  · exact fun i hi => A224H1Link.residue_of_divisor (axisPrime i hi) (axisOdd i hi) (axisDiv i hi)
      hCount (show 4 ≤ k from by omega) hn

theorem H2_of_noValid (excluded : ∀ x : Point, x.Valid → False) :
    ∀ p q r e f g k : Nat, p.Prime → q.Prime → r.Prime →
      3 ≤ p → p < q → q < r → p < 389 → 0 < e → 0 < f → 1 < g →
      ¬(f=1 ∧ g=1 ∨ e=1 ∧ g=1 ∨ e=1 ∧ f=1) → (2<e ∨ 2<f ∨ 2<g) →
      25 < k → k < 214 → ¬IsSquare k → ¬Cleared p q r e f g k := by
  intro p q r e f g k hp hq hr hp3 hpq hqr hp389 he hf hg hn hhigh hk25 hk214 hns hcleared
  have hnot : ¬(e=1 ∧ f=1) := fun hf => hn (Or.inr (Or.inr hf))
  obtain ⟨x,valid⟩ := exists_valid hp hq hr hp3 hpq hqr hp389 he hf hg hnot hhigh hk25 hk214 hns hcleared
  exact excluded x valid

end A224H2Link

namespace A224H2LiteralCertificate

open A224BoxBounds A224H2Cover

private def interval (n : Nat) : Range := ⟨n/2,n%2 == 1⟩
private def cell (p q r e f g : Nat) (ks : List Nat) : Cell :=
  ⟨⟨interval p,interval q,interval r,interval e,interval f,interval g⟩,ks⟩

private def window (rows : List (Nat × Nat)) : Step :=
  .last (rows.map fun (lo,hi) => if lo = 0 then .tooLow else .interval lo hi)

private def quadratics (rows : List (List Nat)) : Step :=
  .quadratic (rows.map fun roots => match roots with
    | [] => .tooHigh
    | [r] => .single r
    | r :: s :: _ => .both r s)

private abbrev op0 : Step := .split .e
private abbrev op1 : Step := .split .f
private abbrev op2 : Step := .prime .q [3]
private abbrev op3 : Step := .prime .q []
private abbrev op4 : Step := .prime .q [5,3]
private abbrev op5 : Step := .prime .q [3,5]
private abbrev op6 : Step := .split .g
private abbrev op7 : Step := .prime .q [7,3]
private abbrev op8 : Step := .prime .q [3,7]
private abbrev op9 : Step := .composite .r 3
private abbrev op10 : Step := .prime .q [3,7,5,3]
private abbrev op11 : Step := .prime .q [11,3]
private abbrev op12 : Step := .prime .q [3,5,7,3]
private abbrev op13 : Step := .prime .q [7,3,5]
private abbrev op14 : Step := .prime .q [13,3]
private abbrev op15 : Step := .prime .q [3,13]
private abbrev op16 : Step := .prime .q [5,3,7]
private abbrev op17 : Step := .prime .q [3,5,13,3]
private abbrev op18 : Step := .prime .q [3,11]
private abbrev op19 : Step := .prime .q [3,5,11,3]
private abbrev op20 : Step := .prime .q [11,3,5]
private abbrev op21 : Step := .prime .q [3,19]
private abbrev op22 : Step := .prime .q [3,11,7,3]
private abbrev op23 : Step := .composite .r 5
private abbrev op24 : Step := .prime .q [3,17]
private abbrev op25 : Step := .prime .q [3,11,5,3]
private abbrev op26 : Step := .prime .q [3,7,17,3]
private abbrev op27 : Step := .prime .q [23,3]
private abbrev op28 : Step := .prime .q [5,3,7,11,3,5]
private abbrev op29 : Step := .prime .q [5,3,13,7,3,5]
private abbrev op30 : Step := .prime .q [19,3,5]
private abbrev op31 : Step := .prime .q [13,3,5]
private abbrev op32 : Step := .prime .q [3,5,7,3,13]
private abbrev op33 : Step := .prime .q [19,3]
private abbrev op34 : Step := .prime .q [3,7,5,3,11]
private abbrev op35 : Step := .prime .q [17,3,5]
private abbrev op36 : Step := .prime .q [11,3,17,5,3,7]
private abbrev op37 : Step := .prime .q [7,3,11,5,3]
private abbrev op38 : Step := .prime .q [13,3,11]
private abbrev op39 : Step := .composite .r 7
private abbrev op40 : Step := .prime .q [3,7,11,3]
private abbrev op41 : Step := .prime .q [29,3]
private abbrev op42 : Step := .prime .q [3,19,7,3]
private abbrev op43 : Step := .prime .q [3,23,5,3]
private abbrev op44 : Step := .prime .p []
private abbrev op45 : Step := .prime .q [5,3,13]
private abbrev op46 : Step := .prime .q [5,3,11]
private abbrev op47 : Step := .prime .q [3,13,5,3]
private abbrev op48 : Step := .prime .p [3]
private abbrev op49 : Step := .prime .q [17,3,7]
private abbrev op50 : Step := .prime .q [3,7,13,3]
private abbrev op51 : Step := .prime .q [3,5,17,3]
private abbrev op52 : Step := .prime .q [7,3,13]
private abbrev op53 : Step := .prime .q [3,5,19,3]
private abbrev op54 : Step := .prime .q [7,3,5,11,3]
private abbrev op55 : Step := .prime .q [3,17,23,3,13,5,3,7]
private abbrev op56 : Step := .prime .q [11,3,7]
private abbrev op57 : Step := .prime .q [19,3,7]
private abbrev op58 : Step := .prime .q [3,7,5,3,17]
private abbrev op59 : Step := .prime .q [3,5,23,3,11]
private abbrev op60 : Step := .prime .q [5,3,19,11,3,5]
private abbrev op61 : Step := .prime .q [17,3,11,5,3]
private abbrev op62 : Step := .composite .r 11
private abbrev op63 : Step := .prime .q [29,3,5,7,3,23]
private abbrev op64 : Step := .prime .q [5,3,11,13,3,5]
private abbrev op65 : Step := .prime .q [7,3,19,5,3,29,17,3,5]
private abbrev op66 : Step := .prime .q [5,3,7,31,3,5]
private abbrev op67 : Step := .prime .q [5,3,23]
private abbrev op68 : Step := .composite .r 13
private abbrev op69 : Step := .prime .q [17,3]
private abbrev op70 : Step := .skip .q [3]
private abbrev op71 : Step := .prime .q [3,7,17,3,19]
private abbrev op72 : Step := .prime .q [37,3]
private abbrev op73 : Step := .prime .q [3,29,5,3,13,23,3,5]
private abbrev op74 : Step := .prime .q [3,31]
private abbrev op75 : Step := .prime .q [3,11,5,3,17,7,3,5,31,3]
private abbrev op76 : Step := .prime .q [3,13,19,3]
private abbrev op77 : Step := .prime .q [7,3,13,5,3]
private abbrev op78 : Step := .prime .q [3,11,5,3,7]
private abbrev op79 : Step := .prime .q [5,3,17]
private abbrev op80 : Step := .prime .q [3,5,17,3,7]
private abbrev op81 : Step := .prime .q [3,7,5,3,13]
private abbrev op82 : Step := .prime .q [3,43,7,3]
private abbrev op83 : Step := .prime .q [3,23]
private abbrev op84 : Step := .prime .p [5,3]
private abbrev op85 : Step := .prime .q [3,17,11,3,29]
private abbrev op86 : Step := .prime .q [13,3,5,7,3,31,19,3]
private abbrev op87 : Step := .prime .q [3,11,31,3,7,13,3,17,5,3,19,7,3,5,23,3]
private abbrev op88 : Step := .prime .q [3,5,19,3,13,7,3,11]
private abbrev op89 : Step := .prime .q [17,3,5,13,3,7]
private abbrev op90 : Step := .prime .q [3,5,31,3]
private abbrev op91 : Step := .prime .q [11,3,5,7,3]
private abbrev op92 : Step := .prime .q [5,3,7,37,3,5]
private abbrev op93 : Step := .prime .q [3,29]
private abbrev op94 : Step := .prime .q [37,3,5]
private abbrev op95 : Step := .skip .q [5,3]
private abbrev op96 : Step := .prime .q [19,3,5,11,3]
private abbrev op97 : Step := .prime .q [17,3,37,7,3]
private abbrev op98 : Step := .prime .q [3,5,29,3,23]
private abbrev op99 : Step := .prime .q [11,3,19]
private abbrev op100 : Step := .prime .q [3,7,23,3]
private abbrev op101 : Step := .prime .q [11,3,31,5,3,17,13,3,5]
private abbrev op102 : Step := .prime .q [3,7,5,3,23,41,3,5,7,3,19]
private abbrev op103 : Step := .prime .q [3,19,5,3]
private abbrev op104 : Step := .prime .q [29,3,5,17,3]
private abbrev op105 : Step := .prime .q [5,3,37]
private abbrev op106 : Step := .prime .q [5,3,31]
private abbrev op107 : Step := .composite .r 19
private abbrev op108 : Step := .prime .p [3,5]
private abbrev op109 : Step := .prime .q [47,3]
private abbrev op110 : Step := .prime .q [23,3,5]
private abbrev op111 : Step := .prime .q [3,59]
private abbrev op112 : Step := .composite .r 17
private abbrev op113 : Step := .prime .q [3,41,5,3,29,7,3,5]
private abbrev op114 : Step := .prime .q [7,3,23,17,3]
private abbrev op115 : Step := .prime .q [3,5,11,3,7,19,3]
private abbrev op116 : Step := .prime .q [43,3,17,5,3,11]
private abbrev op117 : Step := .prime .q [31,3,5,7,3]
private abbrev op118 : Step := .prime .q [5,3,19,17,3,5,41,3]
private abbrev op119 : Step := .prime .q [3,13,7,3,29,5,3]
private abbrev op120 : Step := .prime .q [3,5,19,3,37,13,3,7,11,3]
private abbrev op121 : Step := .prime .q [13,3,5,23,3,7]
private abbrev op122 : Step := .prime .q [3,11,29,3]
private abbrev op123 : Step := .prime .q [11,3,7,5,3]
private abbrev op124 : Step := .prime .q [41,3,5]
private abbrev op125 : Step := .prime .q [5,3,19]
private abbrev op126 : Step := .prime .q [3,17,5,3]
private abbrev op127 : Step := .prime .q [29,3,5]
private abbrev op128 : Step := .prime .q [3,5,37,3]
private abbrev op129 : Step := .composite .r 31
private abbrev op130 : Step := .skip .q [3,5]
private abbrev op131 : Step := .prime .q [19,3,5,31,3]
private abbrev op132 : Step := .prime .q [41,3]
private abbrev op133 : Step := .prime .q [43,3,5]
private abbrev op134 : Step := .prime .q [17,3,7,5,3]
private abbrev op135 : Step := .prime .q [3,7,5,3,43]
private abbrev op136 : Step := .prime .q [7,3,11]
private abbrev op137 : Step := .prime .q [53,3]
private abbrev op138 : Step := .prime .q [11,3,13]
private abbrev op139 : Step := .prime .q [3,41,5,3]
private abbrev op140 : Step := .prime .q [3,43,5,3]
private abbrev op141 : Step := .composite .r 23
private abbrev op142 : Step := .prime .q [3,29,13,3,11,5,3]
private abbrev op143 : Step := .prime .q [3,5,11,3,13,41,3,7]
private abbrev op144 : Step := .prime .q [3,37,5,3,11,7,3,5,13,3,31]
private abbrev op145 : Step := .prime .q [3,5,17,3,23,7,3]
private abbrev op146 : Step := .prime .q [3,5,37,3,7,31,3]
private abbrev op147 : Step := .prime .q [5,3,43]
private abbrev op148 : Step := .prime .q [3,5,7,3,11,23,3,13,17,3]
private abbrev op149 : Step := .prime .q [7,3,17,5,3,23]
private abbrev op150 : Step := .prime .q [7,3,5,29,3]
private abbrev op151 : Step := .prime .q [31,3,11,5,3]
private abbrev op152 : Step := .prime .q [37,3,13,5,3,19,47,3,5,11,3,41]
private abbrev op153 : Step := .prime .q [3,23,13,3,7,5,3,11]
private abbrev op154 : Step := .prime .q [17,3,43]
private abbrev op155 : Step := .prime .q [3,13,11,3,17,7,3,31,5,3]
private abbrev op156 : Step := .prime .q [29,3,5,13,3]
private abbrev op157 : Step := .prime .q [3,7,23,3,19,5,3]
private abbrev op158 : Step := .prime .q [43,3,37,11,3]
private abbrev op159 : Step := .prime .q [5,3,7,19,3,5]
private abbrev op160 : Step := .prime .q [13,3,41]
private abbrev op161 : Step := .prime .q [5,3,31,11,3,5]
private abbrev op162 : Step := .prime .q [3,17,47,3]
private abbrev op163 : Step := .prime .q [3,7,53,3,29,5,3]
private abbrev op164 : Step := .prime .q [7,3,5,11,3,19]
private abbrev op165 : Step := .prime .q [7,3,47,19,3,13,5,3]
private abbrev op166 : Step := .prime .q [3,23,37,3]
private abbrev op167 : Step := .prime .q [29,3,7,5,3]
private abbrev op168 : Step := .prime .q [17,3,5,7,3,13]
private abbrev op169 : Step := .prime .q [3,5,13,3,11,19,3,29,7,3,41,5,3]
private abbrev op170 : Step := .prime .q [23,3,7]
private abbrev op171 : Step := .prime .q [17,3,11]
private abbrev op172 : Step := .prime .q [3,43,5,3,7]
private abbrev op173 : Step := .prime .q [3,37,7,3,17]
private abbrev op174 : Step := .prime .q [11,3,5,19,3,7,29,3,13]
private abbrev op175 : Step := .prime .q [3,5,53,3,31,13,3]
private abbrev op176 : Step := .prime .q [43,3,7,5,3,47,23,3,5,7,3,29]
private abbrev op177 : Step := .prime .q [3,19,5,3,11]
private abbrev op178 : Step := .prime .q [31,3,23,7,3]
private abbrev op179 : Step := .prime .q [3,53,5,3,41,7,3,5,17,3]
private abbrev op180 : Step := .prime .q [3,13,5,3,7]
private abbrev op181 : Step := .prime .q [3,5,29,3,17,7,3,19,11,3,37,5,3]
private abbrev op182 : Step := .prime .q [7,3,5,19,3]
private abbrev op183 : Step := .prime .q [7,3,5,61,3]
private abbrev op184 : Step := .prime .q [5,3,11,7,3,5]
private abbrev op185 : Step := .prime .q [5,3,7,13,3,5]
private abbrev op186 : Step := .prime .q [5,3,19,7,3,5]
private abbrev op187 : Step := .prime .q [5,3,29]
private abbrev op188 : Step := .prime .q [3,5,47,3,13]
private abbrev op189 : Step := .prime .q [3,11,31,3,17,5,3]
private abbrev op190 : Step := .prime .q [3,5,43,3,19,41,3]
private abbrev op191 : Step := .prime .q [5,3,13,11,3,5,23,3,47]
private abbrev op192 : Step := .prime .q [3,7,19,3,11,5,3]
private abbrev op193 : Step := .prime .q [3,23,5,3,7,59,3,5,11,3]
private abbrev op194 : Step := .prime .q [3,31,5,3,11]
private abbrev op195 : Step := .prime .q [3,53,11,3]
private abbrev op196 : Step := .prime .q [3,17,37,3]
private abbrev op197 : Step := .prime .q [5,3,59,13,3,5]
private abbrev op198 : Step := .prime .q [3,7,41,3,13,5,3]
private abbrev op199 : Step := .prime .q [13,3,29,5,3,7]
private abbrev op200 : Step := .prime .q [3,47,5,3]
private abbrev op201 : Step := .prime .q [61,3,5]
private abbrev op202 : Step := .prime .q [3,37]
private abbrev op203 : Step := .prime .q [3,19,5,3,23,11,3,5,13,3]
private abbrev op204 : Step := .prime .q [19,3,5,7,3,17]
private abbrev op205 : Step := .prime .q [5,3,13,37,3,5,11,3]
private abbrev op206 : Step := .prime .q [5,3,11,23,3,5]
private abbrev op207 : Step := .prime .q [5,3,53,7,3,5]
private abbrev op208 : Step := .prime .q [3,17,5,3,7,47,3,5]
private abbrev op209 : Step := .prime .q [3,5,31,3,7]
private abbrev op210 : Step := .prime .q [11,3,59,5,3,37,17,3,5]
private abbrev op211 : Step := .prime .q [3,11,29,3,41,23,3,7,5,3]
private abbrev op212 : Step := .prime .q [13,3,5,7,3]
private abbrev op213 : Step := .prime .q [3,29,37,3,11,7,3,13,5,3]
private abbrev op214 : Step := .prime .q [3,31,17,3,7,13,3]
private abbrev op215 : Step := .prime .q [3,5,23,3,13,7,3]
private abbrev op216 : Step := .prime .q [3,7,67,3]
private abbrev op217 : Step := .prime .q [3,43]
private abbrev op218 : Step := .prime .q [7,3,5,13,3]
private abbrev op219 : Step := .prime .q [31,3]
private abbrev op220 : Step := .prime .q [59,3]
private abbrev op221 : Step := .prime .p [7,3]
private abbrev op222 : Step := .prime .p [3,7]
private abbrev op223 : Step := .prime .q [41,3,5,11,3,7]
private abbrev op224 : Step := .prime .q [3,23,5,3,11,43,3,5]
private abbrev op225 : Step := .prime .q [3,11,17,3]
private abbrev op226 : Step := .prime .q [71,3,5,7,3]
private abbrev op227 : Step := .prime .q [7,3,31]
private abbrev op228 : Step := .prime .q [3,67]
private abbrev op229 : Step := .prime .q [3,5,13,3,7]
private abbrev op230 : Step := .prime .q [3,37,47,3,53,59,3,7,5,3,13]
private abbrev op231 : Step := .prime .q [3,31,7,3]
private abbrev op232 : Step := .prime .q [3,11,13,3,59,31,3,19,5,3,7,29,3,5]
private abbrev op233 : Step := .prime .q [3,61,7,3]
private abbrev op234 : Step := .prime .q [5,3,29,13,3,5,41,3]
private abbrev op235 : Step := .prime .q [53,3,7,5,3]
private abbrev op236 : Step := .prime .q [3,19,43,3,11,5,3,23]
private abbrev op237 : Step := .prime .q [61,3]
private abbrev op238 : Step := .prime .q [5,3,41,17,3,5,11,3]
private abbrev op239 : Step := .prime .q [5,3,7,23,3,5,13,3,19,7,3]
private abbrev op240 : Step := .prime .q [3,29,5,3,47]
private abbrev op241 : Step := .prime .q [3,7,17,3,23,19,3]
private abbrev op242 : Step := .prime .q [3,17,11,3,7,5,3,31]
private abbrev op243 : Step := .prime .q [3,5,7,3,11,41,3]
private abbrev op244 : Step := .prime .q [3,13,7,3]
private abbrev op245 : Step := .prime .q [31,3,5,43,3]
private abbrev op246 : Step := .prime .q [13,3,7,37,3]
private abbrev op247 : Step := .prime .q [5,3,17,7,3,5,53,3]
private abbrev op248 : Step := .prime .q [5,3,7,11,3,5,47,3]
private abbrev op249 : Step := .prime .q [7,3,67]
private abbrev op250 : Step := .prime .q [3,11,5,3,19,13,3,5,17,3,7]
private abbrev op251 : Step := .prime .q [3,5,11,3,17]
private abbrev op252 : Step := .prime .q [61,3,7,5,3,11]
private abbrev op253 : Step := .prime .q [3,5,7,3,47,29,3,37,13,3,23,5,3,43]
private abbrev op254 : Step := .prime .q [7,3,19,5,3]
private abbrev op255 : Step := .prime .q [67,3,5,59,3,13]
private abbrev op256 : Step := .prime .q [5,3,13,17,3,5]
private abbrev op257 : Step := .prime .q [3,5,29,3]
private abbrev op258 : Step := .prime .q [3,11,47,3,7,5,3]
private abbrev op259 : Step := .prime .q [31,3,13]
private abbrev op260 : Step := .prime .q [3,61,5,3,37,11,3,5]
private abbrev op261 : Step := .prime .q [3,47,5,3,23,7,3,5,11,3,53,37,3]
private abbrev op262 : Step := .prime .q [13,3,5,11,3]
private abbrev op263 : Step := .prime .q [3,31,5,3]
private abbrev op264 : Step := .prime .q [89,3,5]
private abbrev op265 : Step := .prime .q [3,71,5,3]
private abbrev op266 : Step := .prime .q [3,7,11,3,41]
private abbrev op267 : Step := .prime .q [3,13,5,3,17,23,3,5]
private abbrev op268 : Step := .prime .q [13,3,7,5,3,29,59,3,5,7,3]
private abbrev op269 : Step := .prime .q [19,3,23,11,3]
private abbrev op270 : Step := .prime .q [3,5,17,3,11,67,3]
private abbrev op271 : Step := .prime .q [47,3,5,13,3,17]
private abbrev op272 : Step := .prime .q [3,7,73,3]
private abbrev op273 : Step := .prime .q [53,3,11,23,3,31,5,3,7,41,3,5,19,3]
private abbrev op274 : Step := .prime .q [3,11,5,3,61]
private abbrev op275 : Step := .prime .q [3,7,5,3,53,43,3,5,7,3]
private abbrev op276 : Step := .prime .q [5,3,11,17,3,5,23,3]
private abbrev op277 : Step := .prime .q [7,3,37,5,3]
private abbrev op278 : Step := .prime .q [11,3,7,29,3,23,5,3,31,7,3,5]
private abbrev op279 : Step := .prime .q [7,3,29,11,3,13,5,3,71,31,3,5,41,3,7]
private abbrev op280 : Step := .prime .q [3,17,13,3,43,5,3]
private abbrev op281 : Step := .prime .q [53,3,5,7,3,13]
private abbrev op282 : Step := .prime .q [7,3,59,5,3,17,11,3,5]
private abbrev op283 : Step := .prime .q [3,11,5,3,13,7,3,5,73,3,29,23,3,53]
private abbrev op284 : Step := .prime .q [3,7,19,3,13]
private abbrev op285 : Step := .prime .q [3,5,7,3,43,71,3]
private abbrev op286 : Step := .prime .q [5,3,19,23,3,5,61,3,31]
private abbrev op287 : Step := .prime .q [7,3,17,5,3]
private abbrev op288 : Step := .prime .q [13,3,5,19,3,11]
private abbrev op289 : Step := .prime .q [3,7,59,3,67,5,3,47,7,3,5,43,3]
private abbrev op290 : Step := .prime .q [53,3,13,5,3,7,17,3,5]
private abbrev op291 : Step := .prime .q [7,3,11,13,3,19,5,3]
private abbrev op292 : Step := .prime .q [5,3,73,11,3,5]
private abbrev op293 : Step := .prime .q [19,3,7,5,3]
private abbrev op294 : Step := .prime .q [3,5,23,3]
private abbrev op295 : Step := .prime .q [3,37,7,3]
private abbrev op296 : Step := .prime .q [5,3,37,7,3,5,23,3,41,11,3]
private abbrev op297 : Step := .prime .q [3,23,5,3,17,79,3,5]
private abbrev op298 : Step := .prime .q [3,37,19,3,43,13,3,11,5,3,7]
private abbrev op299 : Step := .prime .q [3,59,7,3,41,47,3,17,5,3]
private abbrev op300 : Step := .prime .q [3,5,11,3,7,23,3,29]
private abbrev op301 : Step := .prime .q [43,3,73,67,3,7,5,3,23,17,3,5,7,3]
private abbrev op302 : Step := .prime .q [3,47,5,3,13,31,3,5]
private abbrev op303 : Step := .prime .q [29,3,7,11,3,19,5,3]
private abbrev op304 : Step := .prime .q [3,37,5,3,7,19,3,5]
private abbrev op305 : Step := .prime .q [3,29,7,3,17,61,3]
private abbrev op306 : Step := .prime .q [23,3,11,5,3,17,43,3,5,29,3]
private abbrev op307 : Step := .prime .q [3,67,7,3,13,5,3]
private abbrev op308 : Step := .prime .q [3,43,37,3,7,61,3,17,5,3,13,7,3,5,29,3]
private abbrev op309 : Step := .prime .q [41,3,19,11,3,73,5,3,7,17,3,5,61,3,11,7,3]
private abbrev op310 : Step := .prime .q [3,11,17,3,67,5,3,7,97,3,5,13,3,73,7,3]
private abbrev op311 : Step := .prime .q [7,3,5,101,3,19,11,3,29,31,3,79,5,3,7]
private abbrev op312 : Step := .prime .q [3,17,31,3,7,5,3,11,19,3,5,7,3,79,61,3]
private abbrev op313 : Step := .prime .q [3,23,43,3,7,5,3,19,13,3,5,7,3,73,89,3]
private abbrev op314 : Step := .prime .q [3,13,7,3,19,5,3,17,61,3,5,79,3,11,13,3,7]
private abbrev op315 : Step := .prime .q [3,73,7,3,17,5,3,11,103,3,5,23,3,13]
private abbrev op316 : Step := .prime .q [11,3,79,5,3,67,43,3,5,47,3,11,73,3]
private def cell0 : Cell := cell 6 10 14 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213]
private def cell1 : Cell := cell 6 10 14 4 3 4 [45,46,47,48,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,145,146,147,148,149]
private def cell2 : Cell := cell 274 278 282 4 4 4 [65,66]
private def cell3 : Cell := cell 86 90 94 3 4 4 [62,63,65,66,67,68,69]
private def cell4 : Cell := cell 14 18 22 4 3 4 [52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99]
private def cell5 : Cell := cell 46 50 54 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80]
private def cell6 : Cell := cell 278 282 286 4 4 4 [65,66]
private def cell7 : Cell := cell 26 30 34 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94]
private def cell8 : Cell := cell 134 138 142 3 4 4 [63,65,66,67]
private def cell9 : Cell := cell 26 30 34 4 3 4 [57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83]
private def cell10 : Cell := cell 86 90 94 4 3 4 [62,63,65,66,67,68,69]
private def cell11 : Cell := cell 134 138 142 4 3 4 [63,65,66,67]
private def cell12 : Cell := cell 274 278 282 4 3 4 [65]
private def cell13 : Cell := cell 14 18 22 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,122]
private def cell14 : Cell := cell 314 318 322 4 4 4 [65,66]
private def cell15 : Cell := cell 10 14 18 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,145,146,147,148]
private def cell16 : Cell := cell 146 150 154 4 4 4 [65,66,67,68,69]
private def cell17 : Cell := cell 158 162 166 4 4 4 [65,66,67,68]
private def cell18 : Cell := cell 326 330 334 4 4 4 [65,66]
private def cell19 : Cell := cell 334 338 342 4 4 4 [65,66]
private def cell20 : Cell := cell 358 362 366 4 4 4 [65,66]
private def cell21 : Cell := cell 58 62 66 3 4 4 [60,61,62,63,65,66,67,68,69,70,71,72]
private def cell22 : Cell := cell 62 66 70 3 4 4 [61,62,63,65,66,67,68,69,70,71]
private def cell23 : Cell := cell 214 218 222 3 4 4 [63,65,66]
private def cell24 : Cell := cell 10 14 18 4 3 4 [50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113]
private def cell25 : Cell := cell 46 50 54 4 3 4 [60,61,62,63,65,66,67,68,69,70,71,72,73,74]
private def cell26 : Cell := cell 122 126 130 4 3 4 [63,65,66,67,68]
private def cell27 : Cell := cell 278 282 286 4 3 4 [65]
private def cell28 : Cell := cell 22 26 30 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99]
private def cell29 : Cell := cell 34 38 42 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87]
private def cell30 : Cell := cell 194 198 202 4 4 4 [65,66,67]
private def cell31 : Cell := cell 346 350 354 4 4 4 [65,66]
private def cell32 : Cell := cell 362 366 370 4 4 4 [65,66]
private def cell33 : Cell := cell 398 402 406 4 4 4 [65]

def states0 : List Cell := initial

private def steps1 : List Step := [op44,op3,window [(7,7)],op2,op3,op2,op3,op2,op4,op3,op5,window [(44,47)],op44,op2,op1,window [(59,59)],quadratics [[1760627418,3459992477]],op3,window [(49,96)],op1,op1,op1,op1,op9,op1,op1,quadratics [[2558770888765,5028563769711]],op2,window [(32,42)],op1,op3,op2,window [(32,36)],op4,window [(25,27)],op9,op3,op5,op2,op3,op2,op7,op4,window [(103,107)],op1,quadratics [[17395416530446,34297867927206]],op3,window [(86,89)],op5,op2,op48,op70,op3,op2,op3,window [(24,27)],op23,op2,op4,window [(27,29)],op9,op1,op6,op3,window [(150,186)],op1,op9,op5,op2,window [(74,79)],op3,window [(159,177)],op1,op68,op2,window [(58,61)],op1,op7,window [(53,54)],op4,op3,op5,window [(72,73)],op2,op3,op8,op2,op4,op13,op2,op3,op1,window [(2864,2864)],window [(3983,4014)],op1,op2,op1,window [(1866,1866)],window [(2265,2275)],op3,op1,window [(1125,1125)],window [(1248,1251)],op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,window [(228,230)],op3,op19,op3,window [(203,204)],op2,window [(201,202)],op44,op2,op3,window [(102,170),(23,26)],op1,op1,op1,op1,op1,op1,op1,op1,quadratics [[50503649610,94998826533]],op23,op2,op1,window [(153,153)],window [(266,289)],op1,op4,window [(69,81),(43,48)],op1,op9,op1,op9,op3,window [(44,47)],op9,op5,op2,op3,op2,op7,op4,op3,op5,op2,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3]
def states1 : List Cell := [cell 23 482 486 3 4 4 [54],cell 26 30 34 3 4 4 [56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block1 : Covers states0 states1 :=
  Covers.ofReplay (code := steps1) (by rfl)

private def steps2 : List Step := [op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op1,window [(31811,31811)],window [(36647,36669)],op2,op4,op1,window [(12542,12542)],window [(13196,13198)],op54,op3,op55,op5,window [(4574,4647)],op1,op1,op1,op1,op42,op14,op4,window [(3443,3480)],op1,op1,op1,op3,op5,op40,window [(3000,3027)],op1,op1,op1,op33,window [(2757,2779)],op4,op3,window [(2520,2538)],op1,op1,op5,window [(2486,2503)],op15,op2,window [(2300,2315)],op3,op58,op12,op3,op2,op11,window [(1923,1932)],op1,op6,op1,op4,op3,window [(1824,1832)],op59,window [(1809,1817)],op1,op2,window [(1725,1732)],op39,op7,op45,window [(1663,1669)],op1,op1,op6,op51,op57,op43,window [(1527,1532)],op13,window [(1483,1487)],op1,op6,op24,op18,window [(1427,1431)],op1,quadratics [[570631315562736680933,1140065018262307659434]],op1,op2,op16,window [(1390,1394)],op5,op2,window [(1344,1347)],op52,op2,window [(1308,1311)],op60,op50,op61,op3,op53,op3,op2,op3,window [(1169,1171)],op10,window [(1165,1167)],op63,window [(1146,1148)],op2,window [(1121,1122)],op3,op2,op64,window [(1104,1105)],op2,window [(1082,1083)],op3,op2,op65,window [(1067,1068)],op2,op56,window [(1034,1036)],op47,op13,op2,window [(1003,1004)],op27,op14,window [(991,993)],op66,op2,op48,op70,op3,op2,window [(23,25)],op4,op3,op5,op2,op3,op1,window [(706,706)],window [(1219,1264)],op1,op1,op2,op1,window [(405,405)],window [(519,526)],op7,op4,op3]
def states2 : List Cell := [cell 27 119 122 3 4 4 [58],cell 27 122 126 3 4 4 [58],cell 34 38 42 3 4 4 [58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block2 : Covers states1 states2 :=
  Covers.ofReplay (code := steps2) (by rfl)

private def steps3 : List Step := [window [(118,123)],op5,op2,op3,window [(89,91)],op1,quadratics [[284506649303787,559649595769175]],op8,op44,op2,op4,op1,window [(1286,1286),(40,40)],window [(43,44)],op6,op1,op3,op5,op1,window [(397,397)],window [(678,711)],op1,op1,op1,op2,window [(137,153),(64,67)],op1,op23,op3,window [(102,109)],op1,op2,op7,op4,op3,op5,op1,window [(1989,1989)],op1,window [(4273,4273)],window [(4441,4442)],op2,window [(525,598)],op1,op1,op1,op1,op1,op1,op1,op3,window [(369,399)],op1,op1,op1,op1,op8,op2,op4,op13,op2,window [(157,160)],op1,quadratics [[5174531665418780,10251551028396996]],op3,window [(147,150)],op1,op2,window [(143,146)],op3,window [(136,138)],op2,window [(133,135)],op28,window [(128,129)],op2,op1,window [(6321,6321)],op1,window [(10396,10396)],window [(10503,10503)],op7,op3,op1,window [(1389,1389)],window [(1500,1501)],op25,op3,op5,op8,op2,window [(537,548)],op14,window [(498,507)],op23,op4,op3,window [(416,421)],op1,op19,window [(406,411)],op3,op2,op3,op34,op32,window [(308,311)],op2,op3,window [(280,281)],op2,op4,op3,window [(263,265)],op17,window [(261,262)],op48,op70,op4,op3,op5,op2,window [(104,113)],op1,op3,op2,op7,window [(66,69)],op4,op3,op5,window [(328,361)],op39,op1,op2,window [(224,237)],op9,op1,op1,op1,op3,op8,window [(177,184)],op1,op1,op2,window [(150,154)],op1,op4,window [(138,141)],op1,op13,window [(124,126)],op23,op2,window [(112,113)],op1,op6,op3,op2,window [(105,106)],op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5]
def states3 : List Cell := [cell 39 554 558 3 4 4 [58],cell 46 50 54 3 4 4 [59,60,61,62,63,65,66,67,68,69,70,71,72,73,74],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block3 : Covers states2 states3 :=
  Covers.ofReplay (code := steps3) (by rfl)

private def steps4 : List Step := [op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,window [(3120,3150)],op129,op68,op5,op40,op33,window [(2672,2693)],op1,op1,op4,op3,op5,op15,window [(2325,2340)],op2,window [(2241,2255)],op1,op3,window [(2190,2202)],op58,window [(2165,2177)],op12,op3,window [(1934,1943)],op2,op11,window [(1881,1890)],op4,window [(1833,1840)],op3,op59,window [(1773,1780)],op2,window [(1692,1698)],op1,op7,window [(1667,1673)],op1,op45,window [(1632,1638)],op51,op57,op43,window [(1501,1505)],op13,window [(1458,1462)],op24,window [(1426,1430)],op1,op18,op2,window [(1382,1386)],op16,op5,window [(1342,1346)],op2,op52,op2,op60,window [(1278,1280)],op1,op50,op61,window [(1217,1219)],op3,window [(1190,1192)],op53,op3,op2,window [(1161,1163)],op3,op10,op63,op2,op3,op2,window [(1097,1098)],op64,window [(1090,1092)],op2,window [(1069,1070)],op1,quadratics [[1959633006829140321728,3913777353820433229171]],op3,window [(1063,1064)],op1,quadratics [[1973332347057901690678,3941106518599367001496]],op2,op65,op2,window [(1027,1029)],op56,op47,op13,op2,window [(991,992)],op27,op14,op66,op84,op95,op3,window [(31,31)],op1,op6,op5,window [(50,53)],op1,op6,op2,op1,window [(1270,1270)],op1,window [(17532,17532)],op1,window [(56880,56880)],op1,window [(58659,58659)],window [(58758,58760)],op3,op2,op7,window [(163,177)],op1,quadratics [[562189124619694,1114198885742478]],op9,op1,op1,op4,op3,op5,window [(92,95)],op2,window [(251,266)],op1,quadratics [[5458502127958453,10852481340025795]],op1,op3,op8,window [(193,201),(75,75)],op1,quadratics [[4569755274303051,9069348516783029]],op1,op2,window [(162,166)],op1]
def states4 : List Cell := [cell 47 166 170 3 4 4 [59,60,61],cell21,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block4 : Covers states3 states4 :=
  Covers.ofReplay (code := steps4) (by rfl)

private def steps5 : List Step := [op4,op13,op2,op1,window [(7025,7025)],op1,window [(27733,27733)],window [(29528,29538)],op1,op3,window [(113,114)],op1,quadratics [[5824379917585041,11496912263300764]],op2,op1,window [(1379,1379)],window [(1586,1590)],op3,op2,op28,window [(640,675)],op1,op1,op9,op2,op7,op3,window [(325,330)],op25,window [(314,319)],op9,op3,window [(273,277)],op1,op6,op5,window [(267,270)],op8,op2,window [(236,239)],op14,op4,window [(218,220)],op3,window [(209,211)],op19,window [(207,208)],op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op1,window [(22987,22987)],window [(24946,24954)],op1,op42,op1,window [(15706,15706)],window [(16577,16580)],op14,op1,window [(10382,10382)],window [(10742,10743)],op4,op3,op1,window [(7463,7463)],window [(7640,7640)],op5,op1,window [(7137,7137)],window [(7297,7298)],op6,op1,op40,op33,op1,window [(5330,5330)],window [(5414,5414)],op4,window [(4884,4953)],op1,op1,op1,op3,window [(4513,4571)],op1,op1,op1,op5,window [(4403,4458)],op1,op15,window [(4107,4153)],op1,op1,op1,op2,op3,op58,window [(3633,3668)],op12,window [(3269,3296)],op1,op3,window [(3026,3048)],op2,op11,op4,op3,window [(2681,2698)],op1,op1,op1,op59,window [(2649,2665)],op1,op2,op7,window [(2420,2433)],op9,op45,window [(2347,2359)],op1,op1,op51,op57,window [(2157,2167)],op43,window [(2085,2094)],op1,op1,op13,op24,op18,window [(1903,1909)],op2,window [(1863,1870)]]
def states5 : List Cell := [cell 47 1486 1490 3 4 4 [59],cell21,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block5 : Covers states4 states5 :=
  Covers.ofReplay (code := steps5) (by rfl)

private def steps6 : List Step := [op16,window [(1839,1845)],op5,op2,op52,op2,window [(1697,1702)],op60,window [(1678,1683)],op50,window [(1616,1620)],op61,window [(1575,1579)],op3,window [(1530,1534)],op1,op53,window [(1523,1527)],op3,window [(1489,1493)],op2,window [(1483,1486)],op1,quadratics [[4281519618253412310493,8554390753893769394162]],op3,window [(1470,1473)],op1,op10,window [(1464,1467)],op63,op2,window [(1395,1397)],op3,op2,op64,window [(1369,1371)],op2,window [(1335,1337)],op3,op2,op65,op2,op56,window [(1263,1265)],op47,window [(1248,1250)],op1,op13,op2,op27,window [(1210,1212)],op14,op66,window [(1191,1192)],op2,op7,window [(1164,1165)],op11,window [(1155,1157)],op67,window [(1147,1148)],op5,op71,window [(1129,1130)],op1,quadratics [[5348743197893274936760,10683299642602776832060]],op2,window [(1114,1115)],op4,window [(1109,1110)],op3,op17,op3,op24,op10,window [(1079,1080)],op3,window [(1069,1070)],op12,op44,op5,window [(37,39)],op1,quadratics [[9451127361747,18176461179393]],op2,op3,op2,op7,window [(183,200)],op9,op1,op1,op4,window [(129,135)],op1,op3,op5,window [(99,101)],op1,op6,op2,op3,window [(81,82)],op9,op8,window [(78,80)],op1,op6,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5]
def states6 : List Cell := [cell 59 1154 1158 3 4 4 [60],cell22,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block6 : Covers states5 states6 :=
  Covers.ofReplay (code := steps6) (by rfl)

private def steps7 : List Step := [op40,op33,op4,op3,op5,op15,op2,op1,window [(201255,201255)],op1,window [(433352,433352)],window [(434989,434990)],op3,op1,window [(64545,64545)],window [(77723,77774)],op1,op1,op58,op1,window [(48299,48299)],window [(55265,55291)],op1,op6,op12,op1,window [(19500,19500)],window [(20504,20508)],op3,op2,op11,op4,op3,op1,window [(8452,8452)],window [(8620,8620)],op59,op1,window [(8138,8138)],window [(8292,8293)],op2,op7,op1,window [(6310,6310)],window [(6398,6398)],op45,op51,window [(5311,5371)],op1,op1,op57,window [(4788,4835)],op1,op1,op1,op43,op13,window [(4091,4124)],op1,op24,window [(3851,3879)],op1,quadratics [[27901114704439820353608,55780512249525287839786]],op18,op2,op16,window [(3458,3480)],op1,op5,window [(3295,3314)],op1,op2,window [(3185,3202)],op1,op1,op52,window [(3116,3133)],op23,op2,op60,window [(2930,2945)],op50,op61,window [(2631,2642)],op1,op3,op53,window [(2489,2499)],op3,window [(2400,2409)],op39,op2,op3,op10,window [(2334,2342)],op1,op1,op63,window [(2259,2266)],op2,op3,op2,window [(2126,2132)],op1,op64,window [(2102,2108)],op2,window [(2023,2029)],op9,op1,op6,op3,window [(2002,2008)],op2,window [(1992,1997)],op1,op65,op2,window [(1880,1885)],op56,op47,window [(1831,1835)],op1,quadratics [[16124007386467406471225,32221627778230567299336]],op13,window [(1792,1796)],op2,window [(1763,1767)],op27,op14,op66,window [(1709,1713)],op1,quadratics [[16246414960124043818496,32464346478280950144803]],op2,op7,op11,window [(1637,1640)],op1,quadratics [[16467288257744685622132,32904437345237252106320]],op67,op5,window [(1600,1602)],op1,op71,op2,window [(1555,1557)],op4,window [(1546,1548)],op3,window [(1532,1534)],op17,window [(1527,1530)],op3,op24,op10,op3,window [(1469,1471)],op1,op6,op12,op3,window [(1446,1448)],op1,op18,window [(1442,1444)],op73,window [(1431,1433)],op2,op3,op2,window [(1391,1392)],op7,op4,window [(1375,1376)],op20,op21,window [(1354,1355)],op8,op75,window [(1336,1338)],op3,window [(1307,1308)],op1,quadratics [[20233298658593366704051,40420228152776600692235]],op76,window [(1304,1306)],op16,op19,op7,op41,op46]
def states7 : List Cell := [cell 59 2402 2406 3 4 4 [60],cell22,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block7 : Covers states6 states7 :=
  Covers.ofReplay (code := steps7) (by rfl)

private def steps8 : List Step := [op80,window [(1248,1249)],op2,window [(1235,1236)],op27,op4,op108,op130,op2,op3,op2,window [(57,60)],op1,op6,op7,window [(303,353),(52,53)],op1,op1,op1,op39,op1,op1,op1,op6,op1,op6,op4,window [(179,192)],op9,op3,op5,window [(126,130)],op1,op2,op3,window [(98,100)],op8,window [(95,96)],op2,window [(86,88)],op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,window [(841,874)],op1,op1,op1,op1,op62,op8,op2,window [(599,613)],op1,op6,op14,window [(551,563)],op39,op1,op1,op6,op4,op3,window [(453,459)],op19,window [(440,447)],op3,window [(391,395)],op2,window [(383,387)],op23,op3,op34,window [(362,365)],op32,window [(328,331)],op1,op6,op2,window [(303,305)],op3,op2,window [(293,294)],op1,quadratics [[1839936476768543253,3661166080362215826]],op4,window [(286,288)],op3,op17,op11,window [(263,264)],op48,op70,op3,op2,op7,op4,op3,op5,op2,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,window [(571,601)],op1,quadratics [[507580544846799129,1012508106258500532]],op1,op1,op1,op1,op6,op1,op28,op2,op7,window [(307,313)],op1,quadratics [[307961145023488050,612934254748319120]],op1,op3,window [(279,283)],op1,op25,window [(271,275)],op3,window [(240,243)],op5,window [(235,237)],op8,op2,window [(211,213)],op1,quadratics [[350756418503424934,696573977728955202]],op14,window [(205,206)],op4,window [(196,198)],op3,window [(189,190)],op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35]
def states8 : List Cell := [cell 75 779 782 3 4 4 [61],cell 75 794 798 3 4 4 [61],cell 82 86 90 3 4 4 [61,62,63,65,66,67,68,69,70],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block8 : Covers states7 states8 :=
  Covers.ofReplay (code := steps8) (by rfl)

private def steps9 : List Step := [op1,window [(9719,9719)],quadratics [[23698094543697189614492,47388892133641386644243]],window [(10386,10389)],op2,op38,op10,op1,window [(4392,4392)],window [(4510,4511)],op3,window [(3501,3572)],op1,op1,op1,op1,op12,window [(3368,3434)],op1,op1,op1,.composite .r 43,op1,op1,op6,op1,op3,window [(2844,2888)],op1,op1,op1,op21,window [(2760,2801)],op1,op1,op1,op6,op2,op4,op20,window [(2252,2277)],op1,op1,op2,op3,op2,window [(1957,1975)],op1,op37,window [(1889,1905)],op1,op31,op2,op49,op2,op4,op54,op3,op55,window [(1320,1326)],op1,op5,op42,window [(1189,1194)],op1,op14,window [(1144,1149)],op4,window [(1120,1124)],op3,window [(1097,1101)],op1,quadratics [[1386557715559388480388,2769330919156484335050]],op5,window [(1090,1093)],op40,op33,window [(1036,1039)],op1,op6,op4,window [(1018,1021)],op3,op5,op15,op2,window [(964,966)],op3,window [(954,957)],op58,window [(950,952)],op12,op3,op2,op11,window [(891,892)],op4,window [(879,881)],op3,window [(869,871)],op62,op59,window [(865,867)],op2,window [(846,847)],op7,op45,window [(830,832)],op51,window [(819,820)],op57,window [(805,807)],op43,op13,op24,window [(774,775)],op18,window [(767,768)],op2,op16,op44,op2,op7,window [(52,53)],op1,op6,op4,op3,op5,op2,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3]
def states9 : List Cell := [cell 83 842 846 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block9 : Covers states8 states9 :=
  Covers.ofReplay (code := steps9) (by rfl)

private def steps10 : List Step := [op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24,op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105,op5,op24,op8]
def states10 : List Cell := [cell 83 3518 3522 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block10 : Covers states9 states10 :=
  Covers.ofReplay (code := steps10) (by rfl)

private def steps11 : List Step := [op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op10,op117,op11,op27,op118,op3,op119,op3,op120,op4,op13,op18,op2,op3,op2,op16,op5,op82,op3,op103,op121,op122,op4,op131,op3,op2,op3,op10,op91,op3,op142,op3,op5,op2,op3,op42,op79,op143,op144,op2,op109,op16,op145,op3,op2,op45,op146,op3,op2,op147,op5,op93,op2,op123,op3,op148,op4,op3,op5,op2,op14,op149,op5,op2,op3,op8,op2,op4,op150,op33,op132,op28,op2,op7,op151,op110,op8,op2,op152,op153,op12,op154,op2,op4,op3,op5,op155,op156,op3,op157,op13,op2,op158,op159,op22,op3,op2,op79,op5,op8,op2,op3,op2,op4,op94,op2,op3,op18,op10,op3,op12,op160,op2,op161,op162,op37,op3,op5,op2,op3,op163,op164,op2,op69,op16,op5,op2,op165,op133,op40,op14,op4,op124,op166,op167,op168,op2,op11,op4,op3,op169,op3,op90,op170,op2,op29,op2,op171,op172,op5,op173,op2,op4,op174,op25,op3,op175,op176,op2,op3,op177,op5,op2,op178,op4,op31,op2,op56,op179,op3,op2,op3,op180,op181,op3,op5,op8]
def states11 : List Cell := [cell 83 6626 6630 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block11 : Covers states10 states11 :=
  Covers.ofReplay (code := steps11) (by rfl)

private def steps12 : List Step := [op74,op2,op4,op3,op188,op2,op134,op3,op12,op3,op189,op3,op190,op7,op191,op192,op13,op2,op3,op2,op3,op193,op52,op194,op5,op50,op3,op2,op4,op3,op5,op195,op3,op135,op12,op3,op196,op197,op83,op2,op7,op125,op5,op18,op198,op182,op3,op2,op199,op5,op2,op136,op200,op201,op8,op202,op203,op137,op3,op10,op204,op2,op41,op205,op3,op82,op206,op2,op3,op26,op207,op2,op138,op208,op2,op7,op3,op2,op4,op3,op209,op2,op210,op211,op212,op3,op2,op33,op4,op3,op5,op213,op3,op5,op214,op4,op183,op3,op24,op78,op215,op3,op2,op4,op223,op2,op3,op224,op230,op12,op11,op3,op139,op3,op53,op3,op231,op4,op3,op51,op3,op40,op4,op13,op232,op233,op3,op140,op30,op8,op225,op234,op27,op235,op91,op3,op236,op5,op2,op237,op7,op238,op3,op216,op184,op15,op2,op3,op2,op239,op3,op240,op5,op241,op45,op5,op217,op242,op243,op3,op2,op4,op3,op5,op111,op244,op4,op245,op246,op247,op3,op93,op2,op248,op249,op250,op2,op3,op2,op4,op3,op251,op2,op252,op253,op90,op11,op254,op255,op8,op126,op218]
def states12 : List Cell := [cell 83 9862 9866 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block12 : Covers states11 states12 :=
  Covers.ofReplay (code := steps12) (by rfl)

private def steps13 : List Step := [op3,op2,op11,op16,op5,op22,op3,op2,op256,op8,op21,op2,op4,op3,op257,op3,op258,op226,op259,op260,op2,op14,op37,op3,op5,op21,op8,op261,op33,op185,op2,op227,op265,op127,op266,op267,op2,op3,op2,op268,op269,op4,op3,op270,op7,op4,op271,op272,op186,op2,op273,op7,op69,op4,op20,op8,op2,op3,op274,op5,op2,op3,op15,op275,op14,op3,op2,op276,op3,op2,op277,op3,op5,op2,op278,op228,op21,op2,op16,op128,op279,op280,op3,op5,op2,op3,op2,op3,op10,op281,op18,op2,.prime .q [5,3,41],op17,op41,op282,op2,op3,op8,op283,op2,op16,op19,op7,op72,op46,op5,op284,op2,op4,op3,op5,op2,op11,op3,op10,op3,op285,op69,op286,op2,op287,op288,op289,op219,op290,op2,op291,op94,op8,op2,op27,op292,op15,op111,op10,op3,op12,.prime .q [17,3,31,41,3],op187,op19,op3,.prime .q [3,17,7,3],op46,.prime .q [3,5,47,3,61],.prime .q [3,7,31,3],op296,op3,op2,op16,op5,op2,op52,op297,op50,op11,op4,op3,op5,.prime .q [3,11,61,3],op293,op3,op12,op220,.prime .q [71,3],op4,op31,op24,op22,op4,op3,op5,op83,op8,op47,op13,op298,op5,op299,op3,op300,op2,op46,op17,op301,.prime .q [11,3,61],op302,op2,op3,.prime .q [3,79,7,3],op4,op3]
def states13 : List Cell := [cell 83 13142 13146 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block13 : Covers states12 states13 :=
  Covers.ofReplay (code := steps13) (by rfl)

private def steps14 : List Step := [op5,op2,op303,op13,.prime .q [3,11,17,3,13],op304,op305,op4,op3,.prime .q [3,5,59,3,7],op18,op139,op3,op128,op3,op21,op10,.prime .q [11,3,5,7,3,53],op2,op306,op3,op307,op3,op19,op3,op50,.prime .q [5,3,11,7,3,5,17,3,19],op2,op3,op2,op16,.prime .q [3,5,41,3,13,7,3],op33,op4,op3,op229,.prime .q [3,71,83,3,61,5,3],.prime .q [67,3,5],op2,op219,.prime .q [11,3,7,5,3,13,29,3,5,7,3,11,53,3],op3,op126,op3,op5,op2,op33,op7,op187,op5,op2,.prime .q [47,3,7,43,3],op4,op13,.prime .q [3,79,13,3,31],op2,op28,.prime .q [3,23,7,3,37],op25,.prime .q [73,3,5,19,3,7,41,3,47,31,3],op4,op262,op69,op3,.prime .q [3,7,5,3,11,37,3,5,7,3],.prime .q [23,3,17],.prime .q [3,13,5,3,67,71,3,5],.prime .q [3,43,11,3],op7,.prime .q [5,3,23,19,3,5],op2,op3,op8,op263,op13,op15,op2,op11,.prime .q [5,3,7,53,3,5,13,3,11,7,3,19,29,3],.prime .q [5,3,37,23,3,5],op216,op3,.prime .q [3,71,5,3,13],op51,op3,.prime .q [3,11,41,3,7,5,3],op3,.prime .q [3,5,7,3,17,37,3,53],.prime .q [3,73,5,3,47,11,3,5,83,3,19],.prime .q [3,13,7,3,11,5,3,31],op5,.prime .q [3,41,13,3,7,17,3],.prime .q [5,3,43,7,3,5,11,3],op41,op3,.prime .q [3,17,5,3,7,31,3,5],op2,op7,op3,.prime .q [3,59,5,3],op31,op40,.prime .q [73,3],op4,op35,op2,op33,op3,op10,op3,.prime .q [3,5,7,3,67],op2,op11,op4,op3,.prime .q [3,5,71,3,11],op2,.prime .q [7,3,23,5,3,19],.prime .q [3,5,29,3,13,17,3,7],op2,op4,.prime .q [7,3,5,13,3,47,79,3,11],op2,op16,op5,op2,.prime .q [7,3,43],op2,.prime .q [5,3,13,11,3,5],op8,op2,.prime .q [59,3,11,5,3,71],.prime .q [3,5,61,3,23],op2,op3,.prime .q [3,7,5,3,17,19,3,5,7,3,31,43,3,13],op2,.prime .q [5,3,11,29,3,5,37,3,73,13,3],op7,op4,.prime .q [41,3,5,17,3],.prime .q [11,3,7,47,3],.prime .q [5,3,29,7,3,5],op24,op2,op3,op2,.prime .q [5,3,7,13,3,5,53,3],op7,.prime .q [11,3,41,5,3],op264,op8,op2,.prime .q [17,3,13,5,3],op3,.prime .q [3,5,73,3,19],.prime .q [3,31,13,3,7,5,3,79,23,3,5,7,3,61],.prime .q [3,11,19,3,53,5,3],op3,op5,.prime .q [3,13,71,3,23,7,3,29,5,3],.prime .q [11,3,5,13,3,83],op8,op25,.prime .q [7,3,5,41,3],op220,op3,op2,op16,op19,op7,op27,.prime .q [5,3,11,47,3,5,79,3,7,17,3],.prime .q [29,3,31,5,3,41],op5,op2,op138,.prime .q [3,7,5,3,19],.prime .q [3,5,7,3,59,13,3,29],op140,op3,op53,op3,op2,op7,.prime .q [5,3,73,37,3,5,23,3,11],op8,op2,.prime .q [5,3,17,7,3,5],op2,op3,op2]
def states14 : List Cell := [cell 83 16594 16598 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block14 : Covers states13 states14 :=
  Covers.ofReplay (code := steps14) (by rfl)

private def steps15 : List Step := [.prime .q [43,3,19,5,3,7],op5,.prime .q [3,53,7,3,11],.prime .q [3,13,5,3,31,19,3,5,17,3,7],.prime .q [3,61,13,3],op4,op20,.prime .q [3,17,83,3],op3,.prime .q [3,7,5,3,37,31,3,5,7,3,13,47,3,19],op2,op4,op3,.prime .q [3,5,11,3,23],op2,.prime .q [7,3,79,5,3,11],op5,op308,.prime .q [11,3,47,67,3],op16,op5,op42,op3,op2,.prime .q [5,3,83,17,3,5,43,3,7],.prime .q [3,13,11,3],op67,.prime .q [3,5,31,3,11,13,3],op3,op10,.prime .q [79,3,5,7,3,37],op2,op3,.prime .q [3,89,5,3,53],op5,.prime .q [3,41,17,3,11,7,3],op4,op31,op2,op57,op2,op4,op13,op74,op83,op78,op5,op2,op7,op14,op125,.prime .q [3,5,11,3,7,31,3,67],op2,.prime .q [5,3,11,59,3,5,19,3,13],op2,.prime .q [23,3,7,5,3],op3,op12,op11,op3,.prime .q [3,37,5,3],.prime .q [53,3,5,17,3],op3,op2,.prime .q [7,3,19,5,3,13,83,3,5],op24,.prime .q [3,7,11,3,29,5,3,59,7,3,5,37,3,11],.prime .q [3,79],op2,op16,op294,.prime .q [7,3,13,17,3],op4,op3,.prime .q [3,5,47,3,7,13,3,11,89,3,17,5,3],op3,op5,op2,op3,.prime .q [3,71,29,3,7,5,3],op91,op3,.prime .q [3,83],op25,op31,.prime .q [3,47,43,3,29,7,3,31,5,3,61],.prime .q [3,5,11,3,19],op8,.prime .q [3,13,5,3,11,7,3,5],op83,op2,.prime .q [13,3,41,5,3,7],op5,op2,.prime .q [7,3,89,53,3],.prime .q [5,3,67],op5,.prime .q [3,7,29,3,17],op2,op4,.prime .q [61,3,5,13,3],op27,op123,op3,.prime .q [3,5,7,3,11,19,3],.prime .q [47,3,59,5,3,13,73,3,5],op2,op3,op295,.prime .q [5,3,17,71,3,5,41,3],.prime .q [67,3,7],op2,op186,op2,op3,op15,.prime .q [3,47,5,3,7,11,3,5,17,3],op7,.prime .q [83,3,11,5,3,41],op5,op8,.prime .q [3,23,97,3],op4,op3,op19,op3,op2,op3,.prime .q [3,7,5,3,11,13,3,5,7,3],op3,op2,op69,op4,.prime .q [19,3,5,53,3],op11,.prime .q [7,3,13,5,3,37],op90,.prime .q [89,3,7,13,3],op4,op13,op2,op309,.prime .q [43,3,53,5,3,29],op229,op111,op2,op4,op3,.prime .q [3,5,23,3,31],op18,op81,.prime .q [3,5,7,3,19,17,3],op3,op43,op20,.prime .q [3,89,31,3,17,7,3,11,5,3],op3,.prime .q [3,5,71,3,37],op8,op2,op4,.prime .q [7,3,5,11,3,43,13,3],op3,.prime .q [3,29,5,3,7],op5,op2,.prime .q [7,3,97,41,3],op79,op5,.prime .q [3,7,11,3,31],op2,op4,.prime .q [13,3,5,43,3],op220,op3,.prime .q [3,7,5,3,71],.prime .q [3,5,7,3,41],op2,.prime .q [11,3,13,5,3,19],op5,.prime .q [3,11,23,3,47,7,3],op4,op3,op53,.prime .q [61,3,7],.prime .q [3,37,5,3,23,7,3,5],op15,op310,op3,.prime .q [3,17,5,3,43,11,3,5,37,3,7,79,3],op3,.prime .q [3,11,5,3,13,19,3,5,89,3]]
def states15 : List Cell := [cell 83 20122 20126 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block15 : Covers states14 states15 :=
  Covers.ofReplay (code := steps15) (by rfl)

private def steps16 : List Step := [op41,op3,op10,.prime .q [17,3,5,7,3],op3,op83,op2,op46,.prime .q [3,5,67,3,29,53,3,13,7,3],op4,op3,.prime .q [3,5,73,3],op56,op2,op4,op13,op2,.prime .q [17,3,61,23,3],.prime .q [5,3,7,101,3,5,59,3],.prime .q [7,3,17,11,3],.prime .q [5,3,53,13,3,5,29,3,7],op2,op72,op4,.prime .q [31,3,5],op2,op3,.prime .q [3,43,19,3,7,5,3],.prime .q [41,3,5,7,3],op3,.prime .q [3,11,13,3],op79,op294,op3,op2,op7,.prime .q [5,3,79,11,3,5],.prime .q [3,13,43,3,7],.prime .q [3,11,5,3,97,7,3,5,13,3],.prime .q [19,3,37],.prime .q [3,101,5,3,7,29,3,5,11,3,17,7,3],op3,op2,.prime .q [5,3,11,53,3,5,31,3,7],op2,op3,op2,.prime .q [5,3,19,37,3,5],.prime .q [3,47,11,3],op134,op3,.prime .q [3,5,7,3,23],.prime .q [3,13,67,3,17,5,3],op3,.prime .q [3,5,41,3,83,13,3,53,7,3,61,5,3],.prime .q [59,3,5],.prime .q [3,11,97,3,7,71,3,19,5,3],op13,op2,op27,.prime .q [103,3],op185,op2,op136,.prime .q [3,29,5,3,23],op5,op8,op2,.prime .q [47,3,13,5,3,59,11,3,5],op2,.prime .q [17,3,19,13,3,7,5,3],op3,.prime .q [3,5,7,3,71],op24,op2,op4,.prime .q [23,3,5,11,3,13],.prime .q [3,31,7,3,47,5,3,11],op17,.prime .q [41,3,7],op1,window [(5022131,5022131)],window [(5248930,5248974)],op1,op1,op140,op311,op1,window [(2827390,2827390)],window [(2897643,2897657)],op5,op1,window [(1594398,1594398)],window [(1616367,1616371)],op295,op33,op1,window [(1310020,1310020)],window [(1324770,1324773)],op4,op3,op1,window [(1155805,1155805)],window [(1167246,1167249)],op5,.prime .q [3,7,83,3,73,11,3],op4,op1,window [(936133,936133)],window [(943591,943592)],op3,.prime .q [3,5,17,3,11],op15,op1,window [(808583,808583)],window [(814121,814122)],.prime .q [3,7,5,3,61,67,3,5,7,3,17,13,3],op1,window [(776903,776903)],window [(782008,782009)],op6,op1,op3,op263,.prime .q [47,3,5],op1,window [(616538,616538)],window [(619725,619726)],.prime .q [3,97,19,3,11,7,3],op1,window [(592197,592197)],window [(595133,595133)],op4,.prime .q [79,3,5],op93,op26,op1,window [(503164,503164)],window [(505268,505268)],.prime .q [5,3,101,7,3,5,23,3,103,73,3],.prime .q [41,3,11,5,3,7,61,3,5],op82,op1,window [(411189,411189)],window [(412579,412580)],op3,op1,window [(397801,397801)],window [(399100,399100)],op47,op3,op1,window [(382872,382872)],window [(384072,384072)],.prime .q [3,5,11,3,7],op1,window [(380495,380495)],window [(381680,381680)],op2,op1,window [(366847,366847)],window [(367946,367947)],op14,op1,window [(362519,362519)],window [(363592,363592)],.prime .q [5,3,11,17,3,5,29,3,41],op2,op3,op1,window [(333133,333133)],window [(334033,334033)],.prime .q [3,7,5,3,31],.prime .q [3,5,7,3,13,11,3,71],op103,op3,op17,op1,window [(297944,297944)],window [(298658,298659)],op3,op2,.prime .q [7,3,53,5,3,67,19,3,5],.prime .q [3,23,17,3,7,11,3],op1,window [(274399,274399)],window [(275001,275001)],.prime .q [5,3,13,7,3,5,103,3,11,47,3,17],op2,op16,op1,window [(249399,249399)]]
def states16 : List Cell := [cell 83 22487 22490 3 6 4 [61],cell 83 22502 22506 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block16 : Covers states15 states16 :=
  Covers.ofReplay (code := steps16) (by rfl)

private def steps17 : List Step := [window [(249892,249892)],op5,op2,.prime .q [7,3,19,59,3],op4,op127,.prime .q [3,7,23,3,11],.prime .q [3,89,5,3,43],op5,op2,op1,window [(217814,217814)],window [(218185,218185)],.prime .q [13,3,47],.prime .q [3,7,5,3,17,11,3,5,7,3],op3,op1,window [(205944,205944)],window [(206274,206274)],.prime .q [3,41,37,3,11,5,3],op1,window [(205288,205288)],window [(205616,205616)],.prime .q [83,3,5,31,3,19],op1,window [(200195,200195)],window [(200505,200505)],.prime .q [3,59,7,3],op1,window [(195952,195952)],window [(196249,196249)],op4,op1,window [(193036,193036)],window [(193324,193324)],op262,.prime .q [101,3,7,19,3],op184,op24,op1,window [(181226,181226)],window [(181478,181478)],op2,op1,window [(179733,179733)],window [(179980,179980)],.prime .q [107,3,13,5,3,7,73,3,5],op1,window [(178752,178752)],window [(178997,178997)],op2,.prime .q [7,3,23,13,3],op1,window [(173098,173098)],window [(173326,173326)],op4,op3,op5,op1,window [(168670,168670)],window [(168885,168885)],op8,op1,window [(167388,167388)],window [(167600,167600)],.prime .q [3,37,17,3,29,5,3],op1,window [(166126,166126)],window [(166335,166335)],op124,op1,window [(162860,162860)],window [(163060,163060)],.prime .q [3,13,19,3,83,11,3,7,5,3],op1,window [(161278,161278)],window [(161474,161474)],op3,.prime .q [3,5,7,3,11,31,3,43,23,3,71,5,3],op94,op228,op1,window [(150385,150385)],window [(150554,150554)],op2,.prime .q [7,3,41,5,3,13,17,3,5],op1,window [(148721,148721)],quadratics [[5380177493849623607673035987743,10760246464028900141660153999684]],window [(148886,148886)],op2,.prime .q [59,3,7,29,3],.prime .q [5,3,103,7,3,5,19,3,61,43,3],op1,window [(143046,143046)],window [(143197,143197)],op6,.prime .q [89,3,107,5,3,7,11,3,5],op2,op52,op25,op3,op1,window [(133768,133768)],window [(133899,133899)],.prime .q [3,5,23,3,7,13,3],op3,op1,window [(131460,131460)],window [(131586,131586)],.prime .q [3,19,5,3,37],op1,window [(131209,131209)],window [(131334,131334)],.prime .q [3,5,11,3,59],op312,op3,op2,op1,window [(124131,124131)],window [(124242,124242)],op4,.prime .q [13,3,5,47,3],op11,op7,op1,window [(121105,121105)],window [(121210,121210)],.prime .q [5,3,53],op5,op2,op3,op1,window [(118637,118637)],window [(118738,118738)],op8,.prime .q [3,13,5,3,17,7,3,5,71,3,29],op2,.prime .q [11,3,31,5,3,7,109,3,5],op1,window [(115136,115136)],window [(115230,115230)],op22,op1,window [(113287,113287)],window [(113378,113378)],.prime .q [73,3],op4,op1,window [(111854,111854)],window [(111942,111942)],.prime .q [43,3,5,17,3,7],op1,window [(111327,111327)],window [(111415,111415)],op2,op1,window [(110119,110119)],window [(110204,110204)],.prime .q [79,3],op4,op1,window [(109273,109273)],window [(109357,109357)],op3,op1,window [(108773,108773)],window [(108856,108856)],.prime .q [3,5,13,3,17],op1,window [(108607,108607)],window [(108690,108690)],op18,op10,op3,window [(106345,106424)],op1,op1,op1,op1,op12,window [(106187,106266)],op1,quadratics [[3114142527200164611553890272849,6228197077229418846038821651876]],op1,op27,.prime .q [19,3,67,5,3,13,11,3,5],window [(104945,105022)],op1,op1,op68,op2]
def states17 : List Cell := [cell 83 24015 24018 3 4 4 [61],cell 83 24022 24026 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block17 : Covers states16 states17 :=
  Covers.ofReplay (code := steps17) (by rfl)

private def steps18 : List Step := [window [(103437,103511)],op1,op1,op1,op1,.prime .q [41,3,61,7,3,11,5,3,23,53,3,5],op2,op3,op8,.prime .q [3,17,5,3,31,7,3,5,11,3],window [(100422,100492)],op9,op1,op1,op3,window [(98920,98987)],op1,op1,op1,.prime .q [3,13,47,3,43,5,3,7,107,3,5],op2,op7,window [(96951,97015)],op1,op1,op1,op1,op3,window [(96567,96631)],op1,op1,op2,op4,.prime .q [17,3,5,67,3,7,11,3,53,61,3],op4,window [(94337,94397)],op1,op1,op6,op127,op2,op3,op313,window [(93147,93206)],op1,op11,window [(91201,91257)],op1,op1,op1,op187,.prime .q [3,5,19,3,11,17,3],window [(90426,90481)],op1,op1,op1,op1,op6,op77,window [(89558,89612)],op1,op1,op1,op1,op1,op3,window [(88920,88972)],op128,window [(88814,88867)],.composite .r 211,op1,op1,op3,op50,op4,op13,op2,.prime .q [71,3,11],.prime .q [3,19,5,3,7],window [(86367,86417)],op1,op1,.prime .q [3,5,31,3,13,7,3,109,97,3],window [(85779,85828)],op1,op1,op1,op4,.prime .q [11,3,5,13,3,7],window [(84442,84489)],op1,op1,op1,op2,window [(83791,83838)],op1,.prime .q [53,3,11,5,3,17,47,3,5,83,3,89],op2,op3,op81,op12,window [(81645,81688)],op1,op1,op1,.prime .q [79,3,19],op2,window [(80872,80915)],op1,op1,op46,window [(80703,80745)],op1,.prime .q [3,5,17,3,31],window [(80366,80408)],op1,op2,.prime .q [7,3,23,5,3,59],window [(79703,79744)],op5,.prime .q [3,17,11,3,7,37,3],op4,window [(78256,78295)],op1,op1,op13,op2,op14,window [(77555,77593)],op1,op1,op1,op41,op16,window [(77095,77133)],op5,op42,.prime .q [11,3,83,5,3],op3,window [(75755,75791)],op1,op1,op1,op5,window [(75682,75718)],op1,op1,op1,op1,op8,window [(75464,75500)],.prime .q [3,29,19,3,17,5,3],op31,window [(74678,74713)],op1,op1,op1,op6,op83,window [(74397,74432)],.prime .q [3,41],op135,op12,op3,window [(73229,73263)],op18,window [(73162,73196)],op1,.prime .q [3,13,5,3,73,17,3,5],window [(72961,72994)],op1,op1,op2,window [(72365,72398)],op1,op1,op109,op7,window [(72039,72071)],op1,op4,.prime .q [11,3,5,53,3],window [(71652,71684)],op1,.prime .q [19,3,7,31,3,11,5,3],window [(71270,71302)],op1,op13,op15,window [(70459,70489)],op1,quadratics [[1735240932277786988749151931938,3470407984670739245868463239872]]]
def states18 : List Cell := [cell 83 25395 140975 3 4 4 [61],cell 83 25406 25410 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block18 : Covers states17 states18 :=
  Covers.ofReplay (code := steps18) (by rfl)

private def steps19 : List Step := [op1,.prime .q [3,97,71,3],window [(70274,70305)],op1,op16,window [(69970,70000)],op1,.prime .q [3,5,11,3,29,7,3,47],window [(69729,69759)],op1,op2,.prime .q [5,3,11,41,3,5],op8,window [(68667,68696)],op1,op1,.prime .q [3,17,113,3,53,5,3,13],op53,window [(67980,68008)],op1,.prime .q [11,3,67],op10,window [(67475,67503)],op1,op1,op1,.prime .q [23,3,5,7,3],window [(67199,67226)],op1,op1,op3,.prime .q [3,101],window [(66816,66843)],op1,.prime .q [3,41,5,3,37],window [(66654,66681)],.prime .q [3,5,29,3,71],op314,op2,op4,op13,window [(64826,64852)],op1,op2,window [(64625,64650)],op1,op72,op3,op2,.prime .q [5,3,7,67,3,5,17,3],window [(64227,64252)],op1,.prime .q [7,3,11,23,3],window [(63786,63810)],op4,op31,op8,op21,op2,.prime .q [5,3,31,11,3,5,41,3],window [(62785,62809)],op1,op3,window [(62368,62391)],op1,op2,op3,.prime .q [3,7,5,3,47,29,3,5,7,3,83],op2,window [(61642,61664)],op1,op14,op4,window [(61419,61441)],.prime .q [31,3,5,11,3,37],window [(61286,61308)],op1,op1,op315,op8,op2,op4,window [(60123,60144)],op1,op1,op218,op11,window [(59747,59768)],op1,quadratics [[1422940446856828146724962316554,2845809448596448405927526442394]],.prime .q [19,3,23,5,3,7,17,3,5],op2,window [(59214,59234)],op1,op1,.prime .q [7,3,59],window [(59133,59153)],op1,op2,op45,window [(58891,58911)],op5,window [(58732,58752)],op1,op1,op8,op2,op316,window [(58416,58435)],op3,window [(57834,57854)],op1,op1,op10,window [(57796,57815)],.prime .q [101,3,5,7,3],window [(57606,57625)],.prime .q [17,3,13],.prime .q [3,29,5,3],window [(57230,57248)],op1,op264,.prime .q [3,23,13,3,11,7,3,37,5,3,97],op5,window [(56459,56477)],op1,.prime .q [3,47,53,3,7],window [(56351,56369)],op1,op1,op6,op2,op186,window [(56066,56083)],op1,op2,window [(55819,55836)],op1,quadratics [[1321851036386144099977033475246,2643631032956758721365932644831]],op1,.prime .q [67,3],op3,window [(55644,55662)],.prime .q [3,11,5,3,7,13,3,5,19,3,31,7,3],window [(55609,55627)],op1,quadratics [[1316655627658777991636549497952,2633240227504877005815972219503]],op1,.prime .q [29,3,43,5,3,17],.prime .q [3,5,11,3,7,59,3],window [(54891,54908)],op3,.prime .q [3,13,5,3,11],op5,window [(54392,54409)],op1,op1,op2,.prime .q [31,3,29,13,3,7,5,3,89],op12,window [(53904,53920)],op1,op11,.prime .q [43,3],window [(53649,53664)],op1,op1,op4,window [(53553,53569)],op1,op6,op30,.prime .q [3,13,97,3],window [(53333,53349)],.prime .q [7,3,103,5,3],window [(53177,53193)],op1,.prime .q [23,3,5,13,3,59],window [(52991,53007)],op1,op40,.prime .q [5,3,83,7,3,5],window [(52625,52640)],op1,op39,op1,.prime .q [3,11,29,3,19,17,3],window [(52414,52429)],.prime .q [5,3,7,71,3,5],window [(52175,52190)],op1,.prime .q [3,41,7,3]]
def states19 : List Cell := [cell 83 27135 27138 3 4 4 [61],cell 83 27154 27158 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block19 : Covers states18 states19 :=
  Covers.ofReplay (code := steps19) (by rfl)

private def steps20 : List Step := [window [(51969,51984)],op1,.prime .q [37,3,17,5,3,107],window [(51823,51837)],op5,window [(51620,51634)],.prime .q [3,7,61,3,11,31,3],window [(51534,51548)],op1,op4,window [(51305,51319)],.prime .q [53,3,5],window [(51220,51234)],op217,.prime .q [3,13,23,3,7,5,3],window [(51023,51037)],.prime .q [11,3,5,7,3,19,13,3,79],op25,op3,window [(50389,50402)],op5,op2,op3,op2,window [(50200,50213)],.prime .q [7,3,71,5,3],window [(50146,50160)],op3,window [(49986,49999)],op1,op1,op6,op19,op3,window [(49827,49840)],op1,op8,.prime .q [3,31,5,3,11,7,3,5,59,3],window [(49722,49735)],op69,op3,window [(49358,49371)],op1,op1,op1,op2,.prime .q [5,3,7,47,3,5,23,3],window [(49281,49294)],.prime .q [7,3,17],op47,op94,.prime .q [3,7,19,3,41,13,3,23,5,3],window [(48725,48738)],op3,window [(48453,48466)],op1,.prime .q [3,5,101,3],.prime .q [109,3,61,11,3,7,5,3],window [(48307,48319)],op1,.prime .q [83,3,5,7,3,11],window [(48089,48101)],op1,op2,window [(47921,47933)],op1,op6,op3,window [(47873,47885)],op1,op2,.prime .q [5,3,17,29,3,5,13,3],window [(47802,47814)],op1,op3,op2,op7,window [(47520,47531)],op1,op1,op106,op53,op3,window [(47242,47253)],.prime .q [3,7,53,3,73,5,3,13,7,3,5,17,3,23],window [(47219,47230)],op2,.prime .q [61,3,89,5,3,7,11,3,5,71,3,17,7,3],op3,op25,window [(46476,46487)],op3,window [(46366,46377)],.prime .q [3,5,107,3,7,37,3,13],op2,window [(46149,46159)],op1,.prime .q [5,3,101,19,3,5,11,3],op14,.prime .q [17,3,7,5,3,11],op12,window [(45700,45710)],op3,op2,.prime .q [73,3,17,5,3,23,59,3,5],window [(45532,45542)],.prime .q [3,103,11,3,19,7,3,29,5,3,71,13,3,5,67,3,79],window [(45324,45335)],op8,window [(44957,44967)],op1,op2,op4,.prime .q [7,3,5,31,3,37],window [(44796,44806)],op1,op2,window [(44656,44666)],.prime .q [11,3,13,5,3,7,23,3,5],window [(44617,44627)],op1,op22,window [(44420,44430)],.prime .q [13,3,61,5,3,59],.prime .q [3,5,41,3,7,43,3,23,29,3],op4,op3,window [(43918,43928)],.prime .q [3,5,53,3,13,17,3,11,19,3,7,5,3,109],.prime .q [3,5,7,3,31],window [(43617,43626)],.prime .q [3,17,79,3],window [(43506,43515)],.prime .q [5,3,41,11,3,5,103,3],op3,window [(43248,43257)],op2,window [(43230,43239)],.prime .q [7,3,11,5,3,13],window [(43194,43203)],op5,window [(43067,43076)],op1,quadratics [[1055127688706366229947500666124,2110181882276487624134482275373]],.prime .q [3,113,31,3,7,83,3,53,5,3],.prime .q [7,3,5,11,3,73,19,3],op3,.prime .q [3,37,5,3,7],op5,op2,op52,op2,.prime .q [5,3,47],window [(42344,42353)],op1,op5,window [(42275,42284)],op1,op1,op40,window [(42224,42232)],op3,window [(42139,42147)],op1,quadratics [[1040346632847536027727003848623,2080619204332169641297846061724]],.prime .q [3,97,5,3,19],.prime .q [3,5,17,3,29,41,3,31],op10,window [(41869,41877)],.prime .q [43,3,5,7,3,17],window [(41785,41794)],.prime .q [3,89,11,3,23,5,3],window [(41669,41678)],.prime .q [13,3,5,73,3,11],window [(41538,41546)],op1,op2,window [(41424,41432)],op7,window [(41391,41399)],op4,window [(41343,41351)],op1,op6,op3,op5,op2,op3,window [(41198,41206)],op1,.prime .q [3,7,17,3,13,5,3,61,7,3,5,29,3],window [(41182,41190)]]
def states20 : List Cell := [cell 83 29182 29186 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block20 : Covers states19 states20 :=
  Covers.ofReplay (code := steps20) (by rfl)

private def steps21 : List Step := [op3,window [(40960,40968)],op1,.prime .q [3,11,13,3,17,5,3,7,19,3,5,47,3],window [(40944,40952)],op1,op7,window [(40725,40733)],op3,op2,window [(40663,40671)],op4,.prime .q [11,3,5,97,3,7],op2,window [(40479,40487)],op1,op1,op6,.prime .q [107,3,11,5,3],.prime .q [17,3,5,13,3,53],window [(40357,40365)],op1,quadratics [[1014239518830264302226826019579,2028403646782660691904172177585]],op1,.prime .q [3,19,37,3,7,5,3],window [(40252,40259)],op1,.prime .q [61,3,5,7,3,47],op2,window [(40028,40036)],op132,op46,op5,op2,op27,window [(39822,39830)],op1,op7,window [(39779,39786)],op4,op127,window [(39692,39699)],op2,window [(39634,39641)],op56,window [(39605,39612)],op2,.prime .q [5,3,23,7,3,5],window [(39519,39526)],op1,.prime .q [3,19,113,3,13,59,3],window [(39419,39427)],op1,quadratics [[1001861457703629217496775831983,2003646672612944177387485018215]],op16,op5,op2,window [(39208,39215)],op1,.prime .q [7,3,37,11,3],window [(39180,39187)],op106,.prime .q [3,5,83,3,7,89,3],window [(39041,39048)],op1,quadratics [[997164604123004826288408007271,1994252588186041201498927352137]],op1,op3,window [(38931,38938)],op1,.prime .q [3,107,5,3],window [(38917,38924)],op1,quadratics [[995653194958831560735939759430,1991229642239327594808054971943]],op1,op110,window [(38849,38856)],op1,op2,op137,.prime .q [47,3,7,5,3,17,13,3,5,7,3,43],op18,.prime .q [3,109,5,3],.prime .q [67,3,5],window [(38446,38453)],op1,op6,op2,window [(38393,38400)],op33,window [(38367,38373)],op1,op77,.prime .q [11,3,5,17,3,71],window [(38249,38255)],.prime .q [3,7,13,3,11,5,3,53,7,3,5,43,3,17],op2,window [(37965,37971)],.prime .q [23,3,83,5,3,7],window [(37939,37945)],.prime .q [3,5,11,3,13,7,3,41,101,3],op46,op229,window [(37661,37667)],op2,op69,.prime .q [5,3,79],op90,op11,window [(37413,37419)],.prime .q [29,3,7,5,3,13],op12,op72,op3,window [(37194,37200)],op1,op103,window [(37182,37188)],.prime .q [109,3,5,23,3],window [(37122,37128)],.prime .q [59,3,29,7,3],.prime .q [5,3,43,17,3,5],op18,op8,.prime .q [3,23,5,3,67,7,3,5],window [(36825,36831)],.prime .q [3,31,13,3],.prime .q [97,3],op16,.prime .q [3,5,79,3,101,7,3,11],op2,op4,op3,window [(36421,36426)],op5,window [(36409,36415)],op26,window [(36375,36381)],op3,window [(36319,36324)],op1,quadratics [[968862969245429177260043058691,1937645913861383664730047321757]],op139,op20,.prime .q [3,61],op24,window [(36173,36178)],op10,op3,.prime .q [3,5,7,3,23,67,3,103],window [(36073,36078)],op1,quadratics [[966834890681753273802693220885,1933589379685339260213444863926]],op47,op3,.prime .q [3,5,11,3,19],op2,op7,op46,.prime .q [3,5,89,3],window [(35745,35750)],op1,.prime .q [73,3,7,19,3],window [(35691,35696)],.prime .q [5,3,17,7,3,5],.prime .q [3,13,11,3,43],window [(35552,35558)],op2,op16,op17,op7,op219,.prime .q [5,3,23,113,3,5,17,3,7],window [(35310,35316)],op2,.prime .q [11,3,37,5,3,13],window [(35186,35191)],.prime .q [3,5,59,3,11,19,3],.prime .q [53,3,7,5,3,41],window [(35032,35037)],op12,.prime .q [103,3,47],.prime .q [3,79,5,3],window [(34871,34876)],op1,quadratics [[958435835419869862207938523931,1916789220395048648225378235617]],.prime .q [23,3,5,37,3],window [(34820,34825)],op3,window [(34761,34766)],.prime .q [3,11,7,3,31,5,3,19],window [(34751,34756)]]
def states21 : List Cell := [cell 83 31202 31206 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block21 : Covers states20 states21 :=
  Covers.ofReplay (code := steps21) (by rfl)

private def steps22 : List Step := [op5,.prime .q [3,67,13,3,7],op126,window [(34573,34578)],op182,op3,op2,window [(34456,34461)],op3,op78,window [(34427,34432)],op1,op5,window [(34369,34374)],op2,.prime .q [7,3,61],op2,.prime .q [5,3,29,13,3,5,11,3,7,41,3,113,23,3,19,5,3,11,79,3,5],op2,window [(34055,34060)],op1,op3,op2,window [(34027,34032)],op3,op10,window [(33999,34004)],.prime .q [19,3,5,7,3],window [(33953,33957)],op11,op14,window [(33869,33874)],.prime .q [5,3,31,43,3,5],op2,window [(33777,33782)],op69,op7,op4,window [(33704,33709)],.prime .q [97,3,5],window [(33677,33682)],op15,.prime .q [3,7,11,3,71,5,3,47,7,3,5,13,3,11,83,3,101],window [(33614,33618)],op1,.prime .q [3,29,5,3,7,59,3,5],op2,window [(33373,33377)],op7,window [(33355,33359)],op3,window [(33329,33333)],op1,.prime .q [3,23,5,3,13],op5,window [(33267,33272)],op8,window [(33241,33245)],op18,window [(33215,33219)],op2,.prime .q [5,3,17,89,3,5],window [(33171,33176)],.prime .q [3,19,107,3,37,41,3,7,5,3],op91,op3,window [(32965,32969)],op1,op6,.prime .q [3,13,19,3,11,5,3,59],op51,op14,window [(32838,32842)],.prime .q [7,3,67,5,3,83,37,3,5,11,3,17],.prime .q [3,7,43,3,61,5,3,11,7,3,5],op2,op3,window [(32588,32592)],op2,op3,op2,window [(32555,32559)],op185,op2,window [(32482,32486)],op7,op69,window [(32441,32445)],.prime .q [5,3,89],window [(32416,32421)],.prime .q [3,5,71,3,7,23,3],window [(32384,32388)],.prime .q [127,3,13,5,3],op3,.prime .q [3,5,67,3,31,29,3,107,11,3,7,5,3,19,103,3,5,7,3,11],window [(32264,32268)],op2,window [(32097,32101)],op1,op3,window [(32081,32085)],op1,op2,.prime .q [5,3,97,17,3,5,19,3,13,31,3],window [(32058,32062)],op1,op7,window [(31964,31968)],op4,op3,window [(31918,31922)],.prime .q [3,5,13,3,109,37,3,7],window [(31910,31914)],op2,.prime .q [5,3,71,7,3,5],window [(31825,31829)],.prime .q [3,53],.prime .q [3,41,73,3,19,5,3,7,11,3,5,43,3],window [(31749,31753)],.prime .q [7,3,23,47,3,11,5,3],window [(31643,31647)],op1,quadratics [[950878198797122425744164195246,1901666253059174838046762470787]],.prime .q [19,3,5,29,3,7],window [(31575,31579)],op24,.prime .q [3,59,5,3],.prime .q [83,3,5,11,3],op3,window [(31419,31423)],op15,window [(31412,31416)],op34,window [(31390,31393)],op1,op6,.prime .q [3,5,7,3,37,13,3,19,23,3,47,5,3,61],window [(31346,31349)],op5,window [(31236,31240)],op1,op2,op11,op7,window [(31179,31182)],.prime .q [5,3,17,41,3,5],window [(31157,31161)],op2,window [(31107,31110)],op3,.prime .q [3,7,109,3,101,5,3,43,7,3,5],window [(31085,31089)],op2,op137,op11,.prime .q [5,3,7,29,3,5,17,3,11,7,3,83],window [(30944,30947)],op47,.prime .q [61,3,5,23,3,7,71,3],op14,op187,op5,window [(30707,30711)],.prime .q [3,73],.prime .q [3,11,59,3,7,5,3,53,47,3,5,7,3,13],window [(30666,30669)],op2,.prime .q [17,3,37,5,3],.prime .q [11,3,5,13,3],window [(30510,30513)],op3,.prime .q [3,127,7,3,11,5,3],op3,op5,op2,.prime .q [19,3,7,79,3],window [(30369,30373)],.prime .q [5,3,13,7,3,5,11,3],window [(30329,30333)],op3,window [(30270,30273)],op1,op111,op2,window [(30244,30247)],.prime .q [5,3,7,17,3,5,73,3,23,7,3,43],.prime .q [3,29,5,3,19],window [(30146,30149)],op5,.prime .q [3,7,11,3,13],window [(30088,30091)],op1]
def states22 : List Cell := [cell 83 33495 60183 3 4 4 [61],cell 83 33518 33522 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block22 : Covers states21 states22 :=
  Covers.ofReplay (code := steps22) (by rfl)

private def steps23 : List Step := [op1,op6,op2,window [(30049,30052)],.prime .q [5,3,41,31,3,5,19,3,97,13,3],.prime .q [103,3,7,5,3,107,53,3,5,7,3],window [(29959,29963)],op1,quadratics [[958655727359097932707827322480,1917215464681954439771994204940]],.prime .q [17,3,67,11,3],window [(29883,29886)],op4,window [(29845,29849)],op3,.prime .q [3,5,113,3,11],window [(29820,29823)],.prime .q [3,17,7,3,19,5,3,23,13,3,5,101,3],.prime .q [47,3,7],op2,op4,op183,window [(29640,29643)],op1,op3,window [(29603,29606)],.prime .q [3,11,37,3,13,5,3,7],window [(29597,29600)],op1,op5,op2,op7,window [(29511,29515)],op14,.prime .q [5,3,17,11,3,5,31,3,7],window [(29475,29478)],.prime .q [3,19,71,3,11,5,3],op3,op5,window [(29361,29364)],op1,op15,.prime .q [3,23,89,3,7,5,3,73],op12,op41,window [(29242,29245)],op3,op2,op46,op5,window [(29183,29186)],op24,.prime .q [3,37,7,3,113,5,3,13,43,3,5],.prime .q [3,19,11,3,7,23,3],op4,window [(29032,29035)],op13,window [(29015,29018)],op1,.prime .q [3,71,109,3],window [(28992,28995)],op69,window [(28963,28966)],op92,window [(28946,28949)],.prime .q [3,61,7,3,13,11,3,17,5,3],.prime .q [131,3,5],.prime .q [3,7,13,3,89,41,3],window [(28821,28824)],op4,op3,window [(28759,28762)],op1,quadratics [[971109294968290275873672798679,1942117295861869971160575876575]],.prime .q [3,5,29,3,103],window [(28754,28756)],op2,op3,window [(28709,28712)],.prime .q [3,7,5,3,67,17,3,5,7,3],window [(28703,28706)],.prime .q [19,3,11],window [(28642,28645)],op1,.prime .q [3,43,5,3,47,13,3,5],.prime .q [3,41,61,3,31,7,3,23,5,3,37,11,3,5,59,3],op3,window [(28478,28481)],op8,window [(28473,28475)],.prime .q [3,11,5,3,19,7,3,5],window [(28456,28459)],op2,window [(28408,28411)],op1,op1,op6,op69,window [(28397,28400)],op14,window [(28381,28384)],op16,op19,window [(28344,28346)],.prime .q [7,3,17],.prime .q [3,97,5,3,11,29,3,5],window [(28296,28298)],op8,op2,op3,op2,window [(28216,28219)],.prime .q [5,3,127],.prime .q [3,5,13,3,23,11,3],window [(28185,28187)],op3,.prime .q [3,7,5,3,29],.prime .q [3,5,7,3,107],.prime .q [3,73],window [(28075,28078)],.prime .q [3,31,5,3,13,19,3,5],window [(28060,28062)],op2,.prime .q [101,3],window [(28003,28006)],op7,window [(27988,27990)],op4,op3,window [(27957,27959)],op5,window [(27952,27954)],.prime .q [3,11,23,3,7],.prime .q [3,83,5,3],window [(27906,27908)],.prime .q [7,3,5,17,3,47,89,3,13],.prime .q [3,53,5,3,7],window [(27830,27833)],.prime .q [3,5,97,3,17,7,3,11],window [(27800,27802)],op2,op4,op3,window [(27730,27732)],.prime .q [3,5,43,3,7,73,3],window [(27725,27727)],op3,.prime .q [3,29,5,3],.prime .q [11,3,5,79,3,67],window [(27656,27658)],op2,window [(27621,27624)],.prime .q [17,3,7,5,3,31,13,3,5,7,3,19,127,3],op3,window [(27538,27541)],op1,op6,op126,window [(27533,27536)],.prime .q [41,3,5,11,3],op3,.prime .q [3,23,7,3,13,5,3,11,31,3,5],window [(27475,27477)],.prime .q [3,89],window [(27417,27420)],.prime .q [3,7,13,3,37,5,3],op13,window [(27365,27367)],op1,op6,.prime .q [3,113,11,3],op3,.prime .q [3,41,5,3,7],window [(27317,27320)],.prime .q [3,5,109,3,13,7,3,29,23,3],window [(27289,27291)],op4,op3,window [(27223,27225)],.prime .q [3,5,13,3,7,19,3],.prime .q [11,3,47,5,3,103,71,3,5],op225,window [(27135,27137)],op3,window [(27111,27114)],op81,window [(27107,27109)],.prime .q [3,5,7,3,53],.prime .q [3,17,107,3,61,5,3,19],window [(27052,27054)],op90,window [(27010,27013)],op1]
def states23 : List Cell := [cell 83 35782 35786 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block23 : Covers states22 states23 :=
  Covers.ofReplay (code := steps23) (by rfl)

private def steps24 : List Step := [.prime .q [29,3,11,7,3],op4,window [(26960,26963)],op3,op53,window [(26942,26945)],op3,op8,.prime .q [3,79,5,3],.prime .q [7,3,5,131,3,29,13,3],window [(26879,26881)],op1,quadratics [[1006332414404501930598469455437,2012552519399449708970799802322]],op3,op78,window [(26834,26837)],op5,op2,window [(26794,26797)],op7,op3,.prime .q [3,19,5,3,41,47,3,5,11,3,7],window [(26768,26770)],.prime .q [3,43,37,3,67,5,3,11,13,3,5,17,3],op3,window [(26653,26656)],op2,op3,op10,window [(26636,26638)],op3,.prime .q [3,5,7,3,17,11,3],window [(26610,26612)],.prime .q [101,3,13,5,3],.prime .q [79,3,5],window [(26549,26551)],.prime .q [3,23,43,3,19,7,3,59,5,3],window [(26532,26534)],op3,op5,op2,op3,op40,window [(26455,26457)],op4,window [(26434,26436)],.prime .q [7,3,5,67,3,11,41,3,37],window [(26421,26423)],.prime .q [3,17,5,3,7],window [(26379,26381)],op17,window [(26354,26356)],op227,window [(26333,26335)],.prime .q [3,109,5,3,131],op5,op8,op18,op2,window [(26253,26255)],.prime .q [5,3,13,17,3,5,71,3],op3,op2,op293,window [(26196,26198)],.prime .q [11,3,5,7,3,101,47,3],op3,.prime .q [3,11,5,3,29],op5,window [(26105,26108)],op1,op2,window [(26093,26095)],op3,.prime .q [3,13,7,3,73,5,3],window [(26081,26083)],.prime .q [23,3,5,11,3],.prime .q [13,3,7,59,3],op184,op2,window [(25972,25974)],.prime .q [19,3,17],window [(25964,25966)],.prime .q [3,31,5,3,7,53,3,5],op2,window [(25913,25915)],.prime .q [7,3,79,41,3],window [(25905,25907)],.prime .q [5,3,113,13,3,5],window [(25881,25883)],op8,window [(25853,25855)],.prime .q [3,103],window [(25842,25844)],op2,op125,op5,window [(25806,25808)],op2,window [(25795,25796)],.prime .q [37,3,59,11,3,7,5,3,17],window [(25787,25789)],.prime .q [3,5,7,3,11],window [(25748,25750)],.prime .q [3,53,13,3],.prime .q [5,3,83,107,3,5],op2,window [(25678,25680)],op3,.prime .q [3,97,7,3,43,5,3],op3,window [(25636,25638)],.prime .q [3,5,17,3,13],window [(25632,25634)],.prime .q [3,7,67,3,19,5,3,31,7,3,5,13,3,17],window [(25609,25611)],op2,window [(25552,25554)],op41,window [(25545,25547)],.prime .q [5,3,7,11,3,5,23,3,37,7,3],.prime .q [43,3,11,5,3,13,31,3,5],.prime .q [3,7,103,3,29,17,3,23,5,3,47],op19,.prime .q [71,3,19],window [(25388,25390)],op34,op12,.prime .q [59,3,13,53,3],window [(25333,25334)],op4,.prime .q [97,3,5,61,3],window [(25300,25302)],op1,.prime .q [11,3,41,7,3],op4,op35,window [(25245,25247)],.prime .q [3,73,29,3,7,137,3],.prime .q [5,3,89,7,3,5],op21,op2,op11,.prime .q [5,3,7,13,3,5,31,3,11,7,3,67,19,3,37,5,3],window [(25148,25150)],.prime .q [83,3,5,47,3,7,17,3,109],op47,.prime .q [113,3,5,43,3,79,23,3,11,13,3,7,5,3],window [(25031,25033)],op1,op6,.prime .q [41,3,5,7,3],op3,op2,op3,.prime .q [3,127,5,3,23,11,3,5,29,3,13,19,3],op37,window [(24895,24897)],.prime .q [67,3,5,13,3,61],op8,.prime .q [3,41,5,3,17,7,3,5,11,3],.prime .q [31,3,83],window [(24802,24804)],op2,.prime .q [5,3,7,23,3,5,53,3],window [(24782,24784)],op7,window [(24751,24753)],.prime .q [79,3,137,5,3,43],window [(24741,24743)],.prime .q [3,5,17,3,7,11,3,23],op2,window [(24687,24689)],op4,op3,window [(24671,24672)],op5,window [(24667,24669)],.prime .q [3,17,61,3,13,71,3,7,5,3,97,29,3,5,7,3],.prime .q [13,3,31,11,3,19,5,3],window [(24601,24602)],op3,.prime .q [3,5,41,3,11,107,3],op7,.prime .q [5,3,29,19,3,5,127,3],op3,window [(24502,24504)],.prime .q [3,7,31,3,17,5,3,73,7,3,5],window [(24499,24500)],op1,quadratics [[1093179373274736313733550737053,2186224893596993746856898186405]],op2]
def states24 : List Cell := [cell 83 38422 38426 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block24 : Covers states23 states24 :=
  Covers.ofReplay (code := steps24) (by rfl)

private def steps25 : List Step := [op3,window [(24453,24455)],op18,.prime .q [3,47,5,3,7],op5,.prime .q [3,71,7,3,19],window [(24411,24413)],op47,op20,op8,window [(24363,24365)],.prime .q [3,37,13,3,11,5,3],window [(24354,24355)],.prime .q [101,3,5,23,3],.prime .q [97,3,43],op10,.prime .q [139,3,5,7,3,13],.prime .q [3,61,83,3,23,5,3,11,37,3,5,13,3,19,17,3,107,7,3],op4,window [(24196,24197)],op1,op6,op3,window [(24186,24188)],op5,op2,.prime .q [11,3,7,19,3],window [(24168,24169)],op1,op6,op29,op2,op3,op2,window [(24118,24120)],op3,window [(24112,24114)],op2,op16,op5,.prime .q [3,53,7,3],op11,window [(24066,24068)],op4,op3,op5,op8,window [(24036,24037)],op15,window [(24026,24028)],.prime .q [3,101,5,3,17],window [(24017,24019)],op5,window [(23999,24001)],.prime .q [3,109,13,3,29,131,3,7,5,3,59],op12,window [(23954,23955)],op3,window [(23939,23940)],.prime .q [3,11,113,3],op4,.prime .q [31,3,5,17,3],window [(23912,23913)],op27,window [(23894,23895)],op7,op60,op24,op8,.prime .q [3,11,5,3,23,7,3,5,19,3,67,29,3,73,41,3,13,5,3,7,43,3,5,11,3],.prime .q [7,3,71,13,3,103,5,3,11],window [(23761,23763)],op5,window [(23732,23733)],.prime .q [3,7,47,3],op3,op126,op110,window [(23691,23693)],.prime .q [3,13,11,3],.prime .q [109,3,7,5,3],window [(23665,23667)],.prime .q [19,3,5,7,3],op3,window [(23631,23632)],op83,window [(23628,23630)],op2,.prime .q [5,3,53,17,3,5],window [(23614,23615)],.prime .q [3,131,73,3,47,7,3],window [(23594,23595)],op45,.prime .q [3,5,29,3,11],window [(23560,23561)],op8,.prime .q [3,43,5,3,79,7,3,5,83,3],window [(23534,23536)],op3,.prime .q [3,89,23,3],op16,window [(23487,23488)],op5,window [(23475,23477)],.prime .q [3,31,7,3,11,103,3,59,5,3],op3,window [(23436,23438)],.prime .q [3,5,101,3,7,13,3,17,43,3],window [(23434,23435)],op4,op20,window [(23395,23396)],.prime .q [3,19,31,3],.prime .q [127,3,7,5,3],window [(23370,23372)],op226,op3,.prime .q [3,41,19,3],op4,window [(23321,23322)],op1,quadratics [[1164125314773564576873650607398,2328100890257024125057993895278]],op262,op3,op2,window [(23294,23295)],.prime .q [7,3,83,5,3,11],window [(23288,23290)],op128,window [(23269,23271)],op1,quadratics [[1167785183281586031798744991745,2335419820858759694268675160253]],op3,window [(23256,23257)],op8,window [(23253,23254)],.prime .q [3,13,5,3,29,7,3,5],window [(23245,23246)],op2,.prime .q [11,3,31,13,3],window [(23215,23217)],op16,.prime .q [3,5,17,3,43,7,3,53],.prime .q [3,71,5,3,101],window [(23165,23166)],op5,window [(23149,23150)],op8,op2,op11,window [(23128,23129)],op4,.prime .q [41,3,5,13,3,11],window [(23112,23113)],op2,op3,window [(23088,23089)],.prime .q [3,7,5,3,19],window [(23085,23087)],.prime .q [3,5,7,3,23],window [(23070,23071)],op1,op6,op2,window [(23054,23055)],op69,window [(23049,23050)],.prime .q [5,3,13,61,3,5,19,3],window [(23041,23042)],op1,quadratics [[1184891601551236111005254654204,2369628940705129237813977458898]],.prime .q [89,3,11,7,3,17,5,3],window [(23018,23019)],.prime .q [73,3,5,113,3],op3,.prime .q [3,7,37,3,31,5,3],window [(22976,22977)],.prime .q [7,3,5,47,3],window [(22956,22957)],.prime .q [23,3,13],.prime .q [3,11,5,3,7,17,3,5],window [(22930,22931)],.prime .q [3,103,7,3],window [(22907,22908)],.prime .q [53,3,79,5,3,23,19,3,5,11,3,7],op2,window [(22861,22862)],op1,quadratics [[1199155218865170867810865097070,2398153089204971144486362877051]],op41,op46,window [(22849,22850)]]
def states25 : List Cell := [cell 83 40682 40686 3 4 4 [61],cell3,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block25 : Covers states24 states25 :=
  Covers.ofReplay (code := steps25) (by rfl)

private def steps26 : List Step := [op5,.prime .q [3,47],window [(22831,22832)],op2,op3,op10,.prime .q [13,3,5,7,3,89,11,3,19],op2,op4,op110,window [(22766,22767)],op2,.prime .q [137,3,17,7,3,13,5,3,31],window [(22751,22752)],.prime .q [3,5,107,3],window [(22726,22727)],op3,window [(22714,22715)],.prime .q [3,7,11,3,113,5,3,41,7,3,5,97,3,11,59,3],window [(22711,22712)],op3,window [(22669,22671)],op1,quadratics [[1215246490078652751077933152900,2430332169729297994882500352599]],op2,.prime .q [5,3,7,31,3,5,103,3,13,7,3],op3,window [(22633,22634)],.prime .q [3,73,5,3,17],op229,window [(22616,22617)],.prime .q [3,11,19,3],window [(22601,22602)],op4,op3,.prime .q [3,5,61,3,29],window [(22579,22581)],.prime .q [3,131,67,3,7,5,3,13,11,3,5,7,3,59],op217,window [(22529,22530)],.prime .q [3,11,5,3,37],.prime .q [3,5,53,3,17,41,3],window [(22507,22509)],.prime .q [7,3,47,5,3],window [(22488,22490)],op3,window [(22474,22475)],.prime .q [3,5,11,3,107,19,3,7,73,3],.prime .q [5,3,11,7,3,5,23,3],window [(22446,22447)],.prime .q [13,3,137,17,3],window [(22425,22426)],.prime .q [5,3,7,127,3,5],window [(22410,22412)],.prime .q [3,139,7,3],op3,window [(22382,22384)],.prime .q [3,17,5,3,19],.prime .q [3,5,89,3,7],op2,op3,op2,window [(22345,22346)],op4,.prime .q [13,3,5,19,3],op3,window [(22320,22321)],.prime .q [3,79,11,3,7,5,3],.prime .q [17,3,5,7,3,11,71,3],window [(22299,22300)],op3,.prime .q [3,13,5,3,109,47,3,5,59,3,37,83,3,67,7,3,19,5,3],op127,.prime .q [3,23,31,3,7,41,3],op4,window [(22203,22204)],op13,window [(22196,22197)],.prime .q [3,13,17,3],window [(22187,22188)],op3,window [(22176,22177)],.composite .r 67,op2,window [(22174,22175)],.prime .q [5,3,7,11,3,5,13,3],window [(22169,22170)],.prime .q [7,3,17],op25,window [(22140,22141)],op133,.prime .q [3,7,23,3,19],op2,.prime .q [5,3,13,67,3,5,11,3],window [(22102,22103)],op3,.prime .q [3,31,139,3,7,5,3,11],window [(22080,22081)],op12,op3,op2,window [(22047,22048)],op3,op2,op79,.prime .q [3,5,109,3,53,11,3,13,7,3,37,5,3],window [(22027,22028)],op3,op5,window [(21994,21995)],.prime .q [3,19,13,3,7,107,3,29,5,3],.prime .q [7,3,5,17,3],op109,.prime .q [11,3,43,5,3,7],.prime .q [3,5,37,3,11,7,3,23],op2,op4,op31,op8,window [(21891,21892)],.prime .q [3,61],window [(21884,21885)],op263,window [(21878,21879)],.prime .q [59,3,5],window [(21867,21868)],op2,op3,window [(21854,21855)],.prime .q [3,11,17,3,7,5,3,127],window [(21852,21853)],op12,op33,window [(21822,21824)],.prime .q [13,3,17,5,3,67,11,3,5],.prime .q [3,79,53,3,29,7,3,11,5,3],window [(21795,21796)],op264,window [(21772,21773)],op1,op6,op15,window [(21764,21765)],.prime .q [3,7,61,3,107,5,3,19,7,3,5,11,3,101],window [(21757,21758)],op2,window [(21726,21727)],op1,op6,op3,op2,.prime .q [5,3,7,83,3,5,19,3],op7,.prime .q [37,3,131,5,3,13,41,3,5,23,3,7,11,3],window [(21691,21692)],op3,window [(21660,21661)],op2,.prime .q [5,3,73],op5,window [(21646,21647)],op1,op6,op2,op69,window [(21635,21636)],.prime .q [79,3,7,5,3],window [(21629,21630)],.prime .q [31,3,5,7,3,29],window [(21617,21618)],.prime .q [3,13,11,3,41,5,3,89,19,3,5,43,3,11,13,3],window [(21603,21604)],.prime .q [7,3,109,5,3,47],op5,window [(21554,21555)],op2,window [(21548,21549)],op3,window [(21544,21545)],op8,op2,.prime .q [5,3,137,7,3,5],op2,window [(21519,21519)],op48,op70,op7,window [(97,102)],op1,quadratics [[707414556872138,1393420836839991]],op4,window [(79,82)]]
def states26 : List Cell := [cell 87 118 122 3 4 4 [65],cell 94 98 102 3 4 4 [62,63,65,66,67,68,69],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block26 : Covers states25 states26 :=
  Covers.ofReplay (code := steps26) (by rfl)

private def steps27 : List Step := [op3,window [(69,71)],op1,op6,op5,op221,.skip .q [7,3],op4,window [(94,98),(55,55)],op1,op3,window [(80,82)],op5,op2,op3,op8,op2,op1,window [(1307,1307)],window [(1653,1664)],op4,op1,window [(739,739)],window [(828,830)],op13,window [(467,498)],op1,quadratics [[243886092966611960,486214719207493003]],op1,op1,op2,window [(329,341)],op1,op3,window [(291,300)],op2,window [(276,283)],op1,op1,op1,op6,op3,window [(251,257)],op2,op28,op2,window [(184,186)],op7,window [(176,178)],op3,window [(167,168)],op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op1,window [(5207,5207)],window [(5995,6004)],op32,op1,window [(2111,2111)],quadratics [[156391734873744246606,312561721085379305902]],window [(2216,2217)],op2,window [(1378,1418)],op1,op68,op3,op2,window [(1188,1216)],op1,op1,op4,window [(1092,1115)],op1,op23,op3,window [(978,995)],op1,op17,op11,op7,window [(762,771)],op4,op3,window [(674,680)],op1,op5,op2,op3,window [(609,614)],op26,op29,op2,window [(515,518)],op3,window [(504,507)],op2,op36,op5,op22,window [(448,450)],op1,op3,window [(432,434)],op1,op2,window [(429,430)],op4,op30,window [(415,416)],op8,op15,window [(398,399)],op2,window [(391,392)],op4,window [(387,388)],op84,op95,op3,window [(100,103)],op5,op2,op3,window [(78,79)],op8,window [(76,77)],op2,op4,op13,op2,op1,window [(1492,1492)],window [(1773,1780)],op3,op1,window [(937,937)],quadratics [[2061841446372955268,4117110594329424926]],window [(1032,1035)],op2,window [(798,864)],op1,op1,op1,op1,op1,op3,window [(622,659)],op1,op1,op1,op2,op28,op2,window [(328,335)],op1,op7,window [(305,310)],op3,window [(277,281)],op1,quadratics [[616218040410822996,1225812494967908071]],op1,op6,op25,op3,op5,op8,window [(221,223)],op2,window [(210,212)],op14,op4,window [(196,197)],op1,op6,op3,op19,op44,op5,op2,op3]
def states27 : List Cell := [cell 119 143 146 3 4 4 [65],cell 119 146 150 3 4 4 [65],cell 122 126 130 3 4 4 [62,63,65,66,67,68],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block27 : Covers states26 states27 :=
  Covers.ofReplay (code := steps27) (by rfl)

private def steps28 : List Step := [window [(92,94)],op8,window [(89,90)],op1,quadratics [[6549447996541086,12883059547042610]],op2,op108,op130,op2,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op1,window [(1649,1649)],window [(1837,1840)],op7,op1,window [(1188,1188)],window [(1277,1278)],op1,quadratics [[246104021952749809920365,491630793716197486320875]],op3,window [(855,897)],op1,op1,op1,op1,op1,op1,op25,op3,op5,op8,window [(480,490)],op1,op2,window [(432,440)],op14,op4,window [(375,380)],op1,op3,op19,op3,op2,window [(307,310)],op3,window [(298,300)],op34,op32,op2,op3,window [(248,250)],op2,window [(246,247)],op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24,op10,op3,op12,op3]
def states28 : List Cell := [cell 123 2126 2130 3 4 4 [62],cell8,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block28 : Covers states27 states28 :=
  Covers.ofReplay (code := steps28) (by rfl)

private def steps29 : List Step := [op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105,op5,op24,op8,op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op10,op117,op11,op27,op118,op3,op119,op3,op120,op4,op13,op18,op2,op3,op2,op16,op5,op82,op3,op103,op121,op122,op4,op131,op3,op2,op3,op10,op91,op3,op142,op3,op5,op2,op3,op42,op79,op143,op144,op2,op109,op16,op145,op3,op2,op45,op146,op3,op2,op147,op5,op93,op2,op123,op3,op148,op4,op3,op5,op2,op14,op149,op5,op2,op3,op8,op2,op4,op150,op33,op132,op28,op2,op7,op151,op110,op8,op2,op152,op153,op12,op154]
def states29 : List Cell := [cell 123 5078 5082 3 4 4 [62],cell8,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block29 : Covers states28 states29 :=
  Covers.ofReplay (code := steps29) (by rfl)

private def steps30 : List Step := [op2,op4,op3,op5,op155,op156,op3,op1,window [(2252871,2252871)],op1,window [(3390755,3390755)],window [(3392078,3392078)],op157,op13,op1,window [(322210,322210)],window [(338220,338233)],op1,op2,op158,op1,window [(205913,205913)],window [(212276,212281)],op159,op22,op3,op1,window [(99800,99800)],window [(101231,101232)],op2,op1,window [(97061,97061)],window [(98412,98413)],op79,op5,op1,window [(83399,83399)],window [(84385,84386)],op8,op2,op3,op2,op1,window [(68994,68994)],window [(69659,69659)],op4,op94,op1,window [(63011,63011)],window [(63560,63561)],op2,op1,window [(58948,58948)],window [(59426,59426)],op3,op1,window [(57115,57115)],window [(57562,57562)],op18,op1,window [(56242,56242)],window [(56675,56676)],op10,op1,window [(53784,53784)],window [(54179,54179)],op3,op12,op1,window [(49488,49488)],window [(49818,49818)],op160,op1,window [(46422,46422)],window [(46711,46711)],op2,op161,op162,op1,window [(40054,40054)],window [(40265,40265)],op37,op1,window [(38072,38072)],window [(38261,38261)],op3,op5,op2,op1,window [(34676,34676)],window [(34830,34830)],op3,op1,window [(34073,34073)],window [(34222,34222)],op163,op164,op1,window [(31620,31620)],window [(31746,31746)],op2,op69,op1,window [(29521,29521)],window [(29630,29630)],op16,op1,window [(28887,28887)],window [(28991,28991)],op5,op1,window [(28087,28087)],quadratics [[1551711858840854644543008546,3103258001937175351064693718]],window [(28185,28185)],op2,op165,op133,op40,op14,op4,window [(23878,23945)],op1,op1,op1,op1,op1,op1,op124,op166,window [(22972,23034)],op1,op1,op1,op1,op167,op168,window [(21694,21749)],op1,op1,op1,op1,op2,window [(20961,21012)],op1,op1,op11,op4,op3,window [(20190,20236)],op1,op169,window [(20098,20144)],op1,op1,op1,op3,op90,op170,op2,op29,op2,window [(17524,17557)],op1,op171,op172,op5,op173,window [(16588,16618)],op1,op2,op4,op174,op25,window [(15460,15484)],op1,op3,op175,window [(15170,15194)],op1,op1,op176,op2,window [(14251,14271)],op3,op177,op5,window [(13897,13916)],op1,op1,op2,window [(13784,13802)],op178]
def states30 : List Cell := [cell 123 6383 6386 3 4 4 [62],cell 123 6406 6410 3 4 4 [62],cell8,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block30 : Covers states29 states30 :=
  Covers.ofReplay (code := steps30) (by rfl)

private def steps31 : List Step := [window [(13709,13728)],op1,op1,op4,op31,op2,window [(13250,13267)],op1,op56,op179,op3,op2,op3,window [(12612,12627)],op1,op180,window [(12582,12597)],op1,op1,op181,op3,window [(12020,12033)],op5,op8,window [(11915,11928)],op74,op2,op4,op3,op188,op2,op134,op3,window [(11286,11297)],op1,op12,window [(11264,11275)],op3,window [(11153,11164)],op1,op1,op189,window [(11131,11142)],op3,window [(10960,10971)],op190,op7,window [(10776,10786)],op9,op191,op192,window [(10524,10534)],op1,op13,op2,window [(10305,10314)],op1,op3,op2,op3,window [(10217,10226)],op193,op52,window [(10015,10023)],op62,op194,op5,window [(9854,9862)],op1,op50,op3,op2,op4,op3,op5,op195,window [(9581,9588)],op1,op3,window [(9509,9516)],op135,window [(9495,9502)],op1,op12,window [(9410,9417)],op3,op196,op197,op83,op2,window [(9131,9137)],op1,op6,op7,window [(9105,9112)],op1,op125,op5,op18,op198,window [(8945,8951)],op182,op3,op2,window [(8769,8775)],op199,window [(8746,8752)],op1,op5,window [(8668,8674)],op2,op136,window [(8613,8619)],op200,op201,window [(8518,8523)],op8,window [(8476,8481)],op9,op202,window [(8445,8450)],op203,window [(8415,8420)],op137,window [(8305,8310)],op3,window [(8276,8281)],op10,window [(8267,8271)],op204,op2,op41,window [(8135,8140)],op205,window [(8108,8112)],op3,window [(8027,8031)],op82,op206,window [(7975,7979)],op2,op3,op26,window [(7889,7894)],op207,op2,window [(7791,7795)],op1,op138,op208,op2,window [(7672,7676)],op7,op3,window [(7634,7638)],op2,window [(7627,7630)],op4,op3,window [(7589,7593)],op1,quadratics [[408766933081174321041496435,817372321196652512738345115]],op1,op209,op2,window [(7537,7541)],op1,op6,op210,window [(7523,7526)],op211,window [(7451,7455)],op212,op3,window [(7334,7338)],op2,op33,op4,op3,window [(7275,7278)],op5,window [(7268,7271)],op213,op3,op5,window [(7172,7175)],op214,window [(7153,7156)],op4,op183,window [(7086,7089)],op3]
def states31 : List Cell := [cell 123 8186 8190 3 4 4 [62],cell8,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block31 : Covers states30 states31 :=
  Covers.ofReplay (code := steps31) (by rfl)

private def steps32 : List Step := [op24,window [(7044,7047)],op78,window [(7026,7029)],op1,op215,op3,op2,window [(6940,6943)],op4,op223,window [(6912,6915)],op2,op3,window [(6862,6865)],op224,window [(6857,6860)],op230,op12,window [(6746,6748)],op11,window [(6720,6723)],op3,op139,op3,op53,op3,window [(6645,6648)],op231,window [(6640,6643)],op4,window [(6616,6618)],op3,window [(6602,6604)],op51,op3,op40,window [(6568,6571)],op4,op13,window [(6531,6533)],op232,window [(6512,6515)],op233,op3,window [(6423,6425)],op140,op30,window [(6396,6399)],op1,op8,op225,window [(6366,6369)],op1,op234,window [(6345,6347)],op27,window [(6308,6310)],op235,window [(6295,6297)],op91,window [(6271,6273)],op3,window [(6247,6249)],op1,quadratics [[444071367412856898411985460,887929547924428078516722216]],op236,op5,window [(6207,6209)],op2,window [(6196,6198)],op1,op237,window [(6188,6190)],op7,op238,op3,window [(6131,6133)],op1,op6,op216,window [(6127,6129)],op184,window [(6109,6110)],op15,op2,op3,op2,window [(6061,6063)],op239,op3,window [(6012,6013)],op240,op5,op241,window [(5977,5979)],op45,window [(5950,5951)],op5,window [(5936,5938)],op217,op242,op243,op3,op2,op4,op3,op5,window [(5839,5841)],op111,op244,window [(5820,5822)],op1,op4,op245,op246,op247,window [(5759,5761)],op3,window [(5732,5734)],op93,window [(5729,5731)],op112,op2,window [(5721,5722)],op248,op249,op250,window [(5677,5679)],op2,window [(5644,5645)],op3,op2,op4,op3,window [(5621,5623)],op251,op2,window [(5602,5604)],op252,window [(5597,5598)],op253,op90,op11,op254,window [(5518,5519)],op255,window [(5503,5504)],op8,window [(5485,5486)],op126,window [(5478,5479)],op218,op3,op2,op11,window [(5443,5444)],op16,op5,op22,op3,window [(5407,5408)],op1,quadratics [[530103001086025856271540768,1059911991909694431743783748]],op2,op256,window [(5400,5401)],op8,window [(5384,5385)],op21,window [(5377,5378)],op2,window [(5370,5371)],op4,op3,op257,op3,op258,op226,window [(5324,5326)],op259,window [(5311,5312)],op260,window [(5302,5303)],op2,window [(5283,5284)],op14,window [(5278,5279)],op37,op3,window [(5259,5260)],op5]
def states32 : List Cell := [cell 123 10203 10206 3 4 4 [62],cell 123 10214 10218 3 4 4 [62],cell8,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block32 : Covers states31 states32 :=
  Covers.ofReplay (code := steps32) (by rfl)

private def steps33 : List Step := [window [(5257,5258)],op21,op8,op261,window [(5238,5239)],op33,window [(5209,5210)],op185,window [(5203,5204)],op2,window [(5189,5190)],op1,quadratics [[571749210983100339684806026,1143167996139777798596444060]],op227,op48,op44,op8,window [(119,122)],op2,op4,window [(100,101)],op13,window [(92,94)],op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op1,window [(29467,29467)],op14,op4,op1,window [(2616,2616)],window [(2866,2870)],op3,op19,op3,op2,window [(1029,1058)],op9,op1,op1,op3,window [(929,953)],op1,quadratics [[52646604946812901786,105123639969860446084]],op1,op1,op1,op1,op6,op1,op34,op32,op2,op3,window [(575,582)],op2,window [(563,569)],op1,quadratics [[35403495214691841856,70619044671884335395]],op9,op4,op3,window [(511,515)],op17,op11,op7,op4,window [(428,431)],op3,window [(413,415)],op5,op2,window [(396,398)],op1,op3,window [(388,390)],op1,op26,window [(384,386)],op29,op2,op3,op2,window [(340,341)],op36,window [(335,337)],op222,.skip .q [3,7],op2,op4,window [(104,106)],op13,window [(96,97)],op1,op6,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op1,window [(638176,638176)],op3,op19,op3,op2,op1,window [(1692,1692)],window [(1773,1774)],op3,window [(1440,1496)],op1,op1,op1,op1,op1,op34,op32,op2,op3,window [(737,748)],op1,op2,window [(717,727)],op1,op4,op3,window [(634,642)],op1,op17,op11,op7,op4,window [(512,515)],op3,window [(490,494)],op1,op5,op2,window [(466,469)],op1,op3,window [(455,458)],op26,window [(450,453)],op29,op2,op3,op2,window [(391,392)],op36,window [(385,386)],op5,window [(366,367)],op1,op6,op22,op3,op48,op70,op4,op13,op2,op3,op2,op3,op2,op28,op2]
def states33 : List Cell := [cell 159 262 266 3 4 4 [63],cell 166 170 174 3 4 4 [63,65,66,67],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block33 : Covers states32 states33 :=
  Covers.ofReplay (code := steps33) (by rfl)

private def steps34 : List Step := [op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op1,window [(3042,3042)],window [(3234,3235)],op2,op1,window [(2727,2727)],window [(2877,2878)],op4,op3,window [(1828,1889)],op1,.composite .r 43,op1,op1,op1,op1,op17,op11,op7,op4,window [(1081,1098)],op1,op3,window [(991,1005)],op5,op2,window [(897,907)],op1,op6,op3,window [(857,867)],op1,quadratics [[229697125037454253126,458592193527720938521]],op1,op26,window [(839,848)],op1,quadratics [[226507017508693929128,452206184511563484345]],op29,op2,op3,op2,window [(655,659)],op36,window [(638,642)],op1,op5,window [(588,591)],op22,op3,op2,window [(539,541)],op4,window [(530,532)],op30,window [(517,519)],op8,window [(501,503)],op1,op6,op15,window [(491,492)],op1,quadratics [[234895617416936227222,468361933694541003197]],op2,window [(481,482)],op4,op35,window [(465,467)],op1,op6,op2,window [(455,456)],op38,op10,window [(440,441)],op9,op3,window [(429,430)],op12,op84,op95,op13,window [(114,116)],op2,window [(103,105)],op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op1,window [(3109,3109)],quadratics [[2551930810195861082587,5101402503331633749742]],window [(3256,3257)],op1,op6,op3,op1,window [(2466,2466)],window [(2553,2554)],op5,op2,window [(1954,2005)],op1,op1,op3,window [(1777,1818)],op1,op1,op1,op26,window [(1702,1739)],op1,op1,op1,op1,op29,op2,op3,op2,window [(1083,1095)],op1,op36,window [(1038,1049)],op5,window [(913,920)],op22,op3,op2,window [(800,805)],op4,window [(779,784)],op62,op30,window [(752,756)],op8,window [(719,723)],op1,quadratics [[519733852413790999713,1037305333885839816633]],op15,window [(697,701)],op2,window [(677,681)],op4,op35,window [(648,651)],op2]
def states34 : List Cell := [cell 167 795 798 3 4 4 [63],cell 167 802 806 3 4 4 [63],cell 178 182 186 3 4 4 [63,65,66],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block34 : Covers states33 states34 :=
  Covers.ofReplay (code := steps34) (by rfl)

private def steps35 : List Step := [window [(627,629)],op38,op10,window [(599,601)],op1,quadratics [[557042772879785931980,1111305124095196091879]],op1,op6,op3,window [(579,581)],op12,op3,op21,op2,op4,op20,window [(530,532)],op2,op3,op2,op37,window [(507,508)],op31,.prime .p [7,3,5],.skip .q [7,3,5],op2,window [(113,114)],op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op1,window [(8360,8360)],window [(9140,9146)],op36,op1,window [(6268,6268)],window [(6685,6687)],op5,op1,window [(3427,3427)],window [(3538,3538)],op22,op3,op2,window [(2240,2283)],op1,op1,op1,op1,op4,window [(2090,2125)],op1,op1,op30,window [(1903,1931)],op1,op1,op6,op8,window [(1707,1729)],op1,op1,op1,op15,window [(1589,1607)],op9,op1,op1,op2,window [(1489,1505)],op1,quadratics [[2906578526303100041606,5807309705357679757983]],op4,op35,window [(1353,1366)],op2,window [(1265,1275)],op38,op10,window [(1158,1166)],op3,window [(1085,1092)],op1,op12,op3,op21,op2,op4,op20,window [(925,930)],op1,op2,op3,op2,op37,window [(858,861)],op1,op31,op2,window [(798,800)],op49,window [(787,790)],op2,window [(768,770)],op1,op4,window [(758,761)],op54,window [(745,747)],op3,op55,op5,op42,window [(677,678)],op14,window [(662,663)],op4,window [(654,655)],op3,op5,op40,op33,window [(624,625)],op4,op3,window [(611,612)],op5,window [(609,610)],op48,op70,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2]
def states35 : List Cell := [cell 195 466 470 3 4 4 [63],cell 202 206 210 3 4 4 [63,65,66],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block35 : Covers states34 states35 :=
  Covers.ofReplay (code := steps35) (by rfl)

private def steps36 : List Step := [op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op1,window [(235098,235098)],op12,op3,op21,op2,op4,op20,op1,window [(6149,6149)],window [(6342,6343)],op2,op3,op2,op37,window [(4033,4109)],op1,op1,op1,op1,op1,op1,op31,op2,window [(2982,3020)],op49,window [(2841,2875)],op1,op1,op2,window [(2601,2628)],op1,op4,window [(2498,2523)],op1,op54,window [(2360,2382)],op1,op1,op1,op3,op55,op5,op42,window [(1787,1798)],op1,quadratics [[21567678961459029641998,43099193710741690442177]],op1,op14,window [(1689,1698)],op4,window [(1636,1645)],op1,op3,op5,op40,op33,window [(1463,1469)],op4,op3,window [(1394,1399)],op1,op6,op5,window [(1383,1388)],op15,op2,op3,window [(1305,1310)],op58,op12,window [(1247,1251)],op1,op3,window [(1210,1213)],op2,op11,op4,window [(1169,1173)],op3,op59,op2,op7,op45,op51,window [(1065,1067)],op57,op43,window [(1025,1027)],op13,window [(1005,1007)],op24,op18,op2,op16,window [(961,963)],op5,op2,window [(939,940)],op52,op2,window [(921,923)],op60,window [(915,917)],op50,op61,window [(884,885)],op3,op53,window [(867,869)],op3,op2,op3,window [(850,851)],op10,op44,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4]
def states36 : List Cell := [cell 203 718 722 3 4 4 [63],cell 206 210 214 3 4 4 [63,65,66],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block36 : Covers states35 states36 :=
  Covers.ofReplay (code := steps36) (by rfl)

private def steps37 : List Step := [op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op1,window [(51856,51856)],window [(64833,64897)],op1,op1,op3,op55,op5,op42,op1,window [(6451,6451)],quadratics [[304232297423892500590529,608323197160639576384280]],window [(6593,6594)],op14,op1,window [(5329,5329)],window [(5422,5422)],op4,window [(4838,4913)],op1,op1,op1,op68,op1,op1,op3,op5,op40,op33,window [(3584,3622)],op1,op68,op1,op4,op3,window [(3195,3224)],op1,op1,op1,op5,window [(3140,3167)],op1,op6,op15,op2,op3,window [(2767,2787)],op1,quadratics [[90681627627242799194873,181265017980273679973878]],op58,op12,window [(2517,2533)],op1,op3,window [(2370,2384)],op1,op1,op1,op1,op2,op11,op4,window [(2220,2232)],op3,op59,op2,op7,op45,op51,window [(1871,1879)],op1,op1,op6,op57,op43,window [(1751,1757)],op1,op13,window [(1693,1699)],op1,op6,op24,op18,op2,op16,window [(1574,1578)],op5,op2,window [(1515,1519)],op52,op2,window [(1469,1473)],op60,window [(1455,1458)],op50,op61,window [(1377,1380)],op3,op53,window [(1337,1340)],op3,op2,op3,window [(1296,1298)],op10,op63,window [(1267,1270)],op2,op3,window [(1229,1231)],op1,quadratics [[66707148415567705582250,133251732192788305798381]],op2,window [(1224,1227)],op64,op2,window [(1190,1192)],op3,window [(1182,1184)],op2,window [(1179,1181)],op65,window [(1172,1174)],op2,window [(1139,1140)],op56,window [(1132,1134)],op47,op13,window [(1106,1107)],op2,window [(1095,1096)],op27,window [(1089,1091)],op14,window [(1081,1083)],op66,window [(1074,1075)],op2,op7,op11,op67,window [(1038,1039)],op5,op71,op2,op48,op70,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3]
def states37 : List Cell := [cell 207 398 402 3 4 4 [63],cell23,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block37 : Covers states36 states37 :=
  Covers.ofReplay (code := steps37) (by rfl)

private def steps38 : List Step := [op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op1,window [(61442,61442)],window [(76217,76282)],op1,op1,op1,op3,op5,op40,op33,op1,window [(11296,11296)],window [(11679,11681)],op1,op6,op4,op3,op1,window [(8164,8164)],window [(8354,8355)],op5,op1,window [(7812,7812)],window [(7984,7985)],op15,op2,op3,op1,window [(5849,5849)],window [(5941,5941)],op58,op12,window [(4836,4896)],op1,op1,op1,op3,window [(4322,4368)],op1,op1,op1,op2,op11,op4,window [(3847,3882)],op1,quadratics [[228619333144225508076533,457060495701340939750156]],op1,op1,op1,op3,op59,op2,op7,op45,op51,window [(2909,2926)],op57,op43,window [(2629,2642)],op13,window [(2500,2512)],op1,op24,op18,op2,op16,window [(2248,2258)],op1,op5,op2,window [(2130,2138)],op52,op2,window [(2040,2047)],op60,window [(2013,2020)],op50,op61,window [(1867,1872)],op1,quadratics [[119623467410890667687527,239054930072262132423674]],op3,op53,window [(1794,1799)],op3,op2,op3,window [(1721,1725)],op1,quadratics [[117857462493792404102444,235509724186404395803872]],op1,op10,op63,window [(1671,1675)],op2,op3,window [(1604,1608)],op2,window [(1597,1601)],op1,quadratics [[118150077994035105853982,236078492198355076184583]],op1,op6,op64,op2,window [(1539,1542)],op3,window [(1527,1530)],op2,window [(1521,1524)],op1,op65,window [(1509,1512)],op2,window [(1455,1457)],op56,window [(1444,1447)],op1,op6,op47,op13,window [(1401,1404)],op2,window [(1384,1386)],op27,window [(1375,1377)],op14,window [(1362,1365)],op66,window [(1350,1352)],op2,op7,op11]
def states38 : List Cell := [cell 207 1966 1970 3 4 4 [63],cell23,cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block38 : Covers states37 states38 :=
  Covers.ofReplay (code := steps38) (by rfl)

private def steps39 : List Step := [op67,window [(1294,1296)],op5,op71,op2,op4,window [(1246,1247)],op3,window [(1237,1238)],op17,window [(1234,1235)],op3,window [(1220,1221)],op24,op10,op3,op12,window [(1193,1194)],op1,quadratics [[147880629265035158326093,295390015225168477647182]],op3,op18,op73,op2,window [(1150,1151)],op1,op6,op3,op2,op7,op4,window [(1132,1133)],op20,window [(1126,1127)],op21,op44,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op1,window [(48156,48156)],window [(53258,53274)],op1,op13,op1,window [(24813,24813)],window [(26064,26068)],op24,op18,op2,op16,op1,window [(11758,11758)],window [(12014,12015)],op5,op2,op1,window [(9104,9104)],window [(9251,9251)],op52,op2,op1,window [(7670,7670)],window [(7771,7771)],op60,op1,window [(7295,7295)],window [(7385,7385)],op50,op61,window [(5685,5736)],op1,op1,op1,op3,op53,window [(5064,5103)],op1,op1,op9,op3,op2,op3,window [(4519,4550)],op1,quadratics [[875686337173437124141490,1750791642594916030530521]],op68,op1,op1,op6,op1,op10,op63,window [(4193,4218)],op1,op1]
def states39 : List Cell := [cell 215 1706 1710 3 4 4 [63],cell 218 222 226 3 4 4 [63,65,66],cell1,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block39 : Covers states38 states39 :=
  Covers.ofReplay (code := steps39) (by rfl)

private def steps40 : List Step := [op2,op3,window [(3796,3815)],op1,op2,window [(3757,3776)],op1,op64,op2,window [(3448,3464)],op1,op3,window [(3388,3403)],op1,op2,window [(3359,3373)],op1,quadratics [[628980799562305195871193,1257400206091409702061199]],op1,op1,op6,op65,window [(3302,3316)],op1,op2,window [(3052,3064)],op56,window [(3008,3019)],op47,op13,window [(2828,2837)],op1,op6,op2,window [(2756,2765)],op27,window [(2722,2731)],op1,op6,op14,window [(2673,2681)],op66,window [(2627,2634)],op2,op7,op11,op67,window [(2423,2430)],op1,quadratics [[502915580894642226645330,1005209017448153180896917]],op5,op71,op2,op4,window [(2259,2264)],op3,window [(2230,2234)],op17,window [(2220,2225)],op3,window [(2174,2179)],op24,op10,op3,op12,window [(2091,2095)],op3,op18,op73,op2,window [(1962,1965)],op3,op2,op7,op4,window [(1912,1915)],op1,op20,window [(1894,1897)],op21,op8,window [(1855,1857)],op75,op3,window [(1783,1785)],op1,quadratics [[512194998916510768114367,1023529180201668796129111]],op76,window [(1778,1781)],op16,op19,op7,op41,window [(1703,1705)],op46,window [(1691,1693)],op80,window [(1675,1677)],op2,op27,window [(1645,1647)],op4,window [(1634,1636)],op3,window [(1624,1625)],op5,op85,op10,window [(1590,1592)],op86,op3,window [(1547,1548)],op2,window [(1544,1545)],op4,op3,op5,window [(1527,1528)],op2,op3,op2,window [(1510,1512)],op77,op3,op5,window [(1487,1488)],op87,window [(1479,1481)],op41,op72,op16,window [(1426,1427)],op1,op6,op88,op48,.prime .p [5,3,7,11,3,5],op48,op221,op44,.prime .p [3,11,5,3],op44,op108,op222,op48,.prime .p [13,3],op84,op44,.prime .p [3,5,11,3],op44,op48,op44,.prime .p [3,7,5,3,11],.prime .p [3,5,7,3,13],op48,op44,op48,op84,op44,.prime .p [3,5,13,3],.prime .p [11,3],op44,op3,op0,window [(10,10)],op0,window [(2314,2314)],op2,op0,op0,window [(13,13)],op0,window [(122,122),(16,16)],window [(20,25)],op23,op0,op3,window [(17,17)],quadratics [[27217435,51079414]],op2,window [(22,23)],op3,window [(38,39)],op2,op4,op3,window [(488,488)],op5,op2,op3,op0,op0]
def states40 : List Cell := [cell 7 23 26 9 3 4 [94],cell 7 23 26 10 3 4 [94],cell 7 26 30 6 3 4 [85,94,103,112],cell24,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block40 : Covers states39 states40 :=
  Covers.ofReplay (code := steps40) (by rfl)

private def steps41 : List Step := [window [(83,83)],quadratics [[45645627173,89915441986]],op0,window [(915,915)],op2,op0,window [(15,15)],op3,window [(19,19)],op2,op0,window [(25,25)],op23,op0,op4,op3,op5,window [(51,51)],op2,op3,op2,op7,op4,op3,op5,window [(271,271)],op2,op3,op8,window [(982,982)],op4,op0,window [(75,75)],op0,window [(423,423)],op3,op5,op2,window [(39,52)],op0,op0,op0,op0,op0,op0,op0,op39,op3,window [(43,61)],op0,op0,op0,op0,op39,op0,op0,op0,op0,op2,window [(45,65)],op0,op0,op39,op0,op0,op0,op7,window [(49,75)],op39,op0,op0,op0,op0,op0,op4,op3,window [(61,111)],op0,op0,op0,op0,op9,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,quadratics [[132929485220896279,262266860411966720]],op5,op2,window [(69,143)],op0,op0,op9,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op3,op8,op2,op0,op0,window [(142,212)],op9,op0,op0,op0,op0,op0,op0,op0,op23,op0,op0,op0,op0,op0,op6,op0,op0,op0,op4,op0,op0,op0,window [(156,156)],window [(192,243)],op0,op23,op0,op0,op9,op13,op0,op0,op0,window [(178,178)],window [(228,302)],op9,op0,op0,op0,op0,op0,op0,op0,op23,op0,op2,op3,op0,op0,window [(234,234)],op0,window [(327,327)],window [(447,505)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0]
def states41 : List Cell := [cell 7 203 1007 18 3 4 [112],cell 7 206 210 10 3 4 [112],cell24,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block41 : Covers states40 states41 :=
  Covers.ofReplay (code := steps41) (by rfl)

private def steps42 : List Step := [op0,op0,op0,op2,op3,op2,op0,op0,window [(281,281)],op0,window [(429,429)],op0,window [(660,660)],window [(725,794)],op9,op0,op0,op0,op0,op0,op28,op2,op0,op0,window [(443,443)],op0,window [(965,965)],op0,window [(4483,4483)],op0,window [(11423,11423)],quadratics [[6525165254207710709671,13048630923688983741680]],op7,op0,op0,window [(496,496)],op0,window [(1254,1254)],op3,op25,op3,op5,op0,op0,window [(989,989)],op8,op2,op0,op0,window [(1901,1901)],op14,op0,op0,window [(2633,2633)],op4,op0,op0,window [(5774,5774)],op3,op19,op3,op2,op0,op3,op34,op0,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op44,op2,window [(9,9)],op9,op3,op0,window [(54,54)],window [(20,34),(13,16)],op0,op9,op0,op0,op0,quadratics [[411553490207,785924844806]],op2,op0,window [(18,18)],op0,window [(68,68)],op3,op0,window [(28,28)],op0,window [(61,61),(21,21)],quadratics [[143113144932,279693164587]],op0,window [(1007,1007),(32,32)],window [(33,34)],op2,op0,window [(62,62),(34,34)],window [(24,43)],op9,op0,op0,op0,op0,op0,op6,op4,op0,window [(138,138),(25,25)],op0,window [(623,623)],op3,op0,window [(87,87),(32,32)],op5,op0,window [(108,108),(35,35)],op0,op2,op3,window [(646,646)],op2,op7,window [(57,57)],op4,window [(67,67)],op3,op5,window [(80,80)],op2,op3,window [(98,98)]]
def states42 : List Cell := [cell 11 146 150 5 3 4 [82],cell 11 74 78 6 3 4 [87,92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block42 : Covers states41 states42 :=
  Covers.ofReplay (code := steps42) (by rfl)

private def steps43 : List Step := [op8,op2,window [(114,114)],op4,op13,op2,window [(157,157)],op3,window [(167,167)],quadratics [[1454175763859,2885073284018]],op2,op3,window [(185,185)],op2,window [(191,191)],op28,op2,op7,window [(270,270)],op3,op25,op3,op5,op8,op2,window [(453,453)],op14,window [(486,486)],op4,op3,op19,op3,op2,window [(797,797)],op3,window [(870,870)],op34,window [(910,910)],op32,window [(1229,1229)],quadratics [[337037926314277,673542839945735]],op2,window [(1788,1788)],op3,window [(2081,2081)],op2,window [(2261,2261)],op4,window [(2721,2721)],op3,window [(3844,3844)],op17,op11,window [(16430,16430)],op2,op3,op0,window [(77,78)],op2,op0,window [(85,85)],op7,window [(49,49)],op4,op0,window [(135,135)],window [(55,55)],op3,op5,op2,window [(69,71)],op0,op0,op0,op6,op0,op3,op0,window [(380,380)],window [(73,75)],op8,op0,window [(445,445)],op2,op0,window [(821,821)],quadratics [[528152792566308,1054628398119632]],window [(81,84)],op4,op13,op2,op3,window [(103,110)],op2,op3,op2,op0,op28,op2,op7,window [(133,147)],op0,op0,op3,op25,window [(141,158)],op0,op0,op0,op6,op0,op3,op5,op8,window [(159,181)],op0,op0,op0,op0,op0,op6,op2,op14,op4,window [(175,203)],op0,op0,op0,op0,op3,op19,window [(183,214)],op0,op0,op0,op0,op0,op3,op2,op3,window [(199,237)],op0,op0,op39,op0,op0,op0,op0,op34,op32,window [(213,258)],op39,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op2,window [(225,276)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op3,op2,window [(231,286)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op4]
def states43 : List Cell := [cell 11 478 482 8 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block43 : Covers states42 states43 :=
  Covers.ofReplay (code := steps43) (by rfl)

private def steps44 : List Step := [op3,op17,window [(243,305)],op0,op0,quadratics [[290448456937479258,577454674208478992]],op0,op0,op0,op0,op0,op0,op0,op0,op11,window [(253,321)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op7,window [(259,331)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op4,window [(265,341)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,quadratics [[388133323423746056435,772831927938844079646]],op3,op5,op2,op0,window [(290,365)],op0,op0,op0,op0,op0,op0,op0,quadratics [[18886319494413071014,37613056922450904004]],op0,op0,op3,op0,window [(294,372)],op0,op0,op0,op0,op0,op0,op0,op26,op29,op2,op0,op0,window [(323,323)],window [(403,419)],op0,op0,op6,op0,op0,op3,op0,op0,window [(327,327)],window [(410,426)],op0,op0,op0,quadratics [[845031063430452115317,1684069163582185988090]],op2,op36,op5,op22,op0,op0,window [(356,356)],window [(457,477)],op0,quadratics [[46732175776838728004,93158954596782574307]],op0,op0,op0,op3,op0,op0,window [(368,368)],window [(476,497)],op0,op0,op0,op0,op2,op0,op0,window [(370,370)],window [(479,501)],op0,quadratics [[55039063463299273331,109734895847712987588]],op0,op0,op4,op0,op0,window [(374,374)],window [(487,509)],op0,quadratics [[58196638915875813894,116036293323099745465]],op0,op0,op0,op30,op0,op0,window [(381,381)],window [(498,522)],op0,op8,op15,op2,op0,op0,window [(404,404)],window [(538,565)],op0,op0,op4,op35,op0,op0,window [(415,415)],window [(558,588)],op0,op0,op2,op38,op10,op3,op0,op0,window [(450,450)],window [(622,659)],op0,op0,op0,quadratics [[3610670938934283042092,7204652090285164611011]],op12,op0,op0,window [(452,452)],window [(627,664)],op0,op0,op0,op0,op3,op0,op0,window [(464,464)],window [(649,689)],op0,op21,op2]
def states44 : List Cell := [cell 11 886 890 8 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block44 : Covers states43 states44 :=
  Covers.ofReplay (code := steps44) (by rfl)

private def steps45 : List Step := [op4,op20,op0,op0,window [(485,485)],window [(691,737)],op0,op0,op2,op0,op0,window [(494,494)],window [(710,758)],op0,op0,op0,op0,op0,op0,op0,op3,op0,op0,window [(499,499)],window [(720,769)],op0,op0,op0,op0,op0,op0,op0,op6,op2,op0,op0,window [(501,501)],window [(725,775)],op0,op0,op0,op0,op0,op0,op0,op0,quadratics [[157172266802812455318463,313736128971782485000620]],op37,op0,op0,window [(506,506)],window [(734,786)],op0,op0,op0,op0,op0,quadratics [[6330131584786432280176,12635633134077480310650]],op0,op0,op31,op0,op0,window [(520,520)],window [(765,821)],op0,op0,op0,op0,op0,op0,op0,op0,op6,op0,op2,op0,op0,window [(529,529)],op141,window [(785,845)],op0,op0,op0,op0,op49,op0,op0,window [(534,534)],window [(796,857)],op0,op0,op0,op0,op0,op0,op2,op4,op0,op0,window [(548,548)],window [(828,894)],op0,op0,op0,op0,op54,op3,op55,op5,op0,op0,window [(594,594)],op0,window [(936,936)],window [(993,1022)],op0,op0,op42,op0,op0,window [(601,601)],op0,window [(954,954)],window [(1013,1043)],op0,op0,op0,op0,quadratics [[395809521615866639742196,790478390627422684806430]],op14,op4,op3,op0,op0,window [(628,628)],op0,window [(1023,1023)],window [(1092,1126)],op23,op0,op0,op0,op0,op5,op40,op0,op0,window [(637,637)],op0,window [(1049,1049)],window [(1121,1158)],op0,op0,op0,quadratics [[542157823194189477745469,1082907455736292984577262]],op33,op4,op3,op0,op0,window [(664,664)],op0,window [(1124,1124)],window [(1208,1250)],op0,op0,op0,op0,op0,op5,op15,op2,op3,op58,op0,op0,window [(689,689)],op0,window [(1197,1197)],window [(1292,1341)],op0,op62,op12,op3,op2,op0,op0,window [(719,719)],quadratics [[16791206957642965778,33512587388242987458]],op0,window [(1290,1290)]]
def states45 : List Cell := [cell 11 1287 1290 14 3 4 [92],cell 11 1294 1298 8 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block45 : Covers states44 states45 :=
  Covers.ofReplay (code := steps45) (by rfl)

private def steps46 : List Step := [window [(1401,1458)],op0,op0,op0,op0,op0,op0,op0,quadratics [[1065524294194333389254532,2128848627326705072857061]],op11,op0,op0,window [(724,724)],op0,window [(1306,1306)],window [(1420,1479)],op0,op0,op0,op0,op0,op0,op0,quadratics [[1108725736187138322878391,2215193396119485354284718]],op4,op3,op59,op0,op0,window [(742,742)],op0,window [(1364,1364)],window [(1489,1554)],op0,op0,op0,op0,op2,op7,op45,op51,op57,op43,op0,op0,window [(803,803)],op0,window [(1586,1586)],op0,window [(1757,1757)],window [(1836,1849)],op0,op0,op13,op0,op0,window [(815,815)],op0,window [(1637,1637)],op0,window [(1820,1820)],window [(1905,1918)],op9,op0,op24,op18,op2,op0,op0,window [(841,841)],op0,window [(1744,1744)],op0,window [(1954,1954)],window [(2052,2067)],op0,op16,op0,op0,window [(847,847)],op0,window [(1766,1766)],op0,window [(1982,1982)],window [(2083,2099)],op0,op0,op5,op2,op0,op0,window [(865,865)],op0,window [(1848,1848)],op0,window [(2085,2085)],window [(2197,2215)],op0,op52,op2,op0,op0,window [(880,880)],op0,window [(1921,1921)],op112,op0,window [(2178,2178)],window [(2301,2321)],op0,op60,op0,op0,window [(886,886)],op0,window [(1946,1946)],op0,window [(2211,2211)],window [(2338,2357)],op0,op0,op0,quadratics [[100960834745064732393692159,201792947963900738463270868]],op68,op0,op0,op6,op50,op61,op0,op0,window [(917,917)],op0,window [(2106,2106)],op0,window [(2419,2419)],window [(2572,2596)],op0,op0,op0,op0,op3,op53,op0,op0,window [(936,936)],op0,window [(2206,2206)],op0,window [(2552,2552)],window [(2723,2750)],op0,op0,op0,op0,op0,quadratics [[3797632925089937077739696174,7591124486144792801916305464]],op3,op0,op0,window [(949,949)],op0,window [(2282,2282)],op0,window [(2654,2654)],window [(2839,2869)],op0,op0,op2,op0,op0,window [(952,952)],op0,window [(2297,2297)],op0,window [(2675,2675)],window [(2863,2893)],op0,op0,op3,op10,op63,op2,op0,op0,window [(992,992)],op0,window [(2547,2547)],op0,window [(3020,3020)],window [(3262,3301)],op3]
def states46 : List Cell := [cell 11 1718 1722 8 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block46 : Covers states45 states46 :=
  Covers.ofReplay (code := steps46) (by rfl)

private def steps47 : List Step := [op2,op64,op0,op0,window [(1006,1006)],op0,window [(2638,2638)],op0,window [(3149,3149)],window [(3414,3456)],op0,op0,op0,op2,op0,op0,window [(1025,1025)],op0,window [(2774,2774)],op0,window [(3344,3344)],window [(3644,3692)],op0,op0,op0,op0,quadratics [[317693885061124059148194150,635128711033588143894114559]],op3,op2,op65,op0,op2,op0,window [(1066,1066)],op0,window [(3098,3098)],op0,window [(3826,3826)],window [(4224,4289)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op0,op6,op0,op56,op47,op0,window [(1083,1083)],op0,window [(3242,3242)],op0,window [(4049,4049)],quadratics [[676745745272534658899382,1352990366294913949871499]],window [(4497,4571)],op0,op0,op0,op0,op0,op13,op0,window [(1097,1097)],op0,window [(3370,3370)],op0,window [(4251,4251)],op0,window [(4747,4747)],window [(4803,4829)],op0,op0,op2,op0,window [(1108,1108)],op0,window [(3478,3478)],op0,window [(4423,4423)],op0,window [(4963,4963)],window [(5025,5053)],op0,op27,op14,op66,op0,window [(1131,1131)],op0,window [(3709,3709)],quadratics [[24428546669522677440671,48837352977354749772753]],op0,window [(4804,4804)],op0,window [(5447,5447)],window [(5521,5556)],op0,op2,op7,op0,window [(1156,1156)],op0,window [(3997,3997)],op0,window [(5299,5299)],op0,window [(6092,6092)],window [(6185,6229)],op0,op0,op0,op0,op0,op0,op0,op6,op0,op0,op11,op67,op5,op0,window [(1185,1185)],op0,window [(4359,4359)],op0,window [(5954,5954)],op0,window [(6975,6975)],window [(7097,7154)],op0,op0,op71,op0,window [(1193,1193)],op0,window [(4477,4477)],op0,window [(6177,6177)],op0,window [(7283,7283)],quadratics [[64396087377176982273495081,128765656910955621529412223]],window [(7416,7479)],op0,op0,op0,op0,op0,op0,op2,op0,window [(1210,1210)],op0,window [(4730,4730)],op0,window [(6668,6668)],op0,window [(7976,7976)],window [(8135,8211)],op0,op0,op4,op3,op17,op3,op0,window [(1242,1242)],op0,window [(5255,5255)],op0,window [(7762,7762)],op0,window [(9593,9593)],op0,window [(9824,9824)],window [(9920,9934)],op0,op24,op0,window [(1245,1245)],op0,window [(5308,5308)],op0,window [(7877,7877)]]
def states47 : List Cell := [cell 11 2067 15755 15 3 4 [92],cell 11 2067 2070 16 3 4 [92],cell 11 2078 2082 10 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block47 : Covers states46 states47 :=
  Covers.ofReplay (code := steps47) (by rfl)

private def steps48 : List Step := [quadratics [[3234542555323735845103273,6467853721617424527551799]],op0,window [(9768,9768)],op0,window [(10009,10009)],window [(10108,10123)],op0,op10,op0,window [(1254,1254)],op0,window [(5470,5470)],op0,window [(8240,8240)],op0,window [(10332,10332)],op0,window [(10601,10601)],quadratics [[3703724564747957188006570259,7406401210894582136185236392]],window [(10713,10730)],op0,op3,op12,op0,window [(1271,1271)],op0,window [(5819,5819)],op62,op0,window [(9059,9059)],op0,window [(11654,11654)],op0,window [(11998,11998)],window [(12141,12163)],op0,op0,op0,op0,op0,op0,op3,op18,op0,window [(1289,1289)],op0,window [(6207,6207)],op0,window [(10035,10035)],op0,window [(13321,13321)],op0,window [(13772,13772)],window [(13961,13989)],op73,op2,op0,window [(1324,1324)],op0,window [(7125,7125)],op0,window [(12675,12675)],op0,window [(18410,18410)],op0,window [(19283,19283)],window [(19656,19711)],op0,op0,op0,op0,op3,op2,op7,op4,op20,op0,window [(1357,1357)],op0,window [(8189,8189)],op0,window [(16485,16485)],op0,window [(27714,27714)],op0,window [(29740,29740)],op0,window [(30636,30636)],window [(30728,30771)],op0,op21,op0,window [(1369,1369)],op0,window [(8646,8646)],op0,window [(18448,18448)],op0,window [(33750,33750)],op0,window [(36803,36803)],op0,window [(38184,38184)],window [(38328,38395)],op0,op0,op0,op0,op0,op0,op8,op0,window [(1378,1378)],op0,window [(9019,9019)],op0,window [(20232,20232)],op0,window [(40241,40241)],op0,window [(44657,44657)],quadratics [[76758691890283484660570625554,153512227628812982357619829438]],op0,window [(46708,46708)],op0,window [(46924,46924)],window [(47010,47023)],op75,op3,op76,op0,window [(1424,1424)],op0,window [(11400,11400)],op0,window [(38056,38056)],op0,window [(587943,587943)],op16,op0,window [(1439,1439)],quadratics [[219420369664250810278,438384219324863194877]],op0,window [(12458,12458)],op0,window [(53119,53119)],op19,op0,window [(1451,1451)],quadratics [[226169748844518802567,451872821815522383593]],op0,window [(13441,13441)],op0,window [(77182,77182)],op7,op41,op46,op80,op0,window [(1498,1498)],op0,window [(18839,18839)],op2,op0,window [(1516,1516)],op0,window [(22296,22296)],op27,op0,window [(1523,1523)],quadratics [[269098004342587056152,537666973789635881322]],op0,window [(23729,23729)],op4,op3,op5,op85,op10,op0,window [(1573,1573)],op0,window [(47378,47378)],op86,op0,window [(1589,1589)],op0,window [(67787,67787)],op3,op2,op4,op0,window [(1627,1628)]]
def states48 : List Cell := [cell 11 2578 2582 10 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block48 : Covers states47 states48 :=
  Covers.ofReplay (code := steps48) (by rfl)

private def steps49 : List Step := [op3,op5,op2,op3,op2,op77,op0,window [(1666,1666)],op3,op5,op87,op41,op72,op16,op88,op0,window [(1789,1789)],quadratics [[477934303700264879712,955068577061514018985]],op43,op0,window [(1819,1819)],op89,op0,window [(1836,1836)],op2,op3,op0,window [(1867,1867)],quadratics [[555720264816222238570,1110549118838602076686]],op2,op0,window [(1870,1870)],op4,op20,op0,window [(1887,1887)],op2,op0,window [(1901,1901)],quadratics [[592385310203100151106,1183837376338072545375]],op3,op0,window [(1908,1908)],op74,op81,op12,op0,window [(1943,1943)],op3,op2,op0,window [(1964,1964)],op3,op0,window [(1971,1971)],op2,op4,op96,op97,op0,window [(2013,2013)],op46,op0,window [(2034,2034)],op98,op0,window [(2049,2049)],op8,op0,window [(2070,2070)],op2,op4,op13,op2,op0,window [(2114,2114)],op99,op0,window [(2121,2121)],op2,op92,op0,window [(2143,2143)],quadratics [[900753785052665430959,1800248645819226846217]],op2,op7,op0,window [(2176,2176)],op3,op2,op4,op0,window [(2198,2198)],op3,op0,window [(2209,2209)],op5,op0,window [(2213,2213)],op100,op101,op18,op2,op0,window [(2292,2292)],op3,op102,op0,window [(2304,2304)],op2,op3,op0,window [(2357,2357)],quadratics [[1252014112451999801005,2502437136721862519734]],op47,op0,window [(2361,2361)],op104,op0,window [(2380,2380)],op3,op22,op105,op0,window [(2427,2427)],op5,op24,op0,window [(2455,2455)],op8,op113,op0,window [(2479,2479)],op15,op2,op0,window [(2527,2527)],op3,op78,op0,window [(2539,2539)],op17,op0,window [(2563,2563)],op114,op106,op115,op116,op0,window [(2657,2657)],op5,op2,op0,window [(2699,2699)],op3,op0,window [(2707,2707)],op2,op3,op10,op0,window [(2724,2724)],op117,op11,op0,window [(2770,2770)],op27,op0,window [(2783,2783)],op62,op118,op3,op119,op0,window [(2839,2839)],op3,op120,op4,op13,op0,window [(2939,2939)],quadratics [[2646496655933084949277,5290295772109273099451]],op18,op0,window [(2957,2957)],op2,op0,window [(2970,2970)],op3,op2,op0,window [(2983,2983)]]
def states49 : List Cell := [cell 11 4006 4010 10 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block49 : Covers states48 states49 :=
  Covers.ofReplay (code := steps49) (by rfl)

private def steps50 : List Step := [op16,op5,op0,window [(3010,3010)],op82,op0,window [(3024,3024)],op3,op103,op0,window [(3051,3051)],op121,op122,op0,window [(3105,3105)],op4,op131,op0,window [(3142,3142)],op3,op0,window [(3170,3170)],op2,op3,op0,window [(3184,3184)],op10,op0,window [(3189,3189)],op91,op3,op142,op3,op5,op2,op3,op0,window [(3311,3311)],op42,op0,window [(3316,3316)],op79,op0,window [(3340,3340)],op143,op144,op0,window [(3403,3403)],op2,op109,op0,window [(3472,3472)],op16,op145,op0,window [(3507,3507)],op3,op2,op45,op0,window [(3562,3562)],op146,op3,op2,op0,window [(3628,3628)],op147,op0,window [(3638,3638)],op5,op0,window [(3659,3659)],quadratics [[5448033812806098206075,10891606904360096759293]],op93,op0,window [(3674,3674)],op2,op123,op3,op0,window [(3731,3731)],op148,op4,op0,window [(3794,3794)],op3,op0,window [(3810,3810)],op5,op2,op14,op0,window [(3842,3842)],op149,op0,window [(3858,3858)],op5,op0,window [(3896,3896)],op2,op0,window [(3912,3912)],op3,op8,op0,window [(3928,3928)],op2,op4,op150,op33,op132,op28,op0,window [(4038,4038)],op2,op7,op151,op0,window [(4105,4105)],op110,op8,op2,op0,window [(4179,4179)],op152,op0,window [(4191,4191)],op153,op0,window [(4266,4266)],op12,op0,window [(4318,4318)],op154,op2,op4,op3,op5,op0,window [(4407,4407)],op155,op156,op3,op0,window [(4528,4528)],op157,op0,window [(4534,4534)],op13,op0,window [(4583,4583)],op2,op158,op0,window [(4620,4620)],op159,op22,op3,op2,op79,op0,window [(4752,4752)],op5,op0,window [(4778,4778)],op8,op2,op3,op2,op4,op94,op2,op3,op18,op0,window [(4914,4914)],op10,op0,window [(4933,4933)],quadratics [[14066385502354697098681,28124227941837062950938]],op3,op12,op0,window [(4973,4973)],quadratics [[14421796527401424564270,28834904590170873576432]],op160,op0,window [(5006,5006)],op2,op0,window [(5033,5033)],op161]
def states50 : List Cell := [cell 11 5507 5510 10 3 4 [92],cell 11 5534 5538 10 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block50 : Covers states49 states50 :=
  Covers.ofReplay (code := steps50) (by rfl)

private def steps51 : List Step := [op0,window [(5047,5047)],op162,op0,window [(5094,5094)],op37,op3,op0,window [(5169,5169)],op5,op2,op0,window [(5196,5196)],op3,op163,op0,window [(5217,5217)],op164,op2,op69,op0,window [(5336,5336)],op0,op16,window [(5357,5357)],op5,op2,window [(5407,5407)],op165,op133,op40,window [(5516,5516)],op14,op4,window [(5575,5575)],op124,window [(5597,5597)],op166,op167,window [(5664,5664)],op168,window [(5709,5709)],op2,window [(5762,5762)],op11,op4,window [(5800,5800)],op3,op169,op3,op90,op170,op2,op29,op2,op171,op172,op5,op173,op2,window [(6262,6262)],op4,op174,op25,window [(6387,6387)],op3,window [(6430,6430)],op175,op176,op2,window [(6619,6619)],quadratics [[34263788461368053937410,68512068483339722263552]],op3,op177,window [(6646,6646)],op5,op2,window [(6725,6725)],op178,op4,window [(6797,6797)],op31,op2,op56,op179,window [(6915,6915)],op3,window [(7017,7017)],op2,op3,op180,op181,op3,op5,op8,window [(7283,7283)],quadratics [[45343739574743648296707,90668827395288256638684]],op74,op2,window [(7342,7342)],op4,window [(7361,7361)],op3,window [(7391,7391)],op188,window [(7401,7401)],op2,op134,op3,window [(7540,7540)],op12,op3,op189,op3,op190,op7,op191,op192,window [(7924,7924)],op13,window [(8009,8009)],op2,op3,op2,window [(8085,8085)],op3,op193,window [(8118,8118)],op52,op194,op5,window [(8352,8352)],op50,op3,op2,op4,op3,op5,op195,window [(8558,8558)],op3,window [(8617,8617)],op135,window [(8629,8629)],op12,window [(8699,8699)],quadratics [[75423708403179622596969,150821444015487758443514]],op3,window [(8759,8759)],op196,op197,window [(8831,8831)],op83,window [(8916,8916)],op2,op7,window [(8978,8978)],op125,window [(9015,9015)],op5,op18,window [(9102,9102)],op198,window [(9139,9139)],op182,window [(9241,9241)],quadratics [[89359468445578894826000,178689970952510155556507]],op3,window [(9318,9318)],op2,op199,window [(9356,9356)],op5,op2,op136,window [(9513,9513)],op200,window [(9567,9567)],op201,window [(9633,9633)],op8,window [(9687,9687)],op202,window [(9728,9728)],op203,window [(9769,9769)],op137,op3,window [(9962,9962)],op10,window [(9976,9976)],op204]
def states51 : List Cell := [cell 11 7586 7590 11 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block51 : Covers states50 states51 :=
  Covers.ofReplay (code := steps51) (by rfl)

private def steps52 : List Step := [op2,op41,window [(10175,10175)],op205,window [(10218,10218)],op3,op82,window [(10364,10364)],op206,op2,op3,window [(10572,10572)],op26,op207,window [(10663,10663)],op2,op138,op208,op2,op7,op3,window [(11085,11085)],op2,window [(11101,11101)],op4,window [(11133,11133)],op3,window [(11181,11181)],op209,window [(11197,11197)],op2,op210,window [(11328,11328)],op211,window [(11495,11495)],op212,op3,window [(11785,11785)],op2,window [(11802,11802)],op33,op4,window [(11889,11889)],op3,window [(11942,11942)],op5,op213,op3,window [(12211,12211)],quadratics [[191042562531792608745277,382038269769176880591782]],op5,op214,window [(12284,12284)],op4,window [(12432,12432)],op183,window [(12488,12488)],op3,op24,window [(12620,12620)],op78,op215,window [(12793,12793)],op3,window [(12949,12949)],op2,window [(12969,12969)],op4,window [(13008,13008)],op223,window [(13068,13068)],op2,op3,op224,op230,window [(13454,13454)],op12,window [(13707,13707)],op11,op3,window [(13878,13878)],op139,op3,window [(14009,14009)],op53,window [(14031,14031)],op3,op231,op4,op3,window [(14344,14344)],op51,op3,window [(14481,14481)],op40,window [(14504,14504)],op4,window [(14620,14620)],op13,window [(14690,14690)],op232,window [(14784,14784)],op233,window [(15145,15145)],op3,window [(15269,15269)],quadratics [[342691771941797470627936,685316343037885172828651]],op140,window [(15293,15293)],op30,op8,window [(15519,15519)],op225,window [(15596,15596)],op234,window [(15724,15724)],op27,window [(15959,15959)],op235,window [(16039,16039)],op91,window [(16200,16200)],op3,op236,op5,op2,window [(16725,16725)],op237,window [(16782,16782)],op7,op238,op3,op216,op184,op15,op2,op3,window [(17760,17760)],op2,op239,op3,op240,window [(18265,18265)],op23,op5,window [(18460,18460)],op241,op45,op5,op217,op242,op243,window [(19484,19484)],op3,op2,op4,window [(19881,19881)],op3,op5,window [(20028,20028)],op111,op244,window [(20253,20253)],op4,window [(20443,20443)],quadratics [[713108610433193124940380,1426112816908157070247889]],op245,op246,window [(20792,20792)],op247,window [(21029,21029)],op3,op93,op2,window [(21559,21559)],op248,op249,op250,window [(22197,22197)],op2,op3,window [(22820,22820)],op2,window [(22865,22865)],op4,op3,op251,op2,window [(23423,23423)],op252,window [(23518,23518)],op253]
def states52 : List Cell := [cell 11 9722 9726 11 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block52 : Covers states51 states52 :=
  Covers.ofReplay (code := steps52) (by rfl)

private def steps53 : List Step := [op90,window [(24605,24605)],op11,window [(24864,24864)],op254,op255,window [(25340,25340)],op8,op126,window [(25886,25886)],op218,window [(26167,26167)],op3,op2,window [(26568,26568)],op11,op16,op5,window [(27098,27098)],op22,window [(27279,27279)],op3,window [(27585,27585)],op2,op256,window [(27771,27771)],op8,window [(28213,28213)],op21,op2,window [(28601,28601)],op4,op3,window [(28932,28932)],op257,op3,window [(29337,29337)],op258,op226,window [(29962,29962)],op259,op260,op2,op14,window [(31510,31510)],op37,window [(31742,31742)],op3,window [(32215,32215)],op5,window [(32295,32295)],op21,op8,op261,window [(33031,33031)],op33,window [(34232,34232)],op185,window [(34499,34499)],quadratics [[2469298270804260681528961,4938382561543267698443097]],op2,window [(35137,35137)],op227,window [(35322,35322)],op265,op127,op266,window [(36572,36572)],op267,window [(37175,37175)],op2,window [(38111,38111)],op3,window [(38325,38325)],op2,op268,op269,window [(39995,39995)],op4,window [(40699,40699)],quadratics [[3598451105917645624348973,7196638023429041170421067]],op3,op270,op7,window [(42174,42174)],op4,window [(42557,42557)],quadratics [[3979385275886255925088392,7958491194882501314637755]],op271,op272,op186,window [(44569,44569)],op2,window [(45566,45566)],op273,op7,op69,op4,op20,op8,op2,op3,window [(51204,51204)],op274,op5,op2,op3,op15,window [(53625,53625)],op275,op14,op3,window [(57118,57118)],op2,op276,op3,op2,window [(60077,60077)],quadratics [[8539537018906897704273734,17078650003701979211257385]],op277,op3,window [(62041,62041)],op5,op2,op278,window [(63591,63591)],op228,op21,op2,window [(69004,69004)],op16,op128,window [(70892,70892)],op279,window [(72540,72540)],op280,window [(78323,78323)],op3,op5,window [(81965,81965)],op2,window [(83250,83250)],op3,window [(84128,84128)],op2,window [(84573,84573)],op3,op10,op281,window [(88301,88301)],op18,window [(91824,91824)],op2,.prime .q [5,3,41],window [(94506,94506)],op17,window [(96759,96759)],op41,window [(99723,99723)],op282,window [(101584,101584)],op2,window [(108291,108291)],op3,op8,window [(110469,110469)],op283,op2,op16,window [(127419,127419)],op19,window [(131419,131419)],op7,op72,window [(140183,140183)],op46,window [(143764,143764)],op5,window [(148822,148822)],op284,window [(152845,152845)],op2,op4,window [(164671,164671)],op3,window [(169573,169573)],op5,window [(171270,171270)],op2,op11,window [(180272,180272)],op3]
def states53 : List Cell := [cell 11 11738 11742 11 3 4 [92],cell4,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block53 : Covers states52 states53 :=
  Covers.ofReplay (code := steps53) (by rfl)

private def steps54 : List Step := [op10,window [(188159,188159)],op3,op285,op69,window [(221938,221938)],op286,window [(230765,230765)],op2,op287,window [(274156,274156)],op288,op289,window [(343549,343549)],op219,window [(470697,470697)],op290,window [(510992,510992)],op2,window [(713799,713799)],op291,op94,op8,window [(1742677,1742677)],quadratics [[8647032021672891565023464323,17294051355745533292603188504]],op2,window [(2442657,2442657)],op27,window [(3333942,3333942)],op292,op48,op70,op3,op0,window [(31,31)],quadratics [[2513700803,4815795056]],op0,window [(85,85)],window [(168,185)],op2,op0,window [(53,53)],quadratics [[9757264529,19041505951]],window [(16,18)],op3,window [(19,43)],op9,op0,op0,op0,op0,op0,op6,op0,op2,op4,window [(25,48)],op23,op0,op0,op0,op0,op0,op0,op0,op0,op6,op3,op0,window [(39,39)],op0,window [(180,180)],op5,window [(33,101)],op0,op0,op0,op0,op0,op0,op0,quadratics [[3588500633126,7007512975272]],op0,op0,op0,op0,op0,op0,op39,op0,op0,op0,op0,op0,op0,op0,op6,op2,op0,op0,window [(90,90)],window [(190,211)],op0,op0,op0,op6,op3,op0,window [(64,64)],op2,op0,window [(69,69)],op0,window [(137,137)],op0,window [(638,638)],op0,window [(863,863)],window [(960,970)],op0,op7,op0,op0,window [(187,187)],op4,op0,op0,window [(337,337)],quadratics [[303756697612457,604898928651644]],op3,op0,window [(123,123)],op0,window [(929,929)],quadratics [[2839135824617605,5669747171697125]],op5,op0,op0,window [(1890,1890)],op2,op0,window [(163,163)],op3,op0,op8,op0,op2,window [(258,258)],op4,op13,op2,window [(649,649)],op3,op2,window [(1058,1058)],op3,window [(1710,1710)],op2,window [(2410,2410)],op28,window [(10771,10771)],quadratics [[28442379311586871,56899529156569085]],op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op2,op4,op13,op2,op3,op2]
def states54 : List Cell := [cell 15 214 218 6 3 4 [85],cell 22 26 30 4 3 4 [56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block54 : Covers states53 states54 :=
  Covers.ofReplay (code := steps54) (by rfl)

private def steps55 : List Step := [op3,op2,op28,op44,op2,window [(19,25)],op0,quadratics [[8707566872,16189373156]],op23,op3,window [(19,19)],op0,op6,op0,quadratics [[1809986715098,3361672638552]],op2,window [(37,61),(21,22)],op0,quadratics [[64196014714,123557158690]],op0,op0,op0,op0,op6,op0,op4,window [(25,28)],op9,op3,op0,window [(116,117),(63,64)],op0,window [(2790,2790),(135,135)],window [(170,172)],op5,op0,window [(156,156)],op2,op0,window [(783,783),(120,120)],op0,window [(8467,8467),(48,48)],window [(51,52)],op3,window [(43,60)],op0,op9,op0,op0,op0,op0,op2,window [(45,64),(45,45)],op9,op0,op0,op0,op0,op7,op0,window [(376,376)],window [(66,74)],op0,op6,op0,op4,window [(55,90),(55,56)],op0,op0,op0,op0,quadratics [[261215249434747,512770920318318]],op9,op3,window [(61,109)],op0,op0,op9,op0,op0,op0,op0,op6,op0,op5,op2,op3,window [(73,77)],op0,op0,op8,op0,window [(133,169),(75,79)],op9,op0,op0,op0,op0,op0,op6,op0,op2,op0,window [(154,204),(81,86)],op0,op0,op0,op0,op9,op0,op4,window [(85,91)],op13,op2,op3,op2,op0,op0,window [(283,283)],window [(491,511),(114,116)],op0,quadratics [[4421808710658382678,8816722431580717147]],op0,op3,op2,op0,op0,window [(333,333)],window [(664,701),(122,123)],op9,op0,op0,op0,op6,op28,op0,op0,window [(373,373)],quadratics [[25447997934471866,50693134825041610]],window [(845,907)],op0,op0,op0,op0,op2,window [(129,147)],op0,op0,op0,op0,op0,op0,op7,window [(133,152)],op0,op0,op0,op0,op0,op0,op0,quadratics [[688928327882798138,1364349772121037524]],op3,op0,op0,window [(881,881)],window [(159,161)],op25,window [(141,163)],op0,op0,op0,op0,op0,op6,op3,op0,op0,window [(1818,1818)],op5,op0,op0,window [(2166,2166)],window [(178,180)],op8,op0,op0,window [(4759,4759)],quadratics [[7918314936951220158,15831804298637956237]],op2,window [(165,198)],op0]
def states55 : List Cell := [cell 23 327 335 6 3 4 [76],cell 23 327 347 4 3 4 [76],cell 23 327 363 4 3 4 [76],cell 23 334 338 4 3 4 [75,76],cell9,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block55 : Covers states54 states55 :=
  Covers.ofReplay (code := steps55) (by rfl)

private def steps56 : List Step := [op0,op0,op0,op0,op0,op14,window [(169,204)],op0,op0,op0,op0,op4,op0,window [(175,213)],op0,op3,op19,window [(183,225)],op0,op0,op0,op3,op2,op3,op0,op34,op0,op0,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op32,op2,window [(225,294)],op0,op9,op0,op0,op0,op0,op0,op0,quadratics [[897992895236089286647,1786853766483789005800]],op3,op2,op4,window [(235,312)],op9,op0,op0,op0,op0,op3,op17,op11,op0,window [(336,345)],op62,op7,op4,op3,op0,window [(369,380)],op0,op5,op2,op3,op26,op0,window [(396,409)],op29,op0,window [(415,430)],op0,op0,op2,op3,op2,op0,window [(457,474)],op0,quadratics [[35395374287249767499,70559439560487299942]],op0,op36,op0,window [(465,484)],op0,op5,op22,op3,op0,window [(533,557)],op2,op4,op0,window [(547,573)],op0,op0,op30,op8,op15,op0,window [(597,627)],op0,op0,op0,op0,op2,op4,op0,window [(623,656)],op0,op35,op2,op38,op10,op3,op0,window [(725,770)],op9,op0,op0,op0,op0,op0,op0,op6,op0,op12,op0,window [(731,776)],op0,op0,op0,op0,op0,op0,quadratics [[21862023025392882919949,43638981209703170024202]],op0,op0,op3,op0,window [(761,811)],op0,quadratics [[185453484748096201477,370177921855336496969]],op0,op0]
def states56 : List Cell := [cell 23 863 1563 8 3 4 [76],cell 23 863 1595 8 3 4 [76],cell 23 863 1619 8 3 4 [76],cell 23 866 870 6 3 4 [76],cell9,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block56 : Covers states55 states56 :=
  Covers.ofReplay (code := steps56) (by rfl)

private def steps57 : List Step := [op62,op0,op0,op0,op21,op2,op0,window [(787,840)],op0,op0,op0,op0,op0,op4,op0,window [(799,855)],op0,op0,op0,op20,op2,op0,window [(846,908)],op0,op0,op0,op0,op0,op0,op3,op2,op37,op0,window [(881,949)],op0,quadratics [[291599327033112321102,582208127723337298544]],op0,op0,op0,op0,op0,op0,quadratics [[39900823989443118348276,79674171608179824559773]],op0,op0,op0,op0,op31,op2,op0,op0,window [(955,955)],window [(1021,1035)],op0,quadratics [[51502227608198964395606,102853425139159207880622]],op0,op49,op0,op0,window [(971,971)],window [(1039,1053)],op0,quadratics [[54210244369817339438730,108264266225427958276126]],op0,op0,op2,op0,op0,window [(1003,1003)],window [(1076,1091)],op9,op4,op54,op0,op0,window [(1044,1044)],window [(1123,1140)],op3,op55,op5,op42,op14,op4,op3,op5,op0,op0,window [(1343,1343)],window [(1477,1506)],op39,op0,op0,op0,op40,op0,op0,window [(1376,1376)],window [(1518,1549)],op0,op9,op141,op0,op0,op6,op0,op33,op0,op0,window [(1435,1435)],window [(1589,1623)],op0,op0,op4,op0,op0,window [(1471,1471)],quadratics [[1308417212423970678886,2614170278677957984673]],window [(1634,1669)],op0,op0,op0,op3,op0,op0,window [(1508,1508)],window [(1680,1718)],op0,op0,op0,op5,op15,op0,op0,window [(1560,1560)],window [(1745,1785)],op0,op2,op3,op0,op0,window [(1628,1628)],window [(1830,1875)],.composite .r 43,op0,op0,op0,op0,op58,op0,op0,window [(1642,1642)],window [(1848,1893)],.composite .r 43,op0,op0,op0,op0,op12,op3,op2,op0,op0,window [(1822,1822)],window [(2079,2137)],op0,op23,op0,op0,op0,op0,op0,op6,op0,op11,op4,op3,op59,op0,op0,window [(1975,1975)],window [(2280,2349)],op0,op0,op0,op0,op0,op0,op2,op7,op0,op0,window [(2124,2124)]]
def states57 : List Cell := [cell 23 1355 1358 10 3 4 [76],cell 23 1366 1370 6 3 4 [76],cell9,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block57 : Covers states56 states57 :=
  Covers.ofReplay (code := steps57) (by rfl)

private def steps58 : List Step := [op0,window [(2482,2482)],window [(2560,2565)],op45,op51,op0,op0,window [(2269,2269)],quadratics [[4223006185524889853338,8440435578630138531429]],op0,window [(2681,2681)],window [(2773,2778)],op57,op43,op13,op24,op18,op2,op0,op0,window [(2883,2883)],op0,window [(3583,3583)],window [(3749,3758)],op62,op16,op0,op0,window [(2945,2945)],op0,window [(3679,3679)],window [(3854,3864)],op5,op0,op0,window [(3075,3075)],op0,window [(3884,3884)],window [(4079,4090)],op0,quadratics [[235838813309065901077287876,471504258989974822511722729]],op2,op52,op0,op0,window [(3249,3249)],op9,op0,window [(4167,4167)],window [(4392,4405)],op0,op2,op0,op0,window [(3400,3400)],op0,window [(4418,4418)],window [(4673,4687)],op60,op0,op0,window [(3480,3480)],op0,window [(4554,4554)],window [(4824,4840)],op50,op61,op0,op0,window [(4025,4025)],op0,window [(5534,5534)],window [(5939,5963)],op0,quadratics [[562908693144910405726945356,1125533138559836085810286252]],op0,op3,op0,op0,window [(4351,4351)],op0,window [(6169,6169)],window [(6677,6707)],op0,op0,op0,op0,op0,op53,op3,op2,op3,op10,op0,op0,window [(4999,4999)],quadratics [[29475019233363505222411,58932367566265050455004]],op0,window [(7559,7559)],window [(8335,8381)],op0,op0,op0,op63,op0,op0,window [(5385,5385)],op0,window [(8479,8479)],window [(9468,9529)],op0,op0,op2,op3,op2,op0,op0,window [(6331,6331)],op0,window [(11085,11085)],op0,window [(12838,12838)],window [(12931,12949)],op0,op64,op0,op0,window [(6554,6554)],op0,window [(11790,11790)],op0,window [(13793,13793)],window [(13900,13921)],op0,op0,op0,op2,op0,op0,window [(7458,7458)],op0,window [(15074,15074)],op0,window [(18511,18511)],window [(18705,18742)],op0,op0,op3,op0,op0,window [(7757,7757)],op0,window [(16348,16348)],op0,window [(20470,20470)],window [(20708,20754)],op0,op0,op0,op6,op0,op2,op0,op0,window [(7915,7915)],op0,window [(17065,17065)],op0,window [(21606,21606)],window [(21871,21922)],op0,quadratics [[1133249908653029399326335293475,2266344386251871567565995309380]],op62,op65,op0,op0,window [(8248,8248)],op0,window [(18692,18692)],op0,window [(24283,24283)],window [(24618,24683)],op0,op0,op0,op2,op56,op0,op0,window [(10921,10921)],op0,window [(41968,41968)]]
def states58 : List Cell := [cell 23 1823 1826 12 3 4 [76],cell 23 1838 1842 6 3 4 [76],cell9,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block58 : Covers states57 states58 :=
  Covers.ofReplay (code := steps58) (by rfl)

private def steps59 : List Step := [op0,window [(86869,86869)],op0,window [(91310,91310)],window [(92167,92213)],op47,op13,op0,op0,window [(14221,14221)],op0,window [(387352,387352)],op2,op0,op0,window [(16356,16356)],op27,op0,op0,window [(17666,17666)],op14,op0,op0,window [(20048,20048)],op66,op2,op7,op11,op67,op0,op0,window [(88928,88928)],op5,op0,op0,window [(328844,328844)],op71,op2,op4,op3,op17,op0,op3,op24,op0,op10,op0,op3,op0,op12,op0,op3,op18,op0,op73,op2,op3,op2,op0,op7,op4,op20,op21,op0,op8,op75,op3,op76,op16,op0,op19,op7,op0,op41,op0,op46,op80,op0,op2,op27,op0,op4,op3,op0,op5,op0,op85,op0,op10,op86,op0,op0,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105,op5,op24,op8,op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op10,op117,op11,op27,op118,op3,op119,op3,op120,op4,op13,op18,op2,op3,op2,op16,op5]
def states59 : List Cell := [cell 23 4034 4038 7 3 4 [76],cell9,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block59 : Covers states58 states59 :=
  Covers.ofReplay (code := steps59) (by rfl)

private def steps60 : List Step := [op82,op3,op103,op121,op122,op4,op48,op70,op3,op2,window [(69,132),(27,33)],op0,op0,op0,op0,op0,op0,op0,op0,op4,op3,window [(53,85)],op0,quadratics [[580883029757,1130536940178]],op0,op23,op0,op0,op0,op5,window [(60,104)],op0,op23,op0,op0,op0,op0,op0,op0,op0,op6,op0,op2,op0,window [(88,88)],window [(184,223)],op0,op0,op0,op0,op6,op3,op0,window [(114,114)],op0,window [(352,352)],window [(518,529)],op2,op7,op4,op0,window [(303,303)],op3,op5,op0,window [(1168,1168)],op2,op3,op8,op2,op44,op2,op4,op3,window [(38,45)],op9,op5,window [(42,51)],op9,op0,op39,op2,op3,op2,op7,window [(79,114)],op0,quadratics [[9682356143756,19008908027932]],op9,op0,op0,op9,op0,op0,op0,op4,window [(97,157)],op0,quadratics [[18391285533298,36230033257446]],op9,op0,op0,op62,op23,op0,op9,op0,op9,op0,op0,op0,op0,op0,op0,op6,op0,op3,op5,op0,window [(128,128)],window [(230,255)],op0,op9,op23,op2,op0,window [(157,157)],quadratics [[75812827188430,150211095370156]],window [(346,405)],op0,op0,op9,op0,op9,op0,op0,op9,op3,op0,window [(181,181)],op0,window [(486,486)],window [(606,611)],op0,op8,op2,op0,window [(244,244)],op0,window [(1548,1548)],op0,window [(4169,4169)],window [(4387,4415)],op0,op4,op13,op0,window [(372,372)],op2,op0,window [(566,566)],op3,op2,op3,op0,window [(1234,1234)],op2,op28,op0,window [(3142,3142)],op48,op70,op4,op3,op5,op2,op3,window [(73,95)],op0,quadratics [[9855931364622,19320210770756]],op9,op9,op0,op2,op0,window [(196,196),(80,80)],window [(432,497),(103,106)],op0,op0,op0,op0,op0]
def states60 : List Cell := [cell 39 87 935 6 3 4 [68],cell 39 87 963 6 3 4 [68],cell 39 87 983 6 3 4 [68],cell 39 87 207 6 3 4 [69],cell 39 94 98 4 3 4 [68,69,71],cell25,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block60 : Covers states59 states60 :=
  Covers.ofReplay (code := steps60) (by rfl)

private def steps61 : List Step := [op0,op68,op0,op0,quadratics [[7672510212335645,15125908812584500]],op7,op0,window [(319,319)],op0,window [(2690,2690)],op0,window [(12359,12359)],op0,window [(13650,13650)],window [(13802,13806)],op4,op0,window [(1301,1301)],quadratics [[4971090556422855,9931803156154823]],op3,op0,window [(161,161)],window [(291,319)],op0,op0,op0,op5,op2,op3,op0,window [(296,296)],op0,window [(1655,1655)],op0,window [(3192,3192)],window [(3272,3281)],op8,op0,window [(334,334)],op0,window [(4478,4478)],op2,op4,op0,window [(739,739)],op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op0,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2]
def states61 : List Cell := [cell 39 2026 2030 6 3 4 [71],cell25,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block61 : Covers states60 states61 :=
  Covers.ofReplay (code := steps61) (by rfl)

private def steps62 : List Step := [op4,op3,op17,op3,op24,op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op84,op95,op3,window [(60,69)],op0,op5,window [(70,82)],op0,op9,op2,window [(109,142)],op0,op0,op0,op3,window [(153,224)],op0,op9,op0,op0,op2,op7,op4,op44,op5,window [(44,47)],op2,window [(58,63)],op0,op3,window [(69,75)],op0,op2,op7,op4,op3,op5,window [(152,189)],op0,op9,op2,op3,op0,window [(234,234)],window [(324,334)],op8,op2,op4,op13,op2,op0,window [(1886,1886)],op3,op0,window [(7950,7950)],op108,op130,op2,window [(52,55)],op3,window [(60,65)],op0,op2,op0,window [(9997,9997)],op7,op4,op3,op5,window [(116,134)],op0,op2,op3,window [(159,193)],op0,op9,op0,op0,op6,op8,op2,op4,op13,op2,op0,window [(396,396)],window [(674,707)],op0,op3,op0,window [(472,472)],window [(928,991)],op0,op0,op0,op0,op0,op0,op0,op0,op2,op3]
def states62 : List Cell := [cell 63 215 218 4 3 4 [67],cell 63 218 222 4 3 4 [67],cell 74 78 82 4 3 4 [61,62,63,65,66,67,68,69,70],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block62 : Covers states61 states62 :=
  Covers.ofReplay (code := steps62) (by rfl)

private def steps63 : List Step := [op0,window [(638,638)],op0,window [(1898,1898)],window [(2175,2180)],op0,op2,op28,op2,op0,window [(9402,9402)],op48,op70,op3,window [(46,48)],op2,op7,op4,op3,op5,window [(74,79)],op2,op3,window [(90,97)],op0,op6,op0,op8,op2,op4,op13,op2,window [(137,153)],op0,op9,op0,op0,op3,window [(145,163)],op9,op0,op0,op0,op0,op6,op2,op3,window [(157,180)],op0,op2,op28,op2,window [(205,244)],op0,op0,op9,op7,op3,op25,window [(239,293)],op9,op0,op0,op0,op0,op3,window [(270,341)],op0,op0,op0,op0,op0,op5,window [(276,351)],op0,op0,op0,op0,op39,op8,op2,op0,window [(319,319)],window [(417,424)],op0,op14,op4,op3,op19,op3,op2,op0,window [(459,459)],window [(691,711)],op0,op3,op34,op32,op0,window [(576,576)],window [(994,1036)],op0,op0,op0,op9,op0,op2,op3,op2,op0,window [(732,732)],op0,window [(1577,1577)],window [(1681,1683)],op4,op3,op17,op11,op0,window [(1017,1017)],op0,window [(3956,3956)],window [(4689,4701)],op0,op7,op4,op0,window [(1247,1247)],op0,window [(13964,13964)],op0,window [(31099,31099)],window [(31623,31653)],op0,op3,op5,op0,window [(1450,1450)],op2,op0,window [(1639,1639)],op3,op26,op29,op2,op3,op0,window [(4619,4619)],op2,op0,window [(5102,5102)],op36,op0,window [(6418,6418)],op5,op44,op2,op7,window [(76,80)],op4,window [(93,99)],op0,op9,op3,window [(114,123)],op62,op5,window [(121,131),(63,65)],op62,op2,op3,window [(169,189),(73,77)],op0,op8,window [(180,203)],op0,op0,op2,op4,window [(256,305)],op0,op0,op0,op9,op0,op0,op0,op9,op39,op13,op0,window [(323,323)]]
def states63 : List Cell := [cell 83 179 182 6 3 4 [66],cell 83 194 198 4 3 4 [66,67],cell10,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block63 : Covers states62 states63 :=
  Covers.ofReplay (code := steps63) (by rfl)

private def steps64 : List Step := [window [(400,405)],op0,op2,op0,window [(460,460),(102,102)],window [(634,646),(109,109)],op0,op0,op3,op0,window [(566,566),(107,107)],quadratics [[2739932030307811,5404516141408361]],window [(854,876),(114,114)],op0,op0,op2,op3,window [(113,122)],op2,op28,op2,window [(136,149)],op0,op9,op0,op6,op7,op3,op25,window [(151,166)],op0,quadratics [[10224653863549366,20248997605379559]],op0,op3,window [(162,181)],op0,op5,window [(165,184)],op8,op2,window [(179,202)],op9,op0,op14,op4,op3,op19,op3,op2,window [(216,251)],op0,op9,op0,op0,op6,op3,op34,op32,window [(239,282)],op9,op0,op0,op0,op0,op2,op3,op2,window [(263,315)],op0,quadratics [[83250491120691290,165559392339412005]],op0,op0,op0,op0,op0,op4,op3,op17,op11,window [(292,358)],op0,op0,op0,op39,op0,op7,op4,window [(309,383)],op0,op0,op0,op39,op0,op0,op0,op0,op0,op6,op3,op5,op0,window [(320,320)],window [(396,401)],op2,op0,window [(329,329)],window [(409,414)],op0,quadratics [[492536040874878749739,981477032474049060323]],op3,op26,op29,op2,op3,op0,window [(378,378)],window [(488,495)],op0,op2,op0,window [(381,381)],window [(492,500)],op36,op0,window [(387,387)],window [(502,510)],op0,op5,op22,op3,op2,op4,op0,window [(442,442)],window [(599,610)],op30,op0,window [(451,451)],window [(617,628)],op0,quadratics [[1876566097623969716272,3744037675534774670274]],op8,op0,window [(464,464)],window [(641,653)],op0,op15,op2,op4,op0,window [(490,490)],window [(691,706)],op35,op0,window [(499,499)],window [(711,726)],op2,op38,op10,op0,window [(533,533)],window [(781,799)],op0,op3,op12,op0,window [(553,554)],window [(826,847)],op0,op3,op0,window [(571,571)],quadratics [[1378756238710184778,2750301579033797894]],window [(865,888)],op0,op21,op0,window [(574,574)],window [(874,897)],op0,op2,op4,op20,op0,window [(603,603)],window [(941,968)],op0,quadratics [[6812543010226079681304,13603413927241271864874]],op0,op0,op0,op2]
def states64 : List Cell := [cell 83 915 918 4 3 4 [67],cell 83 922 926 4 3 4 [67],cell10,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block64 : Covers states63 states64 :=
  Covers.ofReplay (code := steps64) (by rfl)

private def steps65 : List Step := [op0,window [(618,618)],window [(977,1006)],op0,quadratics [[7606607941819620884186,15189907547457781271990]],op0,op3,op2,op37,op31,op2,op49,op0,window [(681,681)],window [(1147,1187)],op0,op0,op0,op2,op4,op0,window [(705,705)],window [(1215,1260)],op0,op0,op0,op0,op0,op6,op0,op54,op3,op0,window [(741,741)],window [(1325,1379)],op0,op129,op0,op55,op5,op42,op14,op0,window [(816,816)],window [(1586,1663)],op0,op0,op0,op0,op6,op4,op0,window [(828,828)],op0,window [(1635,1635)],window [(1717,1718)],op3,op0,window [(842,842)],op0,window [(1687,1687)],window [(1774,1775)],op5,op0,window [(846,846)],op0,window [(1704,1704)],window [(1793,1794)],op40,op0,window [(859,859)],op0,window [(1759,1759)],quadratics [[39234081950406564306030,78401329627400377421773]],window [(1854,1855)],op33,op0,window [(882,882)],op0,window [(1855,1855)],window [(1961,1962)],op4,op0,window [(895,895)],op0,window [(1917,1917)],window [(2029,2031)],op3,op5,op15,op2,op0,window [(942,942)],op0,window [(2142,2142)],window [(2284,2286)],op3,op0,window [(951,951)],op0,window [(2192,2192)],window [(2341,2343)],op0,quadratics [[133498319897894169234774180,266825707560609076931068000]],op58,op12,op3,op2,op11,op0,window [(1024,1024)],op0,window [(2624,2624)],window [(2840,2843)],op0,op6,op4,op3,op0,window [(1055,1055)],op23,op0,window [(2833,2833)],window [(3086,3090)],op9,op59,op0,window [(1060,1060)],op0,window [(2870,2870)],window [(3131,3134)],op2,op7,op0,window [(1102,1102)],op0,window [(3198,3198)],window [(3525,3530)],op0,op45,op51,op57,op43,op0,window [(1189,1189)],op0,window [(4064,4064)],window [(4607,4615)],op13,op24,op0,window [(1240,1240)],op0,window [(4735,4735)],window [(5489,5500)],op18,op0,window [(1258,1258)],op0,window [(5001,5001)],window [(5850,5863)],op0,op2,op16,op0,window [(1288,1288)],op0,window [(5506,5506)],window [(6553,6569)],op0,quadratics [[1515248504859257799690251153,3029803535093372807103262360]],op9,op0,op0,op6,op0,op5,op0,window [(1312,1312)],op0,window [(5978,5978)],window [(7232,7251)],op0,op2,op52,op2,op0,window [(1368,1368)],op0,window [(7345,7345)],window [(9333,9366)],op0]
def states65 : List Cell := [cell 83 1539 18687 8 3 4 [67],cell 83 1539 18699 8 3 4 [67],cell 83 1546 1550 4 3 4 [67],cell10,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block65 : Covers states64 states65 :=
  Covers.ofReplay (code := steps65) (by rfl)

private def steps66 : List Step := [op0,op0,op60,op50,op0,window [(1426,1426)],op0,window [(9395,9395)],window [(12914,12976)],op0,op0,op61,op3,op53,op0,window [(1507,1507)],op0,window [(14518,14518)],op0,window [(25078,25078)],window [(25303,25314)],op0,quadratics [[45225455164657071011410834775316,90445548688703400735892835181654]],op3,op0,window [(1542,1542)],op0,window [(18561,18561)],op0,window [(40203,40203)],window [(40783,40812)],op0,op2,op0,window [(1549,1549)],op0,window [(19638,19638)],op0,window [(45626,45626)],window [(46374,46412)],op0,op3,op0,window [(1563,1563)],op0,window [(22198,22198)],op0,window [(62316,62316)],window [(63721,63792)],op0,op0,op0,op10,op63,op2,op3,op0,window [(1674,1674)],op0,window [(361073,361073)],op2,op64,op0,window [(1697,1697)],op2,op0,window [(1752,1752)],op3,op2,op65,op2,op0,window [(1876,1876)],op56,op0,window [(1893,1893)],op47,op13,op0,window [(1972,1972)],op2,op0,window [(2009,2009)],op27,op0,window [(2027,2027)],quadratics [[82407676431221655544,164693720787363918231]],op14,op0,window [(2055,2055)],op66,op0,window [(2084,2084)],op2,op0,window [(2152,2152)],op7,op11,op0,window [(2202,2202)],op67,op0,window [(2233,2233)],op5,op71,op2,op0,window [(2371,2371)],op4,op0,window [(2394,2394)],op3,op0,window [(2427,2427)],op17,op3,op0,window [(2497,2497)],op24,op10,op0,window [(2544,2544)],op3,op0,window [(2605,2605)],op12,op3,op0,window [(2680,2680)],op18,op0,window [(2693,2693)],quadratics [[185527600196970814090,370849100304259904905]],op73,op2,op0,window [(2852,2852)],op3,op2,op0,window [(2894,2894)],op7,op4,op20,op21,op8,op0,window [(3114,3114)],op75,op3,op0,window [(3339,3339)],op76,op16,op0,window [(3443,3443)],op19,op7,op0,window [(3605,3605)],op41,op46,op80,op0,window [(3798,3798)],op2,op27,op0,window [(3963,3963)],op4,op3,op0,window [(4093,4093)],op5,op85,op0,window [(4183,4183)],op10,op0,window [(4323,4323)],op86,op0,window [(4446,4446)],op3,op2,op4,op0,window [(4760,4760)],op3,op0,window [(4844,4844)],op5]
def states66 : List Cell := [cell 83 2583 2586 4 3 4 [67],cell 83 2594 2598 4 3 4 [67],cell10,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block66 : Covers states65 states66 :=
  Covers.ofReplay (code := steps66) (by rfl)

private def steps67 : List Step := [op0,window [(4872,4872)],op2,op0,window [(4958,4958)],op3,op0,window [(5017,5017)],op2,op77,op0,window [(5108,5108)],op3,op0,window [(5296,5296)],op5,op0,window [(5328,5328)],op87,op0,window [(5427,5427)],op9,op41,op72,op16,op0,window [(6289,6289)],op88,op43,op89,op2,op0,window [(7494,7494)],op3,op0,window [(7606,7606)],op2,op0,window [(7664,7664)],op4,op20,op2,op3,op74,op81,op0,window [(8613,8613)],op12,op0,window [(9049,9049)],op3,op2,op3,op0,window [(9690,9690)],op2,op4,op0,window [(9950,9950)],op96,op0,window [(10223,10223)],op97,op46,op0,window [(11453,11453)],op98,op0,window [(11921,11921)],op8,op0,window [(12689,12689)],op2,op4,op0,window [(13398,13398)],op13,op0,window [(13858,13858)],op2,op99,op0,window [(14867,14867)],op2,op92,op2,op0,window [(17573,17573)],op7,op3,op2,op4,op0,window [(19725,19725)],op3,op5,op100,op101,op18,op2,op0,window [(31184,31184)],op3,op0,window [(32652,32652)],op102,op0,window [(33437,33437)],op2,op0,window [(46689,46689)],op3,op47,op104,op3,op0,window [(84649,84649)],quadratics [[479789485196234298842838,959562645541719649362702]],op22,op105,op5,op0,window [(194466,194466)],op24,op8,op0,window [(824653,824653)],op48,op70,op7,window [(156,171)],op0,op0,op0,op68,op4,window [(248,288)],op0,op0,op0,op3,op0,window [(467,467)],quadratics [[20941027806768882,41748870091073609]],window [(626,636)],op0,op5,op2,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op221,.skip .q [7,3],op4,window [(170,185),(73,76)],op0,op0,op0,quadratics [[616840505813123,1209027391772439]],op3,window [(250,284),(85,89)],op0,op0,op0,op0,op6,op5,window [(89,93)],op0,quadratics [[1202866862188929,2366113072062913]],op2,op3,op0,window [(863,863),(113,113)],quadratics [[147237762474614526,293968636361386853]],window [(1419,1459),(119,119)],op0,op0,op0,op0,op0,op0]
def states67 : List Cell := [cell 95 143 2919 6 3 4 [65],cell 95 146 150 4 3 4 [65,66,68],cell 106 110 114 4 3 4 [62,63,65,66,67,68],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block67 : Covers states66 states67 :=
  Covers.ofReplay (code := steps67) (by rfl)

private def steps68 : List Step := [op0,op6,op8,op0,window [(1287,1287),(118,118)],op0,window [(3087,3087),(125,125)],window [(3283,3285),(125,125)],op2,op4,window [(146,158)],op0,op0,op6,op13,window [(166,181)],op0,op0,op2,window [(197,217)],op0,op0,op3,window [(214,238)],op0,op0,op2,op3,op2,op28,op2,op7,op3,op0,window [(480,480)],window [(615,622)],op0,op25,op3,op0,window [(669,669)],window [(960,978)],op129,op0,op5,op8,op0,window [(866,866)],window [(1425,1466)],op0,op0,op2,op14,op0,window [(1290,1290)],op0,window [(3104,3104)],window [(3302,3304)],op4,op0,window [(1760,1760)],op0,window [(8650,8650)],window [(10379,10402)],op0,op3,op19,op3,op0,window [(38153,38153)],quadratics [[2073227153826498635178,4146311254279665586783]],op84,op95,op3,window [(159,169),(71,73)],op0,op0,op68,op0,quadratics [[1171025179079656,2293952807427356]],op0,op6,op5,window [(74,76)],op2,op3,window [(292,327),(89,93)],op0,op0,op0,op23,op0,quadratics [[2635020896180416,5183223737070139]],op8,window [(328,374),(93,96)],op0,op0,op0,op0,op0,op0,op0,op2,op4,op0,window [(710,710),(110,110)],window [(952,964),(114,114)],op0,op13,op0,window [(1658,1658),(120,120)],op0,window [(4051,4051),(126,126)],window [(4284,4286),(126,126)],op2,window [(136,143)],op0,op3,window [(144,152)],op0,op2,op3,op2,op28,op2,op7,op3,window [(230,251)],op0,op0,op0,op9,op25,op3,window [(266,295)],op0,op0,op9,op0,op0,op0,op0,quadratics [[342579979700636701801,681676156874816633780]],op5,op8,window [(292,328)],op0,op9,op39,op0,op0,op2,op14,window [(329,374)],op0,op0,op0,op0,op9,op0,op4,window [(353,406)],op0,quadratics [[238090093490073165,474170120254349527]],op9,op0,op0,op0,op0,op3,op19,op3,op0,window [(437,437)],window [(517,521)],op2,op3,op34,op0,window [(481,481)],window [(580,585)],op32,op0,window [(557,557)],window [(696,702)],op0,op2,op0,window [(649,649)],window [(845,855)],op3,op2]
def states68 : List Cell := [cell 107 466 470 4 3 4 [66],cell 118 122 126 4 3 4 [62,63,65,66,67,68],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block68 : Covers states67 states68 :=
  Covers.ofReplay (code := steps68) (by rfl)

private def steps69 : List Step := [op4,op0,window [(742,742)],window [(1009,1023)],op0,quadratics [[9839192138036299687567,19649189006715712146764]],op0,op0,op3,op0,window [(806,806)],window [(1132,1150)],op17,op0,window [(830,830)],window [(1178,1197)],op0,op0,op11,op7,op4,op0,window [(1164,1164)],window [(1990,2045)],op0,op0,op0,op0,op3,op0,window [(1292,1292)],op0,window [(2392,2392)],window [(2472,2473)],op5,op2,op0,window [(1499,1499)],op0,window [(3216,3216)],window [(3361,3363)],op0,quadratics [[432225347429923531039991932,864065124433185891497211364]],op3,op0,window [(1624,1624)],op0,window [(3850,3850)],window [(4060,4062)],op26,op0,window [(1693,1693)],op0,window [(4262,4262)],window [(4520,4523)],op29,op0,window [(2126,2126)],op0,window [(8739,8739)],window [(9901,9914)],op0,op2,op0,window [(3173,3173)],op3,op0,window [(3657,3657)],op2,op36,op5,op0,window [(12553,12553)],quadratics [[1090136775243991293454,2180017824518018612947]],op22,op0,window [(38423,38423)],op44,op5,window [(65,66)],op2,op3,window [(190,202),(77,79)],op0,op0,op8,window [(205,219),(79,81)],op9,op2,op4,window [(310,341),(91,94)],op0,op0,op23,op0,op0,op13,window [(413,471),(98,102)],op0,op0,op0,op0,op0,op9,op0,op6,op0,op2,op0,window [(666,666),(108,109)],window [(825,831),(112,112)],op0,op0,op3,window [(114,118)],op2,op3,op2,op28,op2,op7,op3,window [(162,170)],op0,op25,op3,window [(179,189)],op5,op8,window [(190,202)],op0,op0,op2,op14,window [(205,219)],op0,op4,window [(215,229)],op0,op3,op19,op3,window [(243,262)],op9,op2,op3,op34,window [(256,277)],op0,op0,op0,op6,op32,window [(276,301)],op0,op9,op0,op0,op0,op9,op39,op2,window [(297,327)],op9,op39,op0,op0,op3,op2,op4,window [(316,348)],op0,op0,op0,op0,quadratics [[2231338590826103509470,4443496807403311637805]],op3,window [(327,362)],op0,op0,op0,op0,op17,window [(331,367)],op0,quadratics [[624341757554666632,1243061792413951360]],op0,op0,op0,op9,op0,op0]
def states69 : List Cell := [cell 119 483 735 8 3 4 [66],cell 119 502 506 4 3 4 [66],cell26,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block69 : Covers states68 states69 :=
  Covers.ofReplay (code := steps69) (by rfl)

private def steps70 : List Step := [op6,op11,op7,op4,window [(373,420)],op0,op0,op0,op0,op0,op0,quadratics [[4136948295219449706409,8244417456328377376955]],op3,window [(386,436)],op0,op0,op0,op0,op0,op0,op5,op2,window [(402,457)],op0,op0,op0,op0,op0,op0,op0,op0,op6,op3,window [(411,468)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op26,window [(415,474)],op0,op0,op0,op0,op0,op0,op0,op0,op29,window [(437,503)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op2,window [(469,545)],op0,op0,op0,op0,op3,window [(478,558)],op0,op0,op0,op0,op0,op2,op36,op5,op0,window [(527,527)],window [(622,626)],op22,op0,window [(543,543)],window [(644,648)],op3,op0,window [(569,569)],window [(681,686)],op0,op2,op4,op0,window [(586,586)],window [(705,709)],op30,op8,op0,window [(625,625)],window [(763,768)],op15,op2,op4,op35,op0,window [(692,692)],window [(864,872)],op2,op0,window [(718,718)],window [(905,913)],op38,op0,window [(731,731)],window [(926,934)],op0,op10,op0,window [(758,758)],window [(969,979)],op0,op3,op0,window [(793,793)],window [(1027,1038)],op12,op0,window [(800,800)],window [(1040,1050)],op0,op3,op21,op2,op0,window [(868,868)],window [(1157,1170)],op4,op0,window [(884,884)],window [(1185,1199)],op0,op20,op0,window [(908,908)],window [(1229,1244)],op0,quadratics [[103088700228814095274108,205926173379311187770436]],op0,op2,op0,window [(941,941)],window [(1290,1307)],op0,op0,op0,op6,op3,op2,op0,window [(967,967)],window [(1339,1357)],op37,op0,window [(984,984)],window [(1373,1392)],op0,op107,op31,op2,op0,window [(1078,1078)],window [(1562,1586)],op0,op49,op0,window [(1098,1098)],window [(1604,1630)],op0,op0,op0,op2,op0,window [(1138,1138)],window [(1692,1721)],op0,op4,op54,op0,window [(1192,1192)],window [(1813,1846)]]
def states70 : List Cell := [cell 119 1042 1046 4 3 4 [66],cell26,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block70 : Covers states69 states70 :=
  Covers.ofReplay (code := steps70) (by rfl)

private def steps71 : List Step := [op3,op55,op5,op42,op0,window [(1423,1423)],window [(2409,2467)],op0,op107,op0,op23,op14,op4,op3,op5,op40,op0,window [(1646,1646)],op0,window [(3123,3123)],window [(3221,3222)],op33,op4,op0,window [(1783,1783)],op0,window [(3656,3656)],window [(3791,3792)],op3,op0,window [(1838,1838)],op0,window [(3896,3896)],window [(4050,4051)],op0,op6,op5,op0,window [(1857,1857)],op0,window [(3982,3982)],window [(4143,4145)],op15,op0,window [(1916,1916)],op0,window [(4261,4261)],quadratics [[2259488306797077241449996,4517386617948369208158852]],window [(4446,4447)],op2,op0,window [(1977,1977)],op0,window [(4575,4575)],window [(4789,4790)],op3,op58,op0,window [(2040,2040)],op0,window [(4931,4932)],quadratics [[3146339422986145673394259,6290765502600904002988542]],window [(5180,5183)],op12,op0,window [(2177,2177)],op0,window [(5811,5811)],window [(6159,6163)],op3,op0,window [(2300,2300)],op0,window [(6784,6784)],window [(7264,7269)],op2,op0,window [(2326,2326)],op0,window [(7015,7015)],window [(7529,7534)],op0,quadratics [[27544400412983050037500453882,55077828432769297599529983623]],op9,op11,op4,op3,op59,op0,window [(2580,2580)],op0,window [(9974,9974)],window [(11047,11058)],op0,quadratics [[62654886424993763381555860060,125292760965803404777852125132]],op2,op0,window [(2773,2773)],op0,window [(13639,13639)],window [(15728,15749)],op0,op0,op0,op0,op0,op6,op0,op7,op45,op0,window [(2951,2951)],op0,window [(19383,19383)],window [(23891,23940)],op0,op0,op0,op0,op51,op57,op0,window [(3319,3319)],quadratics [[525377069760077063871,1050280417402666401415]],op0,window [(71181,71181)],op0,window [(231838,231838)],op0,window [(236359,236359)],window [(236516,236517)],op43,op13,op24,op18,op2,op16,op0,window [(4531,4531)],op5,op2,op52,op2,op60,op0,window [(5934,5934)],op50,op61,op0,window [(7715,7715)],op3,op53,op0,window [(9261,9261)],op3,op2,op0,window [(11109,11109)],op3,op0,window [(11884,11884)],op10,op63,op0,window [(14955,14955)],op2,op3,op0,window [(23888,23888)],op2,op0,window [(25544,25544)],op64,op2,op3,op0,window [(98922,98922)],op2,op0,window [(132611,132611)],quadratics [[1329202246325599257878978,2658376179667798591290455]],op65,op108,op130,op2,op3,window [(74,75)],op8,window [(76,78)],op2,op4,window [(87,89)]]
def states71 : List Cell := [cell 123 167 179 4 3 4 [66],cell 123 178 182 4 3 4 [66,67],cell11,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block71 : Covers states70 states71 :=
  Covers.ofReplay (code := steps71) (by rfl)

private def steps72 : List Step := [op0,op6,op13,window [(94,96)],op2,window [(102,106)],op3,window [(107,110)],op2,op3,op2,op28,op2,op7,op3,window [(149,155)],op0,quadratics [[47403938158174599,93866441545566789]],op25,op3,window [(163,171)],op0,op5,op8,window [(173,182)],op0,quadratics [[83616315906271924,165799774165339126]],op2,op14,window [(185,195)],op0,op4,window [(193,204)],op0,op3,op19,op3,window [(215,229)],op0,op2,op3,op34,window [(225,241)],op0,op0,op0,op6,op0,op32,window [(241,259)],op0,quadratics [[291197542236126595,578801528826402870]],op9,op2,window [(257,277)],op0,op0,op0,op6,op0,op3,op2,op4,window [(270,292)],op0,op9,op0,op0,op3,window [(278,302)],op9,op0,op0,op0,op9,op39,op17,window [(281,305)],op0,quadratics [[515247599171126761,1025035502523456518]],op0,op0,op9,op39,op11,op7,op4,window [(312,341)],op0,op0,op3,window [(320,352)],op0,op0,op0,op5,op2,window [(332,365)],op0,op0,op0,op9,op3,window [(337,372)],op0,quadratics [[1005125120582230075,2001359176024723286]],op0,op0,op9,op0,op26,window [(340,376)],op0,op0,op9,op0,op29,window [(355,394)],op9,op0,op0,op2,window [(376,420)],op0,op0,op0,op0,op0,op0,op3,window [(382,427)],op0,op0,op0,op0,op0,op0,op2,op36,op5,window [(412,466)],op0,op0,op0,op0,op0,op0,op0,op22,window [(422,478)],op0,op0,op0,op0,op0,op0,op3,window [(437,498)],op0,op0,op0,op0,op0,op0,op0,op0,op2,op4,window [(447,511)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op30,op8,window [(470,541)],op0,op0,op0,op0,op15,op2,op4,op35,op0,window [(507,507)],window [(587,590)]]
def states72 : List Cell := [cell 123 794 798 4 3 4 [66],cell11,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block72 : Covers states71 states72 :=
  Covers.ofReplay (code := steps72) (by rfl)

private def steps73 : List Step := [op2,op0,window [(520,520)],window [(605,608)],op0,op38,op0,window [(527,527)],window [(614,618)],op10,op0,window [(541,541)],window [(633,637)],op3,op0,window [(559,559)],window [(658,662)],op0,op12,op0,window [(562,562)],window [(663,667)],op3,op21,op2,op0,window [(595,595)],window [(708,713)],op4,op0,window [(602,602)],window [(719,724)],op20,op0,window [(613,613)],quadratics [[8446003693117231519,16850827736342717770]],window [(735,740)],op2,op0,window [(628,628)],window [(757,762)],op3,op2,op0,window [(640,640)],window [(773,779)],op0,quadratics [[53068229596522646663445,105931035826135794137974]],op37,op0,window [(648,648)],window [(784,790)],op31,op2,op0,window [(687,687)],window [(843,849)],op49,op0,window [(695,695)],window [(855,861)],op0,op0,op2,op0,window [(711,711)],window [(879,886)],op0,op0,op4,op54,op0,window [(731,731)],window [(911,918)],op3,op55,op5,op42,op0,window [(812,812)],window [(1040,1050)],op0,op14,op4,op3,op5,op40,op0,window [(880,881)],quadratics [[28752929417635115955,57408224604548633513]],window [(1154,1166)],op33,op4,op0,window [(918,918)],window [(1220,1233)],op0,op3,op0,window [(933,933)],window [(1245,1259)],op0,op6,op5,op0,window [(938,938)],window [(1254,1268)],op0,op15,op0,window [(952,952)],window [(1281,1295)],op0,op0,op2,op0,window [(967,967)],window [(1308,1323)],op0,op0,op3,op58,op0,window [(982,982)],window [(1335,1351)],op12,op0,window [(1013,1013)],quadratics [[45435955201353244478,90737695157896740095]],window [(1392,1410)],op0,op3,op0,window [(1039,1039)],window [(1442,1461)],op0,op2,op0,window [(1044,1044)],window [(1452,1471)],op0,op0,op6,op11,op4,op3,op59,op0,window [(1092,1092)],window [(1547,1569)],op0,op2,op0,window [(1126,1126)],window [(1615,1638)],op0,op7,op45,op0,window [(1154,1154)],window [(1673,1699)],op0,op51,op57,op0,window [(1206,1206)],window [(1786,1814)],op0,op0,op0,op0,op43,op13,op24,op18,op2,op16,op0,window [(1336,1336)],window [(2086,2125)],op0,op0,op0,op5,op2,op52,op2,op60,op0,window [(1436,1437)],window [(2341,2391)],op0]
def states73 : List Cell := [cell 123 1547 4683 7 3 4 [66],cell 123 1547 4695 6 3 4 [66],cell 123 1547 4703 6 3 4 [66],cell 123 1574 1578 4 3 4 [66],cell11,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block73 : Covers states72 states73 :=
  Covers.ofReplay (code := steps73) (by rfl)

private def steps74 : List Step := [quadratics [[1351987278969113367184839,2702243491503223733949483]],op0,op0,op50,op61,op0,window [(1522,1522)],window [(2576,2636)],op0,op0,op0,op0,op3,op53,op0,window [(1574,1574)],window [(2728,2795)],op0,op0,op0,op0,op3,op2,op0,window [(1619,1619)],window [(2868,2943)],op0,op9,op0,op0,op3,op0,window [(1635,1635)],window [(2917,2995)],op0,quadratics [[2401862827815826854249902,4801257194847843938604751]],op0,op0,op0,op0,op10,op63,op0,window [(1682,1682)],op0,window [(3072,3072)],window [(3158,3159)],op2,op3,op0,window [(1756,1756)],op0,window [(3328,3328)],window [(3429,3430)],op2,op0,window [(1765,1765)],op0,window [(3359,3359)],window [(3461,3462)],op6,op0,op64,op2,op3,op0,window [(1860,1860)],op0,window [(3722,3722)],window [(3848,3849)],op2,op0,window [(1869,1869)],op0,window [(3758,3758)],window [(3886,3887)],op65,op2,op56,op47,op0,window [(2038,2038)],op0,window [(4509,4509)],window [(4695,4697)],op13,op0,window [(2088,2088)],op0,window [(4760,4760)],window [(4968,4970)],op2,op27,op14,op66,op2,op7,op0,window [(2313,2313)],op0,window [(6114,6114)],window [(6462,6465)],op11,op67,op5,op0,window [(2430,2430)],op0,window [(7004,7004)],window [(7464,7468)],op71,op2,op0,window [(2541,2541)],op0,window [(8013,8013)],window [(8622,8627)],op0,op0,op6,op4,op0,window [(2566,2566)],op0,window [(8272,8272)],window [(8923,8928)],op3,op0,window [(2605,2605)],op0,window [(8690,8690)],window [(9410,9417)],op0,op17,op3,op24,op10,op3,op0,window [(2811,2811)],op0,window [(11490,11490)],window [(12784,12796)],op0,op12,op0,window [(2825,2825)],op0,window [(11734,11734)],window [(13087,13100)],op0,op6,op0,op3,op18,op0,window [(2913,2913)],op0,window [(13425,13425)],window [(15226,15243)],op0,op73,op0,window [(2959,2959)],op0,window [(14448,14448)],window [(16555,16576)],op0,op2,op3,op0,window [(3134,3134)],op0,window [(19855,19855)],window [(24064,24108)],op0,op0,op2,op0,window [(3150,3150)],op0,window [(20538,20538)],window [(25076,25123)],op0,op0,op0,op7,op4,op0,window [(3235,3235)],op0,window [(24752,24752)]]
def states74 : List Cell := [cell 123 2207 2210 8 3 4 [66],cell 123 2218 2222 4 3 4 [66],cell11,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block74 : Covers states73 states74 :=
  Covers.ofReplay (code := steps74) (by rfl)

private def steps75 : List Step := [window [(31654,31729)],op0,op0,op0,op0,op9,op0,op0,op0,op0,op0,op0,op6,op20,op0,window [(3287,3287)],op0,window [(28169,28169)],op0,window [(37466,37466)],window [(37568,37571)],op0,op6,op21,op8,op75,op0,window [(3469,3469)],quadratics [[1701006730199829881858,3400544915441237578411]],op0,window [(51177,51177)],op0,window [(93190,93190)],window [(93822,93843)],op0,op3,op76,op16,op19,op0,window [(3899,3899)],op7,op0,window [(4012,4012)],op41,op46,op0,window [(4154,4154)],op80,op0,window [(4252,4252)],op2,op0,window [(4406,4406)],op27,op0,window [(4460,4460)],op4,op3,op0,window [(4625,4625)],op5,op85,op0,window [(4740,4740)],op10,op86,op0,window [(5081,5081)],quadratics [[4536288289545752065108,9069903179220851795641]],op3,op0,window [(5387,5387)],quadratics [[5245744432501677754330,10488573094065318418942]],op2,op4,op0,window [(5495,5495)],op3,op0,window [(5607,5607)],op5,op2,op0,window [(5761,5761)],op3,op0,window [(5841,5841)],op2,op77,op0,window [(5964,5964)],op3,op0,window [(6222,6222)],op5,op0,window [(6267,6267)],op87,op0,window [(6404,6404)],op41,op0,window [(7282,7282)],op72,op16,op88,op0,window [(7893,7893)],op43,op0,window [(8519,8519)],op89,op2,op3,op2,op0,window [(9767,9767)],op4,op20,op2,op3,op74,op81,op0,window [(11364,11364)],op12,op0,window [(12134,12134)],op3,op2,op0,window [(13002,13002)],op3,op0,window [(13315,13315)],op2,op0,window [(13477,13477)],quadratics [[44618375172216219549160,89226852401742592394773]],op4,op0,window [(13812,13812)],op96,op97,op46,op0,window [(16888,16888)],op98,op8,op0,window [(19721,19721)],op2,op4,op13,op2,op0,window [(24518,24518)],op99,op2,op92,op2,op7,op0,window [(36709,36709)],op3,op2,op0,window [(41429,41429)],op4,op0,window [(44253,44253)],op3,op5,op0,window [(51178,51178)],op100,op101,op18,op2,op0,window [(251989,251989)],op3,op0,window [(395821,395821)],op102,op0,window [(553105,553105)],op48,op44,op8,window [(131,135)]]
def states75 : List Cell := [cell 143 147 263 4 3 4 [65],cell 143 158 162 4 3 4 [65,66,67],cell 146 150 154 4 3 4 [63,65,66,67],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block75 : Covers states74 states75 :=
  Covers.ofReplay (code := steps75) (by rfl)

private def steps76 : List Step := [op0,quadratics [[19163726395258434,37895390399083273]],op2,op4,window [(167,173)],op0,quadratics [[39999422915579047,79289170972393723]],op68,op0,op6,op13,window [(193,201)],op0,op0,op2,window [(236,248)],op3,op2,op3,op2,op28,op2,op7,op0,window [(634,634)],window [(726,729)],op3,op0,window [(804,804)],window [(957,962)],op25,op3,op5,op0,window [(1752,1752)],window [(2686,2727)],op0,op0,op0,op0,op8,op0,window [(3134,3134)],op0,window [(8284,8284)],window [(8686,8689)],op2,op0,window [(11624,11624)],op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op222,.skip .q [3,7],op2,op4,window [(157,162)],op0,quadratics [[39566775751622964,78387357931736988]],op13,window [(180,187)],op2,window [(217,226)],op3,op2,op3,op2,op28,op2,op7,window [(513,570)],op0,op0,op0,op9,op0,op0,op3,op0,window [(619,619)],window [(701,704)],op25,op3,op5,op0,window [(1063,1063)],quadratics [[5875334262345198136,11734147582601477347]],window [(1328,1337)],op8,op0,window [(1452,1452)],window [(1996,2016)],op0,op0,op0,op2,op0,window [(2195,2195)],window [(3733,3806)],op0,quadratics [[448728415747044331487022,897096435552461791823835]],op0,op0,op0,op0,op14]
def states76 : List Cell := [cell 147 335 338 4 3 4 [65],cell 147 346 350 4 3 4 [65,66],cell 158 162 166 4 3 4 [63,65,66,67],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block76 : Covers states75 states76 :=
  Covers.ofReplay (code := steps76) (by rfl)

private def steps77 : List Step := [op0,window [(3231,3231)],op0,window [(8210,8210)],window [(8572,8575)],op4,op0,window [(9715,9715)],op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op48,op84,op95,op13,window [(140,143)],op2,window [(161,165)],op0,op3,op2,op3,op2,op28,op2,op7,window [(282,295)],op0,op3,window [(312,327)],op0,op0,op23,op25,op3,op5,window [(395,420)],op0,op0,op8,window [(439,470)],op0,quadratics [[1820031079202685056,3627687701370772864]],op0,op0,op2,window [(489,528)],op0,op0,op0,op0,op14,window [(527,572)],op0,op0,op9,op0,op0,op0,quadratics [[23949803387251541690059,47774216135990543112326]],op4,window [(591,649)],op0,op0,op23,op0,op0,op0,quadratics [[32971644114290633725841,65790878263993875808457]],op3,window [(668,741)],op0,op0,op0,op0,op0,op0,op0,op0,quadratics [[46015168200389553036802,91844041973384216716115]],op19,op3,op2,op3,op0,window [(1011,1011)],window [(1186,1191)],op0,op34,op0,window [(1066,1066)],window [(1262,1267)],op32,op2,op3,op2,op4,op0,window [(4825,4825)],op0,window [(16106,16106)],window [(17068,17074)],op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,.prime .p [7,3,5],.skip .q [7,3,5],op2,window [(143,145)],op3,op2,op3,op2,op28,op2,op7,window [(231,238)],op0,op3,window [(250,259)],op25,op3,op5,window [(301,314)],op0,op6]
def states77 : List Cell := [cell 179 303 627 6 3 5 [65],cell 179 314 318 4 3 4 [65,66],cell 194 198 202 4 3 4 [63,65,66],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block77 : Covers states76 states77 :=
  Covers.ofReplay (code := steps77) (by rfl)

private def steps78 : List Step := [op0,op8,window [(326,341)],op0,op0,op2,window [(353,370)],op0,quadratics [[1680668181401241804,3347138706846717931]],op0,op14,window [(372,391)],op0,op4,window [(404,426)],op0,op0,op3,window [(438,464)],op0,op0,op19,op3,op2,op3,window [(564,608)],op0,op0,op0,op34,window [(580,627)],op0,op0,op23,op32,op2,op3,op2,op4,op0,window [(1009,1009)],quadratics [[27852463894815539544,55622340063562100282]],window [(1156,1160)],op3,op17,op11,op7,op4,op3,op0,window [(2389,2389)],window [(3421,3455)],op0,op5,op2,op0,window [(3210,3210)],op0,window [(5397,5397)],window [(5481,5481)],op3,op0,window [(3841,3841)],op0,window [(7459,7459)],window [(7620,7621)],op6,op0,op26,op29,op0,window [(8693,8693)],quadratics [[3257794438925467539287,6514470509742465934489]],op48,op70,op3,op2,op3,op2,op28,op2,op7,window [(191,195)],op3,window [(204,209)],op25,op3,op5,window [(237,243)],op8,window [(252,259)],op2,window [(268,276)],op0,op14,window [(279,288)],op0,op4,window [(296,306)],op3,window [(314,325)],op0,op23,op19,op3,op2,op3,window [(374,390)],op34,window [(381,398)],op32,op2,op3,op2,op4,window [(529,561)],op0,op0,op9,op3,op17,op11,op7,op4,op3,window [(760,828)],op0,op0,op0,op0,op0,op0,op0,op0,op0,quadratics [[331386340746674890795031,661573460095689299413024]],op5,op2,op0,window [(827,827)],quadratics [[37346090274510206313,74557089265897737350]],window [(907,909)],op0,quadratics [[422481784530764149048553,843569246439225754148086]],op3,op0,window [(864,864)],window [(951,953)],op0,op6,op26,op29,op0,window [(988,988)],window [(1104,1107)],op2,op3,op2,op0,window [(1259,1259)],window [(1453,1458)],op0,quadratics [[1382086033991764604612207,2761322425493851566255539]],op36,op0,window [(1326,1326)],window [(1544,1549)],op0,op6,op5,op0,window [(1610,1610)],window [(1943,1951)],op0,op0,op6,op22,op0,window [(1763,1763)],window [(2169,2180)],op0,op3,op2,op0,window [(2148,2148)],window [(2784,2801)],op0,op0,op0,op4,op0,window [(2309,2309)]]
def states78 : List Cell := [cell 195 707 710 6 3 4 [65],cell 195 718 722 4 3 4 [65],cell 202 206 210 4 3 4 [63,65,66],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block78 : Covers states77 states78 :=
  Covers.ofReplay (code := steps78) (by rfl)

private def steps79 : List Step := [window [(3060,3081)],op0,op0,op0,op30,op0,window [(2592,2592)],window [(3578,3606)],op0,op0,op8,op15,op0,window [(3552,3552)],window [(5708,5780)],op0,op0,op0,op2,op4,op35,op2,op38,op0,window [(10556,10556)],op10,op0,window [(21708,21708)],op44,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op48,op44,op48,.prime .p [5,3,7,11,3,5],op48,op221,.skip .q [7,3],op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24]
def states79 : List Cell := [cell 263 2078 2082 4 3 4 [65],cell12,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block79 : Covers states78 states79 :=
  Covers.ofReplay (code := steps79) (by rfl)

private def steps80 : List Step := [op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105,op5,op24,op8,op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op10,op117,op11,op27,op118,op3,op119,op3,op120,op4,op13,op18,op2,op3,op2,op16,op5,op82,op3,op103,op121,op122,op4,op131,op3,op2,op3,op10,op91,op3,op142,op3,op5,op2,op3,op42,op79,op143,op144,op2,op109,op16,op145,op3,op2,op45,op146,op3,op2,op147,op5,op93,op2,op123,op3,op148,op4,op3,op5,op2,op14,op149,op5,op2,op3,op8,op2,op4,op150,op33,op132,op28,op2,op7,op151,op110,op8,op2]
def states80 : List Cell := [cell 263 4954 4958 4 3 4 [65],cell12,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block80 : Covers states79 states80 :=
  Covers.ofReplay (code := steps80) (by rfl)

private def steps81 : List Step := [op152,op153,op12,op154,op2,op4,op3,op5,op155,op156,op3,op157,op13,op2,op158,op159,op22,op3,op2,op79,op5,op8,op2,op3,op2,op4,op94,op2,op3,op18,op10,op3,op12,op160,op2,op161,op162,op37,op3,op5,op2,op3,op163,op164,op2,op69,op16,op5,op2,op165,op133,op40,op14,op4,op124,op166,op167,op168,op2,op11,op4,op3,op169,op3,op90,op170,op2,op29,op2,op171,op172,op5,op173,op2,op4,op174,op25,op3,op175,op176,op2,op3,op177,op5,op2,op178,op4,op31,op2,op56,op179,op3,op2,op3,op180,op181,op3,op5,op8,op74,op2,op4,op3,op188,op2,op134,op3,op12,op3,op189,op3,op190,op7,op191,op192,op13,op2,op3,op2,op3,op193,op52,op194,op5,op50,op3,op2,op4,op3,op5,op195,op3,op135,op12,op3,op196,op197,op83,op2,op7,op125,op5,op18,op198,op182,op3,op2,op199,op5,op2,op136,op200,op201,op8,op202,op203,op137,op3,op10,op204,op2,op41,op205,op3,op82,op206,op2,op3,op26,op207,op2,op138,op208,op2,op7,op3,op2,op4,op3,op209,op2,op210,op211,op212,op3,op2,op33,op4,op3,op5,op213,op3]
def states81 : List Cell := [cell 263 8102 8106 4 3 4 [65],cell12,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block81 : Covers states80 states81 :=
  Covers.ofReplay (code := steps81) (by rfl)

private def steps82 : List Step := [op5,op214,op4,op183,op3,op24,op78,op215,op3,op2,op4,op223,op2,op3,op224,op230,op12,op11,op3,op139,op3,op53,op3,op231,op4,op3,op51,op3,op40,op4,op13,op232,op233,op3,op140,op30,op8,op225,op234,op27,op235,op91,op3,op236,op5,op2,op237,op7,op238,op3,op216,op184,op15,op2,op3,op2,op239,op3,op240,op5,op241,op45,op5,op217,op242,op243,op3,op2,op4,op3,op5,op111,op244,op4,op245,op246,op247,op3,op93,op2,op248,op249,op250,op2,op3,op2,op4,op3,op251,op2,op252,op253,op90,op11,op254,op255,op8,op126,op218,op3,op2,op11,op16,op5,op22,op3,op2,op256,op8,op21,op2,op4,op3,op257,op3,op258,op226,op259,op260,op2,op14,op37,op3,op5,op21,op8,op261,op33,op185,op2,op227,op265,op127,op266,op267,op2,op3,op2,op268,op269,op4,op3,op270,op7,op4,op271,op272,op186,op2,op273,op7,op69,op4,op20,op8,op2,op3,op274,op5,op2,op3,op15,op275,op14,op3,op2,op276,op3,op2,op277,op3,op5,op2,op278,op228,op21,op2,op16,op128,op279,op280,op3,op5,op2,op3,op2,op3,op10,op281,op18,op2,.prime .q [5,3,41]]
def states82 : List Cell := [cell 263 11402 11406 4 3 4 [65],cell12,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block82 : Covers states81 states82 :=
  Covers.ofReplay (code := steps82) (by rfl)

private def steps83 : List Step := [op17,op41,op282,op2,op3,op8,op283,op2,op16,op19,op7,op72,op46,op5,op284,op2,op4,op3,op5,op2,op11,op3,op10,op3,op285,op69,op286,op2,op287,op288,op289,op219,op290,op2,op291,op94,op8,op2,op27,op292,op15,op111,op10,op3,op12,.prime .q [17,3,31,41,3],op187,op19,op3,.prime .q [3,17,7,3],op46,.prime .q [3,5,47,3,61],.prime .q [3,7,31,3],op296,op3,op2,op16,op5,op2,op52,op297,op50,op11,op4,op3,op5,.prime .q [3,11,61,3],op293,op3,op12,op220,.prime .q [71,3],op4,op31,op24,op22,op4,op3,op5,op83,op8,op47,op13,op298,op5,op299,op3,op300,op2,op46,op17,op301,.prime .q [11,3,61],op302,op2,op3,.prime .q [3,79,7,3],op4,op3,op5,op2,op303,op13,.prime .q [3,11,17,3,13],op304,op305,op4,op3,.prime .q [3,5,59,3,7],op18,op139,op3,op128,op3,op21,op10,.prime .q [11,3,5,7,3,53],op2,op306,op3,op307,op44,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4]
def states83 : List Cell := [cell 275 1138 1142 4 3 4 [65],cell27,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block83 : Covers states82 states83 :=
  Covers.ofReplay (code := steps83) (by rfl)

private def steps84 : List Step := [op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24,op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105,op5,op24,op8,op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op10,op117,op11,op27,op118,op3,op119]
def states84 : List Cell := [cell 275 3898 3902 4 3 4 [65],cell27,cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block84 : Covers states83 states84 :=
  Covers.ofReplay (code := steps84) (by rfl)

private def steps85 : List Step := [op3,op120,op4,op13,op18,op2,op3,op2,op16,op5,op82,op3,op103,op121,op122,op4,op131,op3,op2,.prime .p [3,11,5,3],op44,op108,op130,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op222,.skip .q [3,7],op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2]
def states85 : List Cell := [cell 315 934 938 4 3 4 [65],cell 326 330 334 4 3 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block85 : Covers states84 states85 :=
  Covers.ofReplay (code := steps85) (by rfl)

private def steps86 : List Step := [op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op48,op70,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,.prime .p [13,3],.skip .q [13,3],op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op84,op95,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17]
def states86 : List Cell := [cell 347 502 506 4 3 4 [65],cell 358 362 366 4 3 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block86 : Covers states85 states86 :=
  Covers.ofReplay (code := steps86) (by rfl)

private def steps87 : List Step := [op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op44,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,.prime .p [3,5,11,3],op44,op48,op44,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,.prime .p [3,7,5,3,11],.skip .q [3,7,5,3,11],op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,.prime .p [3,5,7,3,13],op48,op44,op48,op84,op95,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op44,.prime .p [3,5,13,3],.prime .p [11,3],op44,op3,op0,op1,window [(28,28)],op0,window [(7,15)],op1,quadratics [[292569381,489059373]],op1,op1,op1,window [(17,29)],op0,op0,op0,op9,op0,op0,op0,op6,op0,op0,op1]
def states87 : List Cell := [cell 7 11 14 9 7 4 [157],cell 7 11 14 9 8 4 [157,202],cell 7 11 14 10 6 4 [157,202],cell 7 14 18 4 4 4 [85,94,103,112,130,139,148,157,166,175],cell15]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block87 : Covers states86 states87 :=
  Covers.ofReplay (code := steps87) (by rfl)

private def steps88 : List Step := [window [(60,60)],op1,window [(779,779),(7,7)],window [(7,7)],op1,op0,window [(175,175),(7,7)],window [(7,7)],window [(7,9)],op2,op0,op0,window [(9,11)],op1,op6,op1,op1,window [(21,41),(12,18)],op9,op0,op0,op0,op0,op6,op0,op0,quadratics [[28451150703,51243262841]],op0,window [(40,54),(17,20)],op1,op1,op1,op1,op6,op1,op1,op1,op6,op1,op0,window [(72,132),(22,26)],op1,op9,op1,op1,op1,op1,op1,op1,op1,op0,window [(154,154),(27,27)],op9,window [(190,238),(28,29)],op0,op0,op0,op0,op0,op0,op0,op0,op6,op0,op0,op0,op1,window [(1298,1298),(32,32)],op1,window [(2760,2760),(32,32)],op1,window [(4069,4069),(32,33)],window [(4212,4259),(32,33)],op1,op1,op1,op1,op1,op1,op6,op1,window [(33,35)],op0,op3,op2,op1,window [(139,139)],quadratics [[366792639568,726912718765]],op1,window [(793,793)],op1,window [(2814,2814)],window [(3120,3175)],op23,op1,op1,op1,op3,op2,window [(37,42)],op4,op3,op5,op2,op3,op2,op7,op4,op3,window [(131,136)],op39,op5,op2,op3,op8,window [(93,94)],op2,op3,op0,window [(13,15)],op0,op1,window [(102,102)],op1,window [(636,636),(14,14)],op1,window [(12460,12460),(14,14)],op1,window [(79873,79873),(14,14)],quadratics [[8685772078044280288064413,17371221725456800192745498]],op1,window [(4901087,4901087),(14,14)],window [(14,14)],window [(14,21)],op2,op3,op0,window [(45,55)],op1,op39,window [(29,104)],op0,op1,quadratics [[4215807449644,8024501400651]],op0,op0,op0,op0,op1,quadratics [[79923717509668,154524974510970]],op0,op0,op1,op39,op0,op0,op1,op0,op0,op9,op9,op0,op0,op1,op0,op1,op0,op0,op1,op0,op2,op0,op4,op3,op5,op2,op3,op2,window [(92,98)],op1,op6,op1,op7,op4,op4,window [(25,41)],op23,op9,op0,op0,op1,op6]
def states88 : List Cell := [cell 7 47 75 8 4 4 [130],cell 7 47 83 8 4 4 [130],cell 7 58 62 8 4 4 [112],cell15]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block88 : Covers states87 states88 :=
  Covers.ofReplay (code := steps88) (by rfl)

private def steps89 : List Step := [op0,op0,op0,op1,op6,op1,op0,op6,op0,op0,op0,op1,op0,op6,op0,op1,op0,op6,op0,op0,op1,op6,op1,op3,op5,op2,op3,op2,op7,op4,op3,op5,op2,op3,op8,op2,op0,op1,window [(12719,12719)],op4,op0,op1,window [(1501,1501)],window [(1920,1933)],op1,op1,op6,op13,op0,window [(689,757)],op1,op1,op9,op1,op1,op1,op1,op6,op0,op2,op3,window [(364,378)],op1,op2,op3,op2,window [(289,297)],op1,op23,op28,op2,window [(211,214)],op1,quadratics [[619491606035495581,1230260428785692224]],op7,window [(201,204)],op3,op25,op3,op5,window [(167,169)],op1,quadratics [[779365045820716683,1544897376615131281]],op8,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op0,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op1,window [(7082004,7082004)],op3,op5,op15,op2,op1,window [(18219,18219)],window [(19147,19150)],op3,op58,op12,op1,window [(9881,9881)],window [(10132,10133)],op3,op2,op11,op1,window [(7132,7132)],window [(7255,7256)],op4,op3]
def states89 : List Cell := [cell 7 1322 1326 11 4 4 [112],cell15]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block89 : Covers states88 states89 :=
  Covers.ofReplay (code := steps89) (by rfl)

private def steps90 : List Step := [op59,op2,window [(5008,5064)],op1,op1,op7,window [(4798,4849)],op1,op1,op45,op51,op57,op43,window [(3639,3665)],op1,op13,window [(3397,3420)],op1,op24,op18,op2,window [(3013,3030)],op1,op1,op16,op5,window [(2829,2844)],op2,window [(2748,2761)],op52,window [(2696,2709)],op2,op60,window [(2556,2567)],op1,op50,op61,window [(2325,2334)],op3,op53,op3,op2,window [(2130,2136)],op3,op10,op63,window [(2030,2036)],op2,op3,window [(1932,1937)],op1,op2,op64,op2,window [(1838,1842)],op3,window [(1820,1825)],op1,op2,window [(1812,1816)],op65,window [(1795,1799)],op2,window [(1719,1722)],op1,op56,op47,window [(1677,1681)],op13,window [(1645,1648)],op2,op27,window [(1609,1612)],op14,op66,op2,window [(1538,1541)],op7,window [(1528,1531)],op11,op67,window [(1499,1502)],op5,window [(1481,1483)],op71,op2,window [(1443,1445)],op4,window [(1435,1437)],op3,op17,op3,op24,window [(1397,1398)],op10,op3,window [(1368,1370)],op12,window [(1365,1367)],op3,op18,op73,op2,window [(1309,1310)],op3,window [(1303,1304)],op1,quadratics [[1139784333369807418269925,2276948493641900531360351]],op2,window [(1300,1302)],op1,op7,window [(1295,1296)],op4,op20,window [(1278,1280)],op21,window [(1268,1269)],op8,op75,window [(1253,1254)],op3,window [(1227,1228)],op76,op16,op19,window [(1205,1206)],op7,window [(1194,1195)],op41,op44,op2,op0,window [(10,15),(9,11),(9,10)],op9,op1,op6,op1,op9,op1,window [(19,30),(13,18),(11,16)],op0,op6,op0,op0,op0,window [(32,40),(19,22),(16,18)],op1,op1,op1,window [(65,76),(27,29),(22,23)],op23,op0,op9,op0,op6,window [(104,148),(33,36),(26,28)],op62,op0,op0,op1,op1,quadratics [[390367539090348310508,771929834864323948080]],op0,op0,op1,op0,op6,op0,op0,op0,op1,op23,op9,op3,op0,op1,window [(358,358),(25,26)],window [(33,35)],op0,op1,window [(1701,1701)],window [(13,13)],op2,op0,op1,window [(77,77),(25,25),(15,15)],window [(144,166),(30,31),(17,17)],op1,op1,op6,op1]
def states90 : List Cell := [cell 11 27 30 6 4 4 [102,107],cell 11 34 38 4 4 4 [87,92,97,102,104,107,112],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block90 : Covers states89 states90 :=
  Covers.ofReplay (code := steps90) (by rfl)

private def steps91 : List Step := [op0,op1,window [(1153,1153),(39,39)],window [(52,55)],op1,window [(103,135)],op0,op0,op0,op0,op39,op0,op1,window [(267,267)],window [(353,359)],op1,quadratics [[321257724655363729716,639800687074924768104]],op1,op0,window [(455,455)],window [(633,671)],op0,op0,window [(776,801)],op1,op1,quadratics [[6875705388152740031192544,13725594641350395118642059]],op0,op1,window [(1484,1484)],window [(1565,1579)],op1,op6,op1,op1,window [(1633,1712)],op9,op0,op0,op0,op0,op0,op0,window [(1732,1749)],op1,op1,window [(1809,1839)],op1,op0,op1,op62,op3,op0,op1,window [(3116,3116)],op0,window [(40,47)],op1,window [(106,139),(20,22)],op0,op0,op23,op0,op0,quadratics [[108589235158008279,214653728822150612]],op39,op0,window [(168,180),(22,22)],op68,window [(226,304),(23,24)],op0,op1,op0,op1,op0,op1,op0,op0,op1,op0,quadratics [[3310671262974854651671,6583863444410793653444]],op0,op1,op39,op2,op0,op0,window [(33,37),(22,24)],op1,op6,op1,op1,op6,window [(68,108),(34,42)],op1,op0,op0,op1,op1,op0,op0,op1,op0,op0,op6,op1,op6,op1,op6,op1,op4,window [(25,55),(25,30)],op0,op0,op0,op0,op0,op1,op6,op0,op3,op0,window [(47,50)],op1,quadratics [[8492181837894,16466178929277]],window [(31,58)],op0,op0,op0,op5,op0,window [(42,45)],window [(33,52)],op0,op0,op0,op1,op0,quadratics [[173260848022971172,335914151432515719]],op0,op2,op3,op1,window [(452,452)],window [(620,631)],op2,window [(306,371)],op1,op1,op1,op1,op1,op62,op39,op1,op1,op1,op107,op1,op1,quadratics [[4303611420307182459,8572244091164790096]],op7,op4,window [(135,142)],op3,op5,op2,op3,window [(83,85)],op8,window [(80,82)],op9,op2,op0,window [(57,60)],op1,op0,op1,window [(517,517)],window [(831,860)],op9,op1,op1,op6,op1,op1,op0,window [(2514,2514)],op3,op0,window [(50,52)],op0]
def states91 : List Cell := [cell 11 83 86 9 4 4 [97],cell 11 83 86 10 4 4 [97],cell 11 86 90 6 4 4 [92,97],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block91 : Covers states90 states91 :=
  Covers.ofReplay (code := steps91) (by rfl)

private def steps92 : List Step := [window [(229,267)],op1,op9,op1,op0,op1,window [(353,353)],quadratics [[27821617574026343929,55408148601739354681]],window [(448,454)],op1,op62,op1,window [(452,471)],op0,op0,window [(619,668)],op0,op1,quadratics [[3577810503253852241916041,7138336914025555498126217]],op0,op1,op0,op0,op1,op0,op0,op1,op0,op0,op1,op0,op2,op7,op4,op0,window [(104,144)],op0,op1,op0,op0,op0,op1,op0,op0,op1,op6,op1,op6,op0,op0,op1,op3,window [(61,113)],op23,op0,op9,op0,op0,op1,op0,op0,op0,op1,op0,op0,op0,op0,op0,op0,op1,op0,op6,op5,op2,op0,window [(501,566)],op1,op141,op1,op1,op3,op0,window [(357,385)],op1,op1,window [(73,85)],op9,op8,op2,op0,window [(239,249)],op1,op4,op13,op2,op3,op0,window [(145,148)],op2,op3,op2,op0,op28,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11]
def states92 : List Cell := [cell 11 1306 1310 8 4 4 [92],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block92 : Covers states91 states92 :=
  Covers.ofReplay (code := steps92) (by rfl)

private def steps93 : List Step := [op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op0,op1,window [(54776,54776)],window [(60883,60901)],op1,op1,op6,op16,op0,op1,window [(39197,39197)],window [(42194,42202)],op1,op5,op2,op0,op1,window [(19879,19879)],window [(20593,20595)],op1,quadratics [[249430117661132546332041278582038,498823901733426136720436561454953]],op52,op2,op0,op1,window [(14116,14116)],window [(14462,14462)],op60,op0,op1,window [(12896,12896)],window [(13180,13181)],op50,op61,op0,op1,window [(8594,8594)],window [(8712,8712)],op3,op53,op0,op1,window [(7249,7249)],window [(7330,7330)],op3,op0,window [(6540,6604)],op1,op1,op1,op1,op1,op1,op2,op0,window [(6416,6478)],op1,op1,op1,op1,op3,op10,op63,op2,op0,window [(5039,5074)],op1,quadratics [[42041630096440625657865022,84058240820240477998043962]],op3,op2,op64,op0,window [(4717,4747)],op1,op2,op0,window [(4340,4364)],op1,op1,op3,op2,op65,op0,op2,window [(3731,3748)],op1,op1,op56,op47,window [(3541,3556)],op1,op13,window [(3400,3414)],op2,window [(3298,3310)],op1,op27,op14,op66,window [(3114,3125)],op1,op2,op7,window [(2937,2946)],op1,op11,op67,op5,window [(2768,2776)],op71,window [(2722,2730)],op2,window [(2637,2644)],op4,op3,op17,op3,window [(2498,2504)],op1,op24,window [(2486,2492)],op10,window [(2452,2458)],op3,op12,window [(2388,2393)],op3,op18,window [(2328,2333)],op1,op6,op73,op2,window [(2221,2225)],op1,quadratics [[21559919840077098406864310,43090744111567422054416862]],op3,op2,op7,op4,op20,window [(2135,2139)],op21,window [(2106,2109)],op8,window [(2085,2088)],op1,op75,op3,op76,window [(1989,1992)],op16,window [(1960,1963)],op19,window [(1938,1940)],op7,op41,op46,op80,window [(1861,1863)],op2,window [(1833,1835)],op27,window [(1824,1826)],op4,op3,op5,op85,op10,window [(1756,1758)],op86,window [(1737,1739)],op3,op2,op4,window [(1693,1695)],op3,op5,op2]
def states93 : List Cell := [cell 11 2602 2606 9 4 4 [92],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block93 : Covers states92 states93 :=
  Covers.ofReplay (code := steps93) (by rfl)

private def steps94 : List Step := [op3,op2,op77,window [(1653,1655)],op3,op5,op87,op41,op72,op16,op88,window [(1549,1550)],op43,window [(1527,1528)],op89,window [(1515,1516)],op2,op3,window [(1495,1496)],op2,window [(1492,1493)],op4,op20,window [(1482,1483)],op1,op6,op2,window [(1473,1474)],op3,window [(1469,1470)],op74,op81,op48,op70,op3,op0,op1,window [(136,136)],window [(13,14)],window [(16,23),(13,13)],op1,op0,op6,op1,op1,op6,op0,op1,op6,op0,op0,op2,op0,op1,window [(152,152),(57,57),(16,16)],op1,window [(1516,1516),(87,87),(18,18)],window [(94,95),(18,18)],window [(25,38),(16,21)],op9,op1,op0,op6,op0,op1,op0,op6,op1,op1,op0,op6,op1,op3,op0,window [(48,59)],op1,op0,op1,window [(1174,1174),(25,26)],op23,window [(28,29)],op6,op1,window [(30,35)],op2,op0,window [(26,29)],op9,window [(59,134)],op0,op1,op0,op9,op9,op0,op0,op0,op1,op0,op1,op0,op1,op23,op4,op3,window [(31,70)],op0,op0,op0,op0,op1,op0,op0,op0,op0,op1,op0,op6,op1,op5,window [(33,61),(33,36)],op0,op0,op0,op0,op0,op2,op0,window [(119,131)],op23,window [(39,46)],op3,op0,window [(44,45)],op0,op1,window [(365,365)],window [(466,473)],op2,op0,op0,window [(263,310)],op1,op1,op1,op1,op1,op1,quadratics [[568077221638819921929,1130639226029817217701]],op7,op4,op0,op0,window [(126,132)],op1,op0,op1,window [(455,455)],window [(543,547)],op1,op6,op1,window [(559,602)],op0,op0,op0,op0,op0,op6,op0,window [(698,775)],op0,op9,op9,op0,op1,op0,op0,op1,op0,op0,op1,op0,op0,op6,op3,op0,op5,op2,op3,op0,op0]
def states94 : List Cell := [cell 15 143 146 7 4 4 [87],cell 15 143 146 8 4 4 [87],cell 15 146 150 4 4 4 [80,85,87],cell28]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block94 : Covers states93 states94 :=
  Covers.ofReplay (code := steps94) (by rfl)

private def steps95 : List Step := [window [(79,81)],op1,quadratics [[156921470760857118,308031432773085340]],op9,window [(147,166)],op0,op1,op0,op1,op0,op1,op0,quadratics [[1451795522492267382409,2876198754058297403795]],op0,op1,op0,op8,op0,op0,op1,window [(855,855),(77,77)],window [(1019,1025),(78,78)],op1,quadratics [[148479663252842828830187,296523054440996022531765]],op1,window [(140,156)],op0,op1,op0,op0,op1,op0,op6,op0,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op1,window [(13722,13722)],window [(17321,17357)],op4,op1,window [(6225,6225)],window [(6841,6846)],op1,quadratics [[297652625770519342361080831,595174760869434445546242449]],op3,op5,op2,op3,op26,window [(2345,2416)],op1,op1,op23,op1,op1,op1,op29,window [(1832,1872)],op1,op1,op2,op3,op2,op36,window [(1247,1262)],op5,window [(1070,1081)],op22,window [(1012,1021)],op1,op3,window [(932,939)],op2,window [(918,925)],op4,op30,op8,window [(814,819)],op15,window [(786,790)],op2,window [(761,765)],op1,quadratics [[230721717907857009762,460536418737124851853]],op4,op35,window [(723,727)],op1,op6,op2,op38,op10,op3,op12,op3,window [(613,615)],op21,window [(609,611)],op2,window [(597,599)],op1,op6,op4,window [(590,592)],op20,op2,op3,window [(561,563)],op2,window [(558,560)],op37,window [(552,554)],op31,op2,op49,op2,op4,window [(509,511)],op2,window [(81,134)],op9,op23,op0,op0,op0,op0,op0,op0,op1,op0,op6,op39,op4,op13,op0,window [(282,292)],op1,op112,op2,op0,window [(225,230)],op9,op1,op1,window [(99,102)],op3,op0,window [(206,210)],op2,op3,op0,window [(185,188)],op2,op28,op0,window [(170,172)],op0,op1,window [(6364,6364)]]
def states95 : List Cell := [cell 15 227 230 9 6 4 [85],cell 15 254 258 6 4 4 [85],cell28]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block95 : Covers states94 states95 :=
  Covers.ofReplay (code := steps95) (by rfl)

private def steps96 : List Step := [op1,window [(12689,12689)],window [(12916,12917)],op1,op6,op2,op7,op3,op25,op3,op0,op0,window [(444,454)],window [(543,600)],op0,op1,op0,op0,op1,op0,op6,op0,op5,op0,op0,window [(428,436)],window [(519,570)],op0,op0,op1,op0,op6,op0,op8,op2,op0,op0,window [(355,360)],op1,window [(415,446)],op0,op1,op23,op14,op0,op0,window [(337,342)],op1,quadratics [[4122299444738201553586,8208118643036325468230]],window [(392,419)],op0,op1,op6,op0,op4,op0,window [(316,385)],op0,op1,op0,op0,op0,op0,op0,op0,op0,op1,op6,op9,op68,op3,op0,window [(298,358)],op0,op0,op0,op0,op0,op0,op0,op0,op19,op3,op0,window [(270,318)],op0,op1,op0,op0,op0,op112,op0,op0,op0,op0,op1,op0,op6,op2,op0,window [(266,313)],op0,op0,op0,op0,op112,op0,op0,op1,op0,op6,op3,op0,window [(259,303)],op0,op0,op0,op0,op112,op34,op32,op2,op3,window [(229,252)],op0,op0,op0,op0,op0,op0,op9,op0,op0,op0,op1,op6,op0,op2,window [(231,249)],op0,op0,op0,op0,op9,op4,window [(235,245)],op0,op0,op0,op9,op44,op2,window [(22,38),(20,31),(15,20)],op9,op0,op1,op0,op1,op23,op9,op0,op1,op0,op6,op1,op3,window [(43,106),(19,22)],op0,op1,quadratics [[19816240381362,38313755534071]],op39,op0,op0,op1,op0,op0,op1,op0,op0,op1,op9,op23,op0,op1,op0,op2,window [(35,65)],op0,op0,op39,op0,op1]
def states96 : List Cell := [cell 23 39 107 6 5 4 [87],cell 23 46 50 4 4 4 [75,76,82,83,86,87],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block96 : Covers states95 states96 :=
  Covers.ofReplay (code := steps96) (by rfl)

private def steps97 : List Step := [op0,op6,op0,op4,op0,op1,window [(162,162),(81,81)],window [(235,245),(96,98)],op1,op9,op1,op0,window [(247,247)],window [(393,405)],op0,op0,window [(465,505)],op1,op68,op1,op1,op1,op1,op0,window [(1522,1522)],window [(1698,1736)],op0,op0,op0,op39,op0,op0,window [(2030,2046)],op0,window [(2354,2376)],window [(2424,2451)],op1,op1,op3,op0,window [(70,78)],op1,op0,window [(170,218),(33,34)],op1,op1,op1,op1,op9,op1,window [(229,233),(34,35)],op0,quadratics [[64722451626465542102,128604375220034464631]],op0,op6,op0,window [(315,332),(36,36)],op5,op0,window [(61,66),(44,47)],op1,quadratics [[429304538562822,838181423341953]],op1,op6,op0,window [(127,148),(71,77)],op1,op39,op1,quadratics [[69755982448310223,136645512394215855]],window [(157,193),(80,88)],op1,op1,op68,op1,op0,op1,op6,op0,op2,op3,op2,window [(45,49)],op0,op0,op1,op6,op0,op7,window [(49,62)],op0,op0,op0,op1,op4,op3,op5,op2,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op0,op1,window [(1171,1171)],window [(1263,1264)],op7,op0,window [(918,971)],op1,op1,op1,op1,op3,op0,window [(706,734)],op9,op25,op0,window [(658,682)],op1,op1,op3,op5,op0,window [(480,491)],op1,op1,op6,op8,op2,op0,window [(390,396)],op14,op0,window [(369,374)],op1,op4,op0,window [(343,347)],op1,op6,op3,op19,op0,window [(316,319)],op1,op3,op2,op3,op34,op0,op32,op2,window [(238,239)],op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35]
def states97 : List Cell := [cell 23 794 798 5 4 4 [75],cell 23 422 426 6 4 4 [76],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block97 : Covers states96 states97 :=
  Covers.ofReplay (code := steps97) (by rfl)

private def steps98 : List Step := [op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op1,window [(77698,77698)],op1,window [(112939,112939)],quadratics [[23065732905827889630253869352049,46130853133811109054881022709542]],window [(113145,113145)],op4,op54,op3,op55,op5,op42,op1,window [(5326,5326)],window [(5423,5423)],op14,op4,window [(4176,4232)],op1,op1,op1,op1,op3,op5,window [(3785,3830)],op1,op1,op1,op40,window [(3542,3580)],op1,op1,op33,op4,op3,window [(2893,2916)],op1,op1,op5,op15,op2,window [(2606,2625)],op1,op1,op3,op58,op12,op3,op2,window [(2176,2188)],op1,op9,op11,op4,window [(2070,2080)],op3,op59,op2,op7,op45,window [(1817,1825)],op51,op57,window [(1702,1707)],op43,op13,op24,op18,op2,window [(1513,1517)],op16,window [(1497,1501)],op5,op2,op52,window [(1429,1432)],op1,quadratics [[80441235720457970449163,160713836487174318668771]],op2,op60,window [(1388,1392)],op50,window [(1346,1349)],op61,op3,window [(1286,1288)],op53,window [(1281,1283)],op3,op2,op3,window [(1243,1245)],op10,window [(1239,1241)],op63,op2,window [(1189,1191)],op3,op2,op64,window [(1170,1172)],op2,window [(1145,1147)],op3,op2,op65,window [(1128,1130)],op1,op2,op56,window [(1092,1093)],op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3]
def states98 : List Cell := [cell 23 1046 1050 6 4 4 [76],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block98 : Covers states97 states98 :=
  Covers.ofReplay (code := steps98) (by rfl)

private def steps99 : List Step := [op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24,op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op0,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105,op5,op24,op8,op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op10]
def states99 : List Cell := [cell 23 3778 3782 7 4 4 [76],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block99 : Covers states98 states99 :=
  Covers.ofReplay (code := steps99) (by rfl)

private def steps100 : List Step := [op117,op11,op27,op118,op3,op119,op3,op120,op4,op13,op18,op2,op3,op2,op16,op5,op82,op3,op103,op121,op122,op4,op131,op3,op2,op3,op10,op91,op1,window [(135627,135627)],window [(139935,139939)],op1,op6,op3,op1,window [(99231,99231)],window [(101491,101493)],op142,op1,window [(95009,95009)],quadratics [[2550303483195941066402176428930,5100526441687090145507129099466]],window [(97075,97077)],op3,op1,window [(71038,71038)],window [(72169,72170)],op1,quadratics [[6874253009264714843918741420964900092,13748220269975863329644959553681335708]],op5,op2,op1,window [(63159,63159)],window [(64045,64046)],op3,op1,window [(59859,59859)],window [(60651,60651)],op42,op1,window [(58339,58339)],window [(59089,59090)],op79,op1,window [(51798,51798)],window [(52383,52384)],op143,op144,op2,op109,op1,window [(32621,32621)],window [(32841,32841)],op16,op145,op3,op1,window [(27230,27230)],window [(27379,27379)],op2,op45,op1,window [(26373,26373)],window [(26512,26512)],op146,op1,window [(25316,25316)],window [(25443,25443)],op3,op1,window [(23457,23457)],window [(23564,23564)],op2,op1,window [(23245,23245)],window [(23350,23350)],op147,op5,op1,window [(22057,22057)],window [(22151,22151)],op93,op2,op1,window [(20996,20996)],window [(21080,21080)],op123,op1,window [(20667,20667)],window [(20748,20748)],op3,window [(19745,19818)],op1,op1,op1,op1,op148,window [(19600,19672)],op1,op1,op4,window [(18150,18211)],op1,op1,op1,op6,op3,op5,op2,op14,window [(17131,17184)],op1,op1,op149,op5,op2,op3,op8,window [(15606,15649)],op1,op1,op1,op1,op1,op2,window [(15353,15395)],op1,op1,op1,op1,op4,op150,op33,window [(14504,14540)],op1,op132,window [(14291,14326)],op1,op1,op28,window [(14085,14119)],op1,op1,op2,op7,window [(13506,13537)],op1,op1,op6,op151,window [(13326,13356)],op1,op1,op110,op8,window [(12763,12790)],op1,op2,op152,op153,window [(11880,11902)],op1,op12,op154,window [(11288,11308)],op2,op4,op3,window [(10944,10962)],op1,op5,op155,op156]
def states100 : List Cell := [cell 23 5182 5186 7 4 4 [76],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block100 : Covers states99 states100 :=
  Covers.ofReplay (code := steps100) (by rfl)

private def steps101 : List Step := [op3,op157,window [(10201,10217)],op13,window [(9961,9976)],op2,op158,window [(9790,9804)],op159,window [(9626,9640)],op1,op22,op3,window [(9319,9331)],op2,op79,window [(9246,9258)],op1,op5,op8,op2,window [(9013,9024)],op3,window [(8968,8979)],op1,op2,op4,window [(8902,8913)],op94,window [(8837,8848)],op1,quadratics [[58757580836097683798041269578,117495219087156924790150027184]],op2,window [(8752,8763)],op3,window [(8711,8721)],op1,op18,op10,window [(8629,8639)],op1,quadratics [[57703899440427091682946132109,115387741937530328640849524400]],op3,op12,op160,op2,window [(8341,8350)],op161,window [(8304,8313)],op1,op162,window [(8179,8188)],op1,quadratics [[55602653837986220428500059580,111184918021032951609890258136]],op37,op3,window [(7993,8001)],op5,op2,op3,op163,op164,window [(7757,7764)],op2,op69,op16,op5,window [(7525,7532)],op1,op2,window [(7483,7490)],op165,op133,window [(7336,7343)],op40,window [(7285,7291)],op14,window [(7222,7228)],op4,window [(7185,7191)],op1,op124,window [(7149,7155)],op166,window [(7101,7107)],op167,op168,op2,op11,window [(6875,6880)],op4,op3,window [(6811,6816)],op169,window [(6800,6805)],op1,op3,op90,op170,window [(6600,6604)],op2,window [(6562,6566)],op29,window [(6543,6547)],op1,op6,op2,op171,window [(6460,6465)],op172,window [(6424,6429)],op1,op5,window [(6372,6376)],op1,op173,op2,op4,window [(6279,6283)],op174,window [(6254,6258)],op1,op25,window [(6173,6177)],op3,window [(6134,6138)],op175,window [(6127,6131)],op176,op2,window [(5971,5975)],op3,window [(5957,5960)],op177,op5,window [(5908,5912)],op2,op178,window [(5874,5877)],op4,window [(5834,5837)],op31,window [(5814,5817)],op2,window [(5788,5791)],op1,op6,op56,window [(5775,5778)],op179,window [(5749,5753)],op3,op2,op3,op180,op181,window [(5621,5624)],op1,op3,op5,window [(5535,5537)],op8,window [(5518,5521)],op1,op6,op74,window [(5501,5504)],op1,quadratics [[51704801024846170107101280936,103381414821224986871116308978]],op1,op2,window [(5485,5487)],op4,window [(5474,5477)],op3,window [(5458,5460)],op188,window [(5452,5455)],op2,window [(5420,5423)],op134,op3,window [(5379,5382)],op12,window [(5374,5376)],op3,op189,window [(5343,5346)],op3,op190,op7,op191]
def states101 : List Cell := [cell 23 6827 6830 7 4 4 [76],cell 23 6866 6870 7 4 4 [76],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block101 : Covers states100 states101 :=
  Covers.ofReplay (code := steps101) (by rfl)

private def steps102 : List Step := [window [(5246,5248)],op192,op13,op2,op3,window [(5137,5139)],op2,op3,window [(5124,5126)],op193,op52,op194,op5,window [(5030,5032)],op50,window [(5018,5020)],op3,window [(4998,5000)],op1,op2,op4,window [(4986,4988)],op1,op3,window [(4974,4976)],op5,op195,op3,op135,op12,op3,op196,op197,op83,op2,window [(4835,4837)],op7,window [(4828,4830)],op125,window [(4817,4819)],op5,window [(4803,4805)],op18,window [(4793,4794)],op1,quadratics [[57015973247665360109440306012,113996274367671116530779415542]],op198,op182,window [(4755,4757)],op3,op2,window [(4732,4733)],op1,op6,op199,window [(4725,4727)],op5,window [(4702,4704)],op1,op2,window [(4692,4694)],op136,window [(4686,4687)],op200,op201,window [(4657,4659)],op8,window [(4645,4646)],op202,op203,op137,op3,op10,window [(4581,4583)],op204,window [(4567,4568)],op2,op41,op205,op3,window [(4507,4508)],op1,quadratics [[61420696306366551042360699217,122800527226424210008920223465]],op82,op206,op2,op3,op26,window [(4463,4464)],op207,op2,op138,window [(4426,4427)],op208,op2,op7,op3,window [(4380,4381)],op2,op4,window [(4373,4374)],op1,quadratics [[64250344949164311045288183306,128456632532591462986480517026]],op3,op209,window [(4363,4364)],op2,window [(4348,4349)],op210,op211,window [(4319,4320)],op212,window [(4294,4295)],op3,window [(4280,4281)],op2,op33,op4,op3,op5,window [(4257,4258)],op213,op3,op5,window [(4224,4225)],op214,op4,window [(4200,4201)],op183,window [(4194,4195)],op3,window [(4181,4182)],op24,window [(4179,4180)],op78,op215,op3,op2,window [(4142,4143)],op4,window [(4138,4139)],op1,op6,op48,op70,op3,window [(19,19)],op2,op4,op0,op1,window [(265,265),(34,35)],window [(532,584),(37,37)],op1,window [(44,51)],op9,op39,op3,op0,window [(186,244)],op1,op1,op1,op9,op1,op1,op1,op1,op9,op5,op0,window [(135,160),(72,79)],op9,op1,op1,op1,op1,op6,op1,op1,op0,window [(676,676),(128,128)],op0,window [(1744,1744),(145,145)],window [(1856,1876),(145,146)],op0,op0,op0,op9,op0,op1,window [(2278,2278),(148,148)]]
def states102 : List Cell := [cell 27 63 66 7 8 4 [79,80],cell 27 63 66 8 6 4 [80],cell 27 74 78 4 4 4 [76,79,80],cell29]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block102 : Covers states101 states102 :=
  Covers.ofReplay (code := steps102) (by rfl)

private def steps103 : List Step := [window [(2689,2697),(149,149)],op1,op6,window [(171,174)],op1,op0,op6,op2,window [(53,92)],op0,op1,quadratics [[1295377710497481,2520121275371115]],op0,op0,op0,op0,op0,op1,quadratics [[474858746661176636,932130795509752143]],op0,op0,op1,op39,op3,window [(68,140)],op0,op1,op6,op0,op9,op0,op0,op0,op23,op9,op0,op0,op1,op2,window [(45,68)],op0,op0,op0,op0,op0,op1,quadratics [[523959719962542257,1022969509136369068]],op7,window [(56,98),(49,60)],op0,op0,op0,op0,op9,op0,op0,op1,op6,op0,op0,op0,op0,op1,op4,op0,op1,window [(3347,3347)],window [(71,79)],op0,op1,quadratics [[1623679822311525978,3180634167258222442]],op0,op1,op6,op3,window [(61,69)],op0,op0,op1,op6,op5,op2,op3,op0,window [(206,215)],op8,op0,window [(191,198)],op2,op0,window [(160,164)],op1,op0,op1,window [(2876,2876)],op1,window [(5336,5336)],window [(5455,5455)],op4,op0,window [(146,149)],op0,op1,window [(1069,1069)],window [(1266,1271)],op1,op0,window [(33322,33322)],op13,op2,op3,op2,op0,window [(109,111)],op1,quadratics [[316854389742931592,625145883392125510]],op0,window [(312,322)],op1,op1,window [(435,463)],op1,op0,op1,op0,op0,op6,op1,op0,op3,op2,op0,op0,window [(268,275)],op1,window [(355,371)],op107,op28,op2,op0,window [(200,251)],op0,op0,op9,op0,op1,op0,op6,op0,op7,op0,window [(191,236)],op0,op0,op1,op0,op6,op3,op0,window [(179,219)],op0,op1,op6,op25,window [(141,214)],op0,op0,op0,op0,op0,op0,op3,op5,window [(153,191)],op0,op0,op0,op0,op0,op0,op0,op0,op8,op2,window [(165,174)],op0,op0,op0,op0,op0,op1,op6]
def states103 : List Cell := [cell 27 327 347 10 4 4 [76],cell 27 334 338 4 4 4 [76],cell29]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block103 : Covers states102 states103 :=
  Covers.ofReplay (code := steps103) (by rfl)

private def steps104 : List Step := [op1,op6,op14,window [(169,170)],op44,op2,op0,op1,window [(266,266)],op1,window [(1009,1009)],window [(1430,1447)],op1,op1,op1,op6,op1,op0,window [(3260,3260)],window [(21,21)],op4,window [(32,40)],op3,window [(76,126),(51,69)],op0,op1,op9,op0,op0,op0,op1,op0,op0,op1,op0,op6,op0,op0,op1,op9,op0,op1,op0,op0,op1,op0,op6,op5,op0,op1,window [(503,503),(46,46)],op1,window [(1056,1056),(48,48)],window [(1137,1138),(48,48)],window [(55,60)],op1,op0,op6,op1,op2,op0,op1,window [(9493,9493),(148,148)],window [(166,167)],op1,op6,op1,window [(303,348)],op0,op0,op62,op0,op0,op6,op0,op0,window [(390,396)],window [(464,476)],op1,op0,op6,op0,op3,op0,op1,window [(394,394),(44,44)],window [(516,524),(45,45)],window [(52,56)],op2,op0,window [(278,331),(97,103)],op1,op39,op1,op1,op1,op6,op1,op1,op0,window [(7174,7174),(147,147),(50,50)],window [(156,157),(51,51)],window [(160,172),(51,52)],op0,op0,op7,op0,window [(183,201)],op1,op1,op1,op0,window [(504,504)],window [(634,639)],op9,op0,window [(653,661)],op1,quadratics [[893004813289913985644011,1781919535721376750635561]],window [(889,916)],op1,op0,op4,op0,window [(129,136),(69,71)],op9,op1,op6,window [(235,289),(91,98)],op0,op1,op9,op0,op1,op6,op1,op0,op1,op0,op1,op0,op1,op0,op1,op3,op0,window [(104,108)],window [(164,186)],op0,op1,op6,op1,op5,op2,op3,op8,window [(78,116)],op0,op1,op9,op0,op0,op0,op1,op0,op0,op1,op6,op2,window [(81,104)],op9,op0,op0,op1,op6,op0,op1,op0,op4,op48,op70,op4,op0,op1,window [(268,268)],window [(544,600)],op1,op1,op1,op1,op1,op0]
def states104 : List Cell := [cell 39 47 50 7 5 4 [77],cell 39 47 50 8 5 4 [77],cell 39 58 62 4 4 4 [71,75,77,79],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block104 : Covers states103 states104 :=
  Covers.ofReplay (code := steps104) (by rfl)

private def steps105 : List Step := [window [(1041,1041)],window [(1493,1512)],op0,quadratics [[84979193607616665493832,169787865795510630058854]],op0,op0,op3,window [(85,137),(40,49)],op0,op0,op62,op0,op1,op0,op1,op6,op0,op0,op1,op9,op0,op1,op5,window [(73,105),(37,44)],op0,op1,op0,op0,op1,op6,op0,op2,op0,window [(192,226),(53,56)],op1,op1,op1,op9,op1,window [(414,473),(63,64)],op0,op0,op0,op0,op0,op0,window [(594,609),(66,67)],op1,op6,op1,window [(719,745),(68,68)],op9,op1,op1,op0,op3,op0,window [(131,143),(47,49)],op9,op1,op1,quadratics [[7074344061729135,13715611088304809]],op39,window [(206,255),(55,58)],op1,op9,op1,op1,op1,op0,op9,op2,op0,window [(115,123),(45,46)],op62,window [(169,198),(51,54)],op1,op0,op1,op0,op6,op1,op7,window [(94,143),(49,49)],op0,op0,op0,op62,op23,op9,op0,op1,op0,op6,op1,op39,op4,window [(77,106)],op0,op1,op9,op0,op1,op0,op6,op3,window [(68,88)],op0,op0,op9,op5,op2,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op0,op1,window [(13963,13963)],quadratics [[1197030684843038034793481,2393804402241694624991723]],window [(17069,17096)],op1,op1,op3,op0,op1,window [(8166,8166)],window [(9108,9115)],op26,op29,op0,op1,window [(3749,3749)],window [(3920,3922)],op2,op3,op2,op36,op5,op0,window [(1526,1548)],op1,op22,op0,window [(1411,1429)],op1,op1,op1,op6,op3,op0,window [(1260,1274)],op2,op4,op0,window [(1188,1199)]]
def states105 : List Cell := [cell 39 707 2379 5 4 4 [71],cell 39 707 2387 5 4 4 [71],cell 39 718 722 4 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block105 : Covers states104 states105 :=
  Covers.ofReplay (code := steps105) (by rfl)

private def steps106 : List Step := [.composite .r 29,op1,op30,op0,window [(1125,1135)],op8,op15,op2,op4,op0,window [(941,947)],op1,op6,op35,op2,op38,op0,window [(848,853)],op1,op6,op10,op3,op0,window [(778,781)],op12,op3,op0,window [(740,743)],op21,op0,window [(734,737)],op2,op4,op0,window [(707,710)],op20,op2,op3,op2,op37,op31,op2,op0,window [(618,620)],op49,op2,op4,op54,op0,window [(586,587)],op3,op55,op5,op0,window [(549,550)],op42,op14,op0,op4,op0,op3,op0,op5,op0,op40,op33,op4,op3,op0,op5,op15,op2,op0,op3,op0,op58,op12,op0,op3,op2,op0,op11,op0,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24,op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op0,op1,window [(97398,97398)],window [(105646,105662)],op8,op75,op3,op76,op16,op0,op1,window [(21937,21937)],quadratics [[331408855109385169567880040827,662772392598814493951496467377]],window [(22298,22299)],op19,op0,op1,window [(19438,19438)],window [(19718,19718)],op7,op41,op0,op1,window [(15891,15891)],window [(16072,16073)],op6,op1,op46,op0,op1,window [(14891,14891)],window [(15048,15049)],op80,op2,op27,op4,op0,op1,window [(11407,11407)],window [(11494,11494)]]
def states106 : List Cell := [cell 39 2458 2462 6 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block106 : Covers states105 states106 :=
  Covers.ofReplay (code := steps106) (by rfl)

private def steps107 : List Step := [op3,op5,op0,window [(10756,10833)],op1,op1,op1,op85,op10,op0,window [(9556,9615)],op1,op1,op86,op0,window [(9009,9061)],op1,op3,op2,op0,window [(8104,8145)],op39,op1,op4,op0,window [(7948,7986)],op1,op1,op1,op3,op5,op0,window [(7654,7690)],op1,op1,op1,op2,op0,window [(7450,7484)],op1,op1,op3,op0,window [(7321,7353)],op2,op77,op3,op0,window [(6800,6827)],op1,op5,op87,op0,window [(6596,6621)],op39,op41,op0,window [(5868,5887)],op1,op72,op16,op0,window [(5656,5673)],op1,op88,op43,op0,window [(5254,5268)],op89,op2,op0,window [(4942,4954)],op1,op3,op0,window [(4894,4906)],op2,op0,window [(4871,4882)],op1,quadratics [[37267764605226013223445348486,74512585799976923567217551183]],op4,op20,op2,op0,window [(4673,4683)],op1,op129,op3,op0,window [(4632,4642)],op1,op74,op0,window [(4612,4622)],op1,op81,op0,window [(4552,4562)],op1,op12,op3,op0,window [(4351,4360)],op1,op2,op3,op0,window [(4300,4308)],op2,op4,op0,window [(4251,4259)],op1,op6,op96,op0,window [(4203,4211)],op1,op6,op97,op0,window [(4111,4119)],op1,quadratics [[33188442335052271192338123390,66352677208318653940745268058]],op46,op0,window [(4025,4032)],op1,op98,op8,op0,window [(3892,3899)],op2,op4,op0,window [(3830,3836)],op13,op0,window [(3794,3800)],op1,op2,op0,window [(3748,3753)],op99,op2,op0,window [(3681,3686)],op92,op0,window [(3659,3665)],op2,op7,op3,op2,op4,op0,window [(3509,3513)],op3,op5,op0,window [(3471,3476)],op100,op101,op0,window [(3400,3405)],op0,op1,window [(305802,305802)],window [(345194,345248)],op1,op18,op0,window [(3317,3321)],op0,op1,window [(94073,94073)],window [(97411,97415)],op0,op1,window [(335816,335816)],window [(382613,382677)],op1,op1,op0,window [(460334,460334)],op0,window [(464870,464870)],window [(465353,465367)],op0,op1,window [(553060,553060)]]
def states107 : List Cell := [cell 39 3315 3318 13 8 4 [71],cell 39 3315 3318 14 6 4 [71],cell 39 3326 3330 6 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block107 : Covers states106 states107 :=
  Covers.ofReplay (code := steps107) (by rfl)

private def steps108 : List Step := [window [(553195,553195)],op0,op1,window [(559621,559621)],window [(559759,559759)],op1,window [(560321,560341)],window [(560459,560479)],op0,op0,op6,op0,op0,op6,op2,op0,window [(3293,3297)],op0,op1,window [(78104,78104)],window [(80374,80376)],op0,op1,window [(194126,194126)],window [(208781,208800)],op1,op1,op0,window [(230107,230107)],op0,window [(231235,231235)],window [(231354,231358)],op0,window [(250991,251018)],op1,op0,window [(252333,252361)],op1,window [(252475,252507)],op1,op3,op102,op2,op3,op0,window [(3168,3171)],op0,op1,window [(40274,40274)],window [(40845,40846)],op0,op1,window [(58215,58215)],window [(59416,59417)],op1,op0,window [(61079,61079)],window [(61158,61167)],op0,window [(62403,62404)],window [(62485,62496)],op47,op104,op3,op0,window [(3088,3091)],op0,op1,window [(30272,30272)],window [(30585,30585)],op0,op1,window [(39399,39399)],window [(39930,39931)],op1,window [(40690,40729)],op0,op0,window [(41257,41298)],op0,op0,op22,op105,op5,op24,op8,op113,op15,op0,window [(2923,2925)],op0,op1,window [(19487,19487)],window [(19608,19609)],op6,op1,op0,op1,window [(22903,22903)],window [(23070,23071)],op1,window [(23333,23346)],op0,quadratics [[96138760847892380433524848388992232825,192265161880808113405293013901218012438]],window [(23507,23520)],op0,op2,op3,op78,op17,op114,op106,op0,window [(2806,2809)],op0,window [(15269,15339)],op1,quadratics [[349945509366349546353348721801062,699822271664653063399837086516393]],op1,op1,op1,op1,op1,op0,op1,window [(17289,17289)],window [(17379,17380)],op1,window [(17533,17540)],window [(17626,17634)],op0,op115,op116,op5,op2,op0,window [(2708,2710)],op0,window [(12755,12802)],op1,op1,op0,window [(14135,14192)],op1,op1,op1,window [(14297,14361)],op1,op1,op1,op3,op0,window [(2700,2702)],op0,window [(12571,12617)],op1,op1,op0,window [(13910,13965)],op1,op1,op1,window [(14067,14129)],op1,op1,op1,op2,op0,window [(2696,2698)],op0,window [(12482,12527)],op1,op1,op23,op1,op0,window [(13800,13855)],op1,op1,op1,window [(13956,14016)],op1,op1,op62,op3,op10,op0,window [(2683,2685)],op1,quadratics [[33822624897354943383672434883,67607459158239784926831145571]],op0,window [(12222,12265)]]
def states108 : List Cell := [cell 39 3759 24455 9 4 4 [71],cell 39 3759 24483 9 4 4 [71],cell 39 3759 24503 9 4 4 [71],cell 39 3759 24527 9 4 4 [71],cell 39 3759 3762 10 4 4 [71],cell 39 3778 3782 6 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block108 : Covers states107 states108 :=
  Covers.ofReplay (code := steps108) (by rfl)

private def steps109 : List Step := [op1,op1,op1,op1,op0,window [(13484,13535)],op1,op1,window [(13632,13689)],op1,op1,op1,op117,op11,op27,op0,window [(2628,2630)],op0,window [(11158,11193)],op1,op1,op1,op1,op0,window [(12200,12241)],op1,op1,op6,window [(12321,12367)],op1,op0,op1,op1,op118,op3,op119,op3,op0,window [(2552,2554)],op0,window [(9910,9936)],op0,window [(10724,10754)],op1,op1,op1,window [(10817,10851)],op1,op120,op0,window [(2549,2551)],op1,op6,op0,window [(9859,9885)],op1,op1,op0,window [(10664,10694)],op1,window [(10756,10789)],op1,op0,op6,op4,op0,window [(2512,2514)],op0,window [(9334,9356)],op1,op1,op1,op0,window [(10052,10078)],op1,window [(10134,10163)],op1,op1,op13,op18,op0,window [(2490,2492)],op0,window [(9033,9054)],op1,op0,window [(9704,9728)],window [(9780,9807)],op1,op1,op2,op3,op0,window [(2475,2476)],op0,window [(8832,8852)],op0,window [(9473,9495)],op1,quadratics [[70032027160542193943913379199422783,140041880592197984855679897864556663]],window [(9545,9571)],op1,.composite .r 41,op2,op16,op0,window [(2465,2467)],op23,op0,window [(8717,8736)],op1,op0,window [(9340,9362)],op1,op1,window [(9411,9435)],op23,op1,op1,op0,op6,op5,op82,op3,op103,op121,op122,op0,window [(2394,2395)],op0,window [(7882,7897)],window [(8389,8464)],op0,op0,op1,op0,op6,op0,op1,op4,op131,op0,window [(2372,2374)],op0,window [(7655,7669)],window [(8132,8203)],op0,op0,op0,op3,op2,op0,window [(2354,2356)],op0,window [(7470,7483)],op1,window [(7923,7990)],op0,op1,op0,op1,op6,op0,op0,op0,op3,op10,op91,op0,window [(2334,2335)],op0,window [(7271,7283)],window [(7700,7763)],op0,op0,op0,op1,op0,op1,op3,op0,window [(2319,2321)],op0,window [(7131,7143)],window [(7543,7603)],op0,op1,op0,op1,op0,op0,op0]
def states109 : List Cell := [cell 39 4223 15179 12 4 4 [71],cell 39 4223 15183 10 4 4 [71],cell 39 4226 4230 6 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block109 : Covers states108 states109 :=
  Covers.ofReplay (code := steps109) (by rfl)

private def steps110 : List Step := [op1,op0,quadratics [[20262084343614940664678975485733385421,40516161013270224372067014794392049217]],op0,op1,op142,op0,window [(2317,2318)],op0,window [(7108,7120)],window [(7517,7577)],op0,op1,quadratics [[55276960559850702488917395324541094,110531866207941694343709123524402421]],op0,op1,op0,op0,op0,op0,op0,op1,op3,op0,window [(2298,2299)],op0,window [(6933,6944)],window [(7322,7379)],op0,op1,op5,op0,window [(2296,2297)],op1,op6,op0,window [(6912,6923)],op1,window [(7298,7355)],op2,op3,op42,op0,window [(2282,2283)],op0,window [(6789,6799)],op1,window [(7161,7215)],op0,op1,op79,op143,op144,op0,window [(2243,2244)],op1,quadratics [[42763503678042663072445785126,85469862367826081504429299954]],op0,window [(6452,6461)],window [(6787,6835)],op0,op1,op0,op0,op1,op2,op0,window [(2218,2219)],op0,window [(6250,6258)],op1,window [(6564,6609)],op0,op1,op0,op39,op109,op16,op145,op0,op0,window [(6110,6118)],window [(6410,6452)],op0,op3,op0,op0,window [(5992,5999)],window [(6280,6321)],op0,op0,op2,op45,op0,op0,window [(5950,5957)],window [(6233,6274)],op0,op0,op1,op146,op0,op0,window [(5894,5901)],op1,window [(6173,6212)],op0,op3,op2,op0,op0,window [(5774,5781)],window [(6041,6079)],op0,op1,op0,op62,op0,op147,op0,op0,window [(5749,5755)],window [(6013,6050)],op0,op0,op1,op5,op93,op0,op0,window [(5661,5667)],window [(5917,5953)],op0,op0,op23,op2,op123,op0,op0,window [(5601,5607)],window [(5852,5887)],op0,op1,op0,op0,op1,op3,op148,op4,op3,op0,op0,window [(5366,5371)],window [(5596,5628)],op5,op0,op0,window [(5355,5361)],window [(5584,5616)],op0,op2,op14,op0,op0,window [(5304,5309)],window [(5528,5559)],op0,op1,op149,op0,op0,window [(5274,5279)],window [(5496,5526)],op0,op1,op6,op0,op5,op2,op0,op0,window [(5176,5181)],op1,window [(5390,5419)],op0,op0,op1,op6,op0,op0,op1,op3]
def states110 : List Cell := [cell 39 4763 4766 6 4 4 [71],cell 39 4766 4770 6 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block110 : Covers states109 states110 :=
  Covers.ofReplay (code := steps110) (by rfl)

private def steps111 : List Step := [op0,op0,window [(5157,5162)],window [(5369,5399)],op0,op0,op1,op6,op0,op8,op2,op0,op0,window [(5120,5125)],window [(5329,5358)],op0,op1,op0,op4,op150,op33,op0,op0,window [(5022,5027)],window [(5223,5250)],op132,op28,op2,op7,op0,op0,window [(4897,4901)],window [(5088,5114)],op0,op0,op1,op6,op0,op151,op110,op0,op0,window [(4826,4830)],window [(5011,5036)],op0,op1,quadratics [[45066675769192982567725116501207156,90106381654634903870218742630149620]],op0,op8,op2,op0,op0,window [(4773,4777)],window [(4954,4979)],op0,op0,op152,op153,op0,op0,window [(4665,4669)],window [(4838,4861)],op12,op154,op0,op0,window [(4571,4574)],window [(4737,4759)],op0,op2,op0,op0,window [(4545,4548)],window [(4709,4731)],op0,op0,op0,op1,op4,op0,op0,window [(4533,4536)],window [(4695,4717)],op0,op3,op5,op0,op0,window [(4507,4510)],op1,quadratics [[116982555138058222988705314393472,233887277572014273885069229262336]],window [(4668,4690)],op0,op129,op155,op156,op3,op0,op0,window [(4388,4391)],op1,op6,window [(4540,4561)],op0,op0,op1,op6,op0,op0,op157,op0,op0,window [(4382,4385)],window [(4534,4554)],op0,op13,op0,op0,window [(4337,4340)],op1,quadratics [[118520758003551566334917713123677,236959570334927274999690720094627]],window [(4486,4506)],.composite .r 67,op0,op2,op158,op0,op0,window [(4304,4307)],window [(4451,4470)],op0,op1,quadratics [[45898604413104934821195240286117857,91766286793156029879800822642684588]],op0,op159,op22,op3,op2,op79,op5,op0,op0,window [(4176,4179)],window [(4314,4332)],op8,op0,op0,window [(4161,4164)],window [(4298,4316)],op2,op0,op0,window [(4147,4149)],window [(4283,4301)],op0,op0,op3,op2,op4,op0,op0,window [(4123,4126)],window [(4258,4275)],op0,op1,op0,op0,op0,op1,op6,op94,op0,op0,window [(4109,4112)],op1,window [(4243,4260)],op0,op1,quadratics [[46902170088520702940529367127862205,93771193767095796398203247028377382]],op0,op1,op2,op3,op0,op0,window [(4082,4084)],window [(4214,4231)],op0,op0,op18,op0,op0]
def states111 : List Cell := [cell 39 5427 5430 9 4 4 [71],cell 39 5427 5430 10 4 4 [71],cell 39 5438 5442 6 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block111 : Covers states110 states111 :=
  Covers.ofReplay (code := steps111) (by rfl)

private def steps112 : List Step := [window [(4077,4080)],op1,window [(4209,4226)],op0,op1,op6,op0,op0,op10,op3,op12,op0,op0,window [(4037,4040)],window [(4166,4183)],op160,op2,op0,op0,window [(3999,4001)],window [(4125,4142)],op0,op1,op6,op0,op0,op1,op6,op161,op162,op0,op0,window [(3961,3963)],window [(4085,4101)],op0,op1,op6,op37,op3,op5,op0,op0,window [(3913,3915)],window [(4034,4050)],op0,op1,op6,op0,op2,op0,op0,window [(3901,3903)],window [(4022,4037)],op0,op3,op0,op0,window [(3894,3896)],window [(4013,4029)],op0,op1,quadratics [[48668676428478477992554174870732545,97300987718913840111864292372286992]],op0,op0,op1,op6,op0,op163,op164,op2,op0,op0,window [(3834,3835)],window [(3949,3964)],op69,op16,op0,op0,window [(3815,3817)],window [(3930,3945)],op0,op1,op5,op2,op0,op0,window [(3790,3792)],window [(3904,3918)],op0,op0,op165,op133,op40,op14,op0,op0,window [(3722,3724)],window [(3832,3845)],op4,op124,op0,op0,window [(3703,3704)],window [(3811,3825)],op0,op1,op6,op0,op166,op0,op0,window [(3690,3691)],window [(3797,3811)],op0,op1,quadratics [[51251940380868133352975296556325870,102463408052838209104440797279676981]],op167,op168,op0,op0,window [(3655,3657)],window [(3760,3774)],op0,op0,op2,op0,op0,window [(3634,3635)],window [(3738,3751)],op11,op4,op3,op0,op0,window [(3610,3611)],window [(3712,3726)],op169,op0,op0,window [(3607,3608)],op1,quadratics [[137880606356936693389977593299639,275646598744006158813385741768957]],window [(3709,3722)],op3,op0,op0,window [(3567,3568)],window [(3667,3679)],op90,op170,op2,op0,op0,window [(3539,3540)],op1,quadratics [[141521730096736724987705075305888,282923560394401089800787747540186]],window [(3637,3650)],op0,op1,quadratics [[53956350769591490337494687148105618,107868219799069716007695605413212705]],op29,op0,op0,window [(3533,3535)],op1,quadratics [[141791510956916914727857397651691,283462689656096885475095061615675]],window [(3631,3644)],op0,op2,op171,op172,op0,op0,window [(3498,3500)],op1,window [(3595,3607)],op0,op1,op6,op0,op5,op173,op0,op0,window [(3475,3476)],window [(3570,3582)],op0,op1,op6,op0,op1,op6]
def states112 : List Cell := [cell 39 6135 7163 12 5 6 [71],cell 39 6158 6162 6 4 4 [71],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block112 : Covers states111 states112 :=
  Covers.ofReplay (code := steps112) (by rfl)

private def steps113 : List Step := [op0,op0,op2,op4,op0,op0,window [(3455,3456)],window [(3548,3560)],op174,op25,op0,op0,window [(3423,3424)],window [(3515,3526)],op0,op3,op175,op176,op2,op3,op177,op5,op2,op0,op0,window [(3333,3334)],window [(3420,3431)],op178,op0,op0,window [(3328,3330)],op1,window [(3415,3426)],op4,op0,op0,window [(3316,3317)],window [(3402,3413)],op0,op31,op2,op56,op0,op0,window [(3296,3297)],window [(3382,3392)],op179,op0,op0,window [(3288,3289)],window [(3373,3384)],op0,op1,quadratics [[60735938835274132240177543966162107,121417890169371250995548812927058800]],op3,op2,op0,op0,window [(3264,3265)],window [(3347,3358)],op0,op1,quadratics [[61601679792161753964662598070859485,123148177428652154439815610486487209]],op3,op0,op0,window [(3260,3261)],window [(3343,3353)],op0,op1,quadratics [[61757441247704277379047142614877348,123459494655734405941462838509924400]],op0,op180,op181,window [(3273,3339)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op1,op6,op0,op0,op0,op3,op5,window [(3303,3308)],op84,op95,op3,window [(51,62)],op0,op1,op0,op1,op6,op5,window [(46,54)],op0,op1,op39,op2,window [(76,98),(39,42)],op0,op1,op9,op0,op1,op6,op0,op3,window [(64,78)],op0,op1,op6,op0,op2,window [(60,72)],op7,window [(54,63)],op0,op44,op5,window [(43,48),(33,36)],op0,op1,quadratics [[10583503265974256,20461490572229403]],op2,op0,op1,window [(2764,2764)],op3,op2,window [(92,111)],op0,op0,op7,op0,window [(175,191),(78,82)],op1,op1,op6,op1,op9,window [(222,253),(87,91)],op1,op0,op1,op1,op9,op1,op4,op0,op1,window [(1058,1058)],window [(1698,1738)],op1,op39,op3,window [(61,65)],op5,op0,window [(303,332),(96,99)],op23,op1,op6,op1,op1,window [(476,496),(109,110)],op0,op6,op0,window [(546,575),(112,114)],op0,op0,op0,op0,op1,op6,op0,op2,op3,op8,window [(170,227)],op0,op0,op0]
def states113 : List Cell := [cell 59 147 447 6 4 4 [71],cell 59 158 162 4 4 4 [70,71],cell 62 66 70 4 4 4 [65,66,67,68,69,70,71,72,73,74,75,76]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block113 : Covers states112 states113 :=
  Covers.ofReplay (code := steps113) (by rfl)

private def steps114 : List Step := [op1,op0,op2,op4,window [(133,165)],op39,op0,op0,op23,op0,op0,op13,op0,op1,window [(884,884),(121,121)],window [(995,998),(122,123)],window [(141,146)],op23,op2,op0,window [(492,520),(109,110)],op9,op1,op1,op0,window [(1190,1190),(125,125)],window [(1318,1321),(126,126)],op0,op0,window [(1362,1366),(127,127)],window [(1533,1542),(128,128)],op141,op3,op2,window [(105,119)],op0,op0,op3,op0,window [(337,347)],op1,quadratics [[85235282482930217283,169716306918233764025]],op39,op1,op6,window [(563,623),(112,114)],op9,op1,op0,op1,op0,op1,op0,op1,op0,op1,op0,op1,op0,op1,op0,op23,op1,op0,op1,op0,op1,op0,op1,op0,op1,op0,op6,op0,op6,op2,op28,op0,window [(289,296)],op1,window [(442,477)],op0,op1,op0,op1,op0,op1,op2,op7,op0,window [(215,218)],window [(289,302)],op0,op1,op9,op3,window [(201,274)],op0,op9,op0,op9,op23,op0,op0,op0,op25,op3,window [(180,236)],op9,op0,op0,op0,op0,op9,op5,window [(177,231)],op0,op9,op0,op0,op0,op0,op9,op8,window [(169,219)],op0,op23,op0,op9,op0,op0,op0,op0,op2,window [(165,208)],op0,op23,op0,op9,op0,op0,op0,op14,op4,window [(175,194)],op23,op0,op9,op0,op0,op0,op0,op1,op6,op0,op1,op0,op3,window [(181,186)],op19,op108,op130,op2,op3,op2,op7,op4,op0,window [(340,389)],op1,op1,op1,op68,op1,op1,window [(527,546)],op68,op0,window [(649,685)],op0,op1,op0,op0,op0,op0,op1,op3,op5,window [(189,256)],op0,op1,op0]
def states114 : List Cell := [cell 63 123 399 5 4 4 [71],cell 63 123 447 4 4 4 [71],cell 63 123 479 4 4 4 [71],cell 63 134 138 4 4 4 [70,71],cell 74 78 82 4 4 4 [65,66,67,68,69,70,71,72,73,74]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block114 : Covers states113 states114 :=
  Covers.ofReplay (code := steps114) (by rfl)

private def steps115 : List Step := [op1,op6,op0,op0,op1,op0,op6,op2,op3,op0,op1,window [(2616,2616)],op1,window [(5438,5438)],window [(5608,5609)],op8,window [(126,152)],op0,op39,op0,op0,op23,op0,op1,op0,op2,op0,window [(570,630)],op1,op1,op1,op1,op1,op1,op23,op1,op1,op1,op1,op23,op1,op0,window [(1405,1405)],window [(1552,1555)],op0,op0,window [(1814,1828)],op9,window [(2066,2088)],op9,op1,op1,op0,op6,op1,op0,op4,window [(105,121)],op0,op1,op6,op0,op13,op0,window [(319,333),(97,98)],op1,quadratics [[4543526753618910203,8949373267695697748]],window [(479,530),(108,110)],op1,op0,quadratics [[103064810823713023818869,205486807587673271491036]],op1,op0,op9,op1,op1,op0,op1,op0,op9,op2,op0,window [(248,255)],window [(335,356),(99,100)],op1,op0,op39,op1,op0,op6,op1,op1,op0,op3,op2,op3,window [(201,265)],op0,op9,op0,op9,op23,op0,op1,op0,op2,op28,window [(183,234)],op9,op0,op0,op0,op0,op9,op2,op7,window [(150,182)],op0,op1,op6,op0,op0,op0,op23,op0,op0,op1,op3,window [(143,172)],op9,op0,op0,op0,op0,op25,op3,window [(151,156)],op0,op5,window [(153,154)],op48,op70,op3,op0,op1,window [(395,395)],window [(517,525)],op1,window [(556,568)],op0,op0,window [(831,882)],op0,op1,op0,op0,op1,op0,op1,op6,op0,op2,op7,window [(80,89)],op9,op0,op1,op6,op0,op1,op6,op0,op1,op4,window [(129,152)],op0,op1,op39,op0,op0,op23,op0,op1,op6,op0,op3,op5,window [(99,110)],op0,op0,op1,op6]
def states115 : List Cell := [cell 75 134 138 4 4 4 [71],cell 82 86 90 4 4 4 [65,66,67,68,69,70,71,72,73]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block115 : Covers states114 states115 :=
  Covers.ofReplay (code := steps115) (by rfl)

private def steps116 : List Step := [op2,op3,op8,window [(78,85)],op0,op1,op6,op0,op44,op2,op7,op4,window [(98,109)],op0,op0,op1,op3,op5,window [(79,86)],op0,op1,op6,op0,op2,op3,op0,op1,window [(2811,2811)],op1,window [(6358,6358)],window [(6592,6594)],op8,op0,op1,window [(1378,1378)],window [(1860,1878)],op1,op9,op1,op1,op9,op1,op1,op0,window [(7653,7653)],window [(9836,9872)],op0,op0,op0,op0,op0,op0,quadratics [[297247542103472786014518969691154,594404762865248200286903698034598]],op2,op4,op0,window [(432,462)],op1,op1,op1,op1,op1,op6,op1,window [(582,649)],op9,op1,op1,op1,op9,op23,op1,op1,op0,op1,op0,op13,op2,op3,op2,window [(218,259)],op0,op9,op0,op0,op0,op0,op0,op9,op0,op1,op0,op0,op1,op0,op6,op1,quadratics [[3043844840599072375190609350,6052432791317232630673762692]],op3,op2,window [(195,227)],op9,op0,op0,op1,op0,op6,op9,op0,op1,op0,op6,op28,op2,op7,op3,window [(143,159)],op0,op1,op6,op0,op25,window [(141,157)],op0,op1,op6,op0,op48,op70,op7,op4,op3,op5,op2,op3,op0,op1,window [(710,710)],window [(827,831)],op1,quadratics [[2407815111670750707142043,4806916794049503048222392]],op1,op1,window [(1155,1190)],op0,window [(1498,1571)],op9,op0,op0,op0,op1,op8,op0,window [(562,631)],op1,op23,op1,op9,op1,op1,op1,op9,op23,op1,op1,op6,op1,window [(809,826)],op0,window [(954,983)],op0,op0,op9,op0,op1,op6,op0,op0,op1,op6,op0,op2,op4,op0,window [(297,310)],op1,window [(354,377)],op1,op1,op0,op6,op9]
def states116 : List Cell := [cell 87 178 182 4 4 4 [68,69],cell 94 98 102 4 4 4 [65,66,67,68,69,70,71,72]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block116 : Covers states115 states116 :=
  Covers.ofReplay (code := steps116) (by rfl)

private def steps117 : List Step := [op13,op2,op3,op2,window [(177,201)],op0,op0,op3,op2,window [(162,181)],op0,op1,op68,op0,op28,op2,op0,op1,window [(9223,9223)],op1,window [(21540,21540)],window [(22003,22005)],op7,op3,op0,op1,window [(1492,1492)],window [(1621,1623)],op1,op0,window [(7719,7719)],window [(9578,9606)],op0,op0,op0,op1,window [(13112,13112)],window [(13247,13247)],op1,op0,window [(19561,19561)],window [(19673,19679)],op0,window [(19863,19864)],window [(19979,19986)],op0,op1,quadratics [[8565910258749339288025821796752335031941478,17130534409156942206772075821493603719182299]],op25,op3,op0,window [(802,833)],op1,op1,window [(1418,1471)],op0,op0,op0,op0,op0,op6,op0,window [(1514,1577)],op0,op141,op0,op0,op5,op0,window [(750,775)],op1,op1,op1,op1,op1,window [(1262,1304)],op0,op0,op0,op0,op0,window [(1336,1384)],op0,op0,op0,op8,op0,window [(632,649)],op1,window [(960,1026)],op1,op0,op1,op0,op39,op1,op0,op1,op0,op1,op0,op2,op14,op4,op3,op0,window [(425,430)],window [(552,570)],op1,op0,op1,op0,op1,op0,op19,op3,op0,window [(370,374)],op1,window [(463,475)],op1,op0,quadratics [[14552599924779916366229545,29011312128574629531539823]],op1,op0,op2,op3,op34,op32,op2,window [(290,350)],op0,op0,op0,op0,op0,op1,op3,op2,window [(281,336)],op0,op1,quadratics [[6023976218308106175928,11984094283122356418727]],op112,op0,op0,op0,op0,op1,quadratics [[15421700578900931067491607,30704466933374611881729119]],op4,op3,window [(267,317)],op0,op0,op112,op0,op0,op17,op11,window [(254,298)],op0,op0,op0,op0,op112,op0,op7,window [(259,290)],op0,op0,op0,op112,op4,window [(265,282)],op0,op0,op0,op1,op6,op3,op5,window [(273,274)],op221,.skip .q [7,3],op4,window [(168,197)],op0,op1,op23,op0,op1]
def states117 : List Cell := [cell 95 107 359 5 6 4 [70],cell 95 107 379 4 4 4 [70],cell 95 107 383 4 4 4 [70],cell 95 107 387 4 4 4 [70],cell 95 118 122 4 4 4 [68,70],cell 106 110 114 4 4 4 [65,66,67,68,69,70,71]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block117 : Covers states116 states117 :=
  Covers.ofReplay (code := steps117) (by rfl)

private def steps118 : List Step := [op6,op1,op9,op0,op1,op0,op1,op3,op5,window [(120,132)],op62,op23,op0,op1,op2,window [(103,111)],op0,op3,window [(95,101)],op0,op1,op6,op9,op8,op2,window [(84,88)],op4,op13,op2,op3,op2,op0,op1,window [(6062,6062)],op1,window [(14148,14148)],window [(14524,14526)],op3,op2,op28,op2,op0,window [(512,529)],op1,window [(666,705)],op1,op0,op7,op3,op0,window [(397,406)],window [(485,502)],op1,op25,op3,window [(323,388)],op0,op0,op0,op0,op0,op0,op1,op5,window [(314,375)],op0,op0,op0,op0,op0,op1,op0,op8,window [(291,343)],op0,op1,op0,op0,op2,op14,op4,op3,window [(238,270)],op0,op1,op6,op0,op0,op0,op19,op3,window [(219,247)],op0,op0,op0,op2,op3,op34,op32,op84,op95,op3,op5,window [(94,100)],op0,op1,op6,op9,op2,window [(83,88)],op3,window [(78,81)],op0,op1,op6,op9,op8,op2,op4,op0,op1,window [(6172,6172)],op1,window [(59276,59276)],op1,window [(74778,74778)],window [(74896,74899)],op13,op0,op1,window [(1057,1057)],window [(1220,1224)],op1,op1,window [(1695,1735)],op0,op0,op0,op39,op0,op0,window [(2157,2171)],op1,window [(2222,2237)],op2,op3,op0,window [(446,467)],op1,op1,op1,op1,op6,op1,window [(531,565)],op1,op1,op0,op2,op0,window [(412,429)],op1,window [(483,510)],op1,op1,op0,op6,op1,op3,op2,op28,op2,window [(237,264)],op0,op1,op0,op0,op0,op1,op6,op0,op7,op3,window [(209,229)],op0,op0,op1,op6,op0,op25,op3,window [(186,202)]]
def states118 : List Cell := [cell 107 299 383 4 4 4 [68],cell 107 302 306 4 4 4 [68],cell 118 122 126 4 4 4 [65,66,67,68,69,70]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block118 : Covers states117 states118 :=
  Covers.ofReplay (code := steps118) (by rfl)

private def steps119 : List Step := [op0,op5,window [(183,198)],op0,op8,window [(175,189)],op0,op2,op14,op44,op5,op2,op3,window [(136,146)],op0,op1,op0,op1,op6,op1,op8,window [(129,138)],op39,op9,op0,op1,op2,op4,op0,window [(505,547),(107,109)],op1,op1,op1,op6,window [(592,653),(110,112)],op1,op0,op1,op1,op1,op1,op0,op1,quadratics [[46468659451242408553451152042,92722517704791432634231161287]],op13,window [(362,428)],op0,op1,op0,op0,op0,op1,op0,op1,op2,op3,window [(246,273)],op0,op1,op0,op0,op0,op1,op2,window [(235,259)],op0,op1,op0,op0,op1,op3,op2,op28,op2,window [(165,176)],op7,op3,window [(151,159)],op0,op1,quadratics [[799418975673354019452,1583163118285008613398]],op0,op25,op108,op130,op2,window [(69,72)],op0,op1,op6,op3,op8,op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op0,op1,window [(3591,3591)],window [(4284,4295)],op1,op0,window [(102154,102154)],op0,window [(1020237,1020237)],op0,window [(1101370,1101370)],window [(1104250,1104274)],op5,op0,op1,window [(2735,2735)],window [(3108,3113)],op1,op0,window [(10321,10321)],quadratics [[22834349511568981442939984458,45662063077945717929329623159]],window [(11353,11363)],op0,quadratics [[102804170997291685085544217963673,205581181052455206927702776897627]],op0,op1,window [(18856,18856)],window [(19065,19066)],op1,window [(22613,22651)],op0,quadratics [[9297871408002047419584294318427051414,18594509403923353842777002256417907042]],op0,op0,op0,op0,op0,op6,window [(22914,22954)],op0,op0,op8,op2,op0,window [(1184,1240)],op1,op1,op1,op1,op1,window [(1738,1765)],op0,op0,op0,window [(1860,1893)],op0,op1,op0,op0,op0,op0,op0,op0,op129,op14,op4,op3,op19,op3,op2,op0,window [(561,569)],op1,op9,op1,op6,window [(660,676)],op1,op0,op3,op34,op32,window [(450,521)],op0,op0,op0]
def states119 : List Cell := [cell 123 423 1043 4 4 4 [67],cell 123 446 450 4 4 4 [67],cell 134 138 142 4 4 4 [65,66,67,68,69]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block119 : Covers states118 states119 :=
  Covers.ofReplay (code := steps119) (by rfl)

private def steps120 : List Step := [op0,op1,op0,op6,op2,op3,op2,window [(386,436)],op0,op1,op6,op68,op0,op0,op0,op1,op0,quadratics [[212514216150670135049079381,423556047504164143220418627]],op0,op1,op0,op6,op4,op3,op17,op11,window [(337,374)],op39,op0,op0,op0,op7,op4,window [(317,350)],op0,op1,quadratics [[53928004397041560618983,107348849722272655494211]],op39,op3,op5,window [(306,337)],op0,op0,op0,op2,window [(299,328)],op0,op0,op0,op3,op26,op29,op48,op70,op3,op8,op2,op4,window [(255,283)],op0,op1,op0,op1,op0,op1,op6,op0,op1,op13,window [(213,230)],op0,op1,op6,op0,op0,op1,op2,op3,window [(166,176)],op2,window [(161,170)],op3,op2,op28,op2,window [(129,130)],op44,op8,window [(95,99)],op2,op4,window [(85,85)],op13,op2,op3,op2,op3,op2,op28,op2,op0,window [(744,781)],op1,op1,window [(873,929)],op1,op0,op6,op1,op1,op1,op0,op6,op1,op7,op3,op25,window [(497,570)],op0,op1,op0,op0,op1,op0,op1,op9,op0,op1,op0,op6,op1,op3,window [(402,448)],op68,op0,op1,op0,op0,op0,op9,op5,window [(389,430)],op0,op1,quadratics [[16157978106309646700011,32191982524054153441852]],op68,op0,op0,op1,op6,op0,op8,op2,window [(327,356)],op39,op0,op1,op14,op4,op3,op19,op3,op2,window [(250,266)],op0,op1,op0,op1,op6,op0,op3,op34,op32,window [(225,238)],op0,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3]
def states120 : List Cell := [cell 143 626 630 4 4 4 [66],cell16]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block120 : Covers states119 states120 :=
  Covers.ofReplay (code := steps120) (by rfl)

private def steps121 : List Step := [op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op0,op1,window [(44412,44412)],window [(49988,50008)],op1,op3,op0,op1,window [(21220,21220)],window [(22376,22380)],op2,op0,op1,window [(19247,19247)],window [(20187,20190)],op11,op4,op3,op59,op0,op1,window [(10625,10625)],window [(10890,10891)],op2,op0,op1,window [(8266,8266)],window [(8420,8420)],op7,op45,op0,op1,window [(7011,7011)],window [(7118,7118)],op51,op57,op0,window [(5553,5617)],op1,op1,op1,op43,op13,op24,op18,op2,op16,op0,window [(3840,3867)],op1,op1,op0,op1,window [(16117,16117)],window [(16602,16604)],op1,window [(17713,17725)],window [(18300,18315)],op0,op1,op6,op0,op0,op5,op2,op52,op2,op60,op0,window [(3200,3218)],op1,op0,op1,window [(8766,8766)],window [(8896,8897)],op1,window [(9217,9221)],window [(9362,9366)],op50,op61,op0,window [(2846,2859)],op0,window [(6540,6609)],op1,op9,op1,op1,op1,op1,op39,op1,window [(6788,6864)],op1,op1,op1,op1,op1,op1,op1,op0,op3,op53,op0,window [(2682,2693)],op1,op6,op0,window [(5731,5782)],op1,window [(5921,5976)],op3,op2,op0,window [(2559,2568)],op0,window [(5197,5238)],op1,quadratics [[12708054128489703837494312372007,25408775277314186224109718861357]],op1,op1,op1,window [(5353,5397)],op1,op1,op1,op3,op0,window [(2521,2530)],op0,window [(5044,5081)],op1,op1,op1,op6,window [(5190,5231)],op1,op1,op1,op0,op6]
def states121 : List Cell := [cell 143 1658 1662 4 4 4 [66],cell16]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block121 : Covers states120 states121 :=
  Covers.ofReplay (code := steps121) (by rfl)

private def steps122 : List Step := [op10,op63,op0,window [(2416,2424)],op1,op0,window [(4640,4671)],op1,window [(4764,4797)],op1,op1,op2,op3,op0,window [(2278,2286)],op1,op0,window [(4159,4183)],op1,window [(4258,4283)],op1,op1,op1,op6,op2,op0,window [(2264,2271)],op1,op0,window [(4112,4136)],op1,window [(4209,4234)],op1,op64,op2,op3,op0,window [(2125,2131)],op0,window [(3674,3692)],op1,window [(3751,3770)],op62,op1,op1,op2,op0,window [(2113,2119)],op1,quadratics [[552824078360197997165229778,1104864009661501471249288950]],op0,window [(3640,3657)],op1,window [(3716,3734)],op65,op2,op56,op47,op0,window [(1933,1937)],op1,quadratics [[542934537052517894674401163,1085027315649537917417054448]],window [(3135,3204)],op0,op0,op0,op13,op0,window [(1890,1894)],window [(3024,3088)],op0,op0,op0,op9,op0,op1,op0,op1,op2,op27,op14,op66,op2,op7,op0,window [(1737,1741)],op1,op6,window [(2652,2700)],op0,op9,op0,op1,op0,op1,op11,op67,op5,op0,window [(1677,1680)],window [(2514,2556)],op0,op0,op0,op1,op71,op2,op0,window [(1628,1630)],window [(2405,2444)],op0,op1,op6,op107,op0,op4,op0,window [(1618,1620)],window [(2383,2421)],op0,op107,op3,op0,window [(1603,1605)],window [(2350,2387)],op0,op1,op17,op3,op24,op10,op3,op0,window [(1534,1536)],window [(2205,2237)],op0,op1,op12,op0,window [(1529,1532)],window [(2196,2228)],op0,op3,op18,op0,window [(1505,1507)],window [(2146,2176)],op0,op73,op0,window [(1493,1495)],op1,quadratics [[593357866064163841243200132,1185525047864259434132184982]],window [(2122,2152)],op0,op2,op3,op0,window [(1452,1454)],window [(2040,2068)],op0,op2,op0,window [(1449,1450)],window [(2033,2060)],op7,op4,op0,window [(1431,1433)],window [(2000,2026)],op0,op1,op6,op0,op0,op20,op0,window [(1421,1423)],window [(1980,2006)],op0,op1,op6,op0,op21,op8,op75,op0,window [(1390,1391)],window [(1920,1944)],op0,op3,op76]
def states122 : List Cell := [cell 143 2326 2330 4 4 4 [66],cell16]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block122 : Covers states121 states122 :=
  Covers.ofReplay (code := steps122) (by rfl)

private def steps123 : List Step := [op16,op19,op0,window [(1331,1332)],op62,window [(1809,1831)],op0,op1,op7,op0,window [(1318,1320)],op1,window [(1786,1807)],op0,op1,op0,op0,op41,op46,op0,window [(1304,1305)],window [(1759,1779)],op80,op0,window [(1294,1296)],window [(1742,1762)],op0,op2,op0,window [(1281,1282)],window [(1718,1737)],op0,op39,op0,op27,op0,window [(1276,1277)],op1,op6,window [(1710,1728)],op0,op4,op3,op0,window [(1263,1265)],window [(1687,1705)],op0,op5,op85,op0,window [(1255,1256)],window [(1672,1690)],op10,op86,op0,window [(1633,1650)],op3,op0,window [(1604,1620)],op0,op0,op2,op4,op0,window [(1595,1611)],op0,op0,op1,op6,op3,op0,window [(1585,1601)],op0,op1,op6,op5,op2,op0,window [(1574,1589)],op3,op0,window [(1568,1583)],op2,op77,op0,window [(1559,1574)],op0,op3,op0,window [(1542,1557)],op0,op1,op5,op0,window [(1540,1555)],op141,op0,op87,op0,window [(1532,1546)],op141,op0,op41,op0,window [(1489,1503)],op0,op1,quadratics [[7816782381241341887456017707726,15617836830173794614891359969034]],op0,op72,op16,op88,op0,window [(1466,1479)],op0,op43,window [(1401,1459)],op0,op0,op0,op1,op6,op89,op2,op3,op222,.skip .q [3,7],op2,op4,op13,op2,op3,op2,op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4]
def states123 : List Cell := [cell 147 898 902 4 4 4 [66],cell17]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block123 : Covers states122 states123 :=
  Covers.ofReplay (code := steps123) (by rfl)

private def steps124 : List Step := [op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op0,op1,window [(70830,70830)],op1,window [(97481,97481)],window [(97625,97625)],op3,op55,op5,op42,op0,op1,window [(6674,6674)],window [(6826,6826)],op14,op4,op3,op5,op40,op0,window [(4091,4142)],op1,quadratics [[421859831465849048804085560,843410458058506596620271618]],op1,op1,op1,op1,op1,op0,op1,window [(17615,17615)],window [(18600,18603)],op1,window [(19369,19383)],op0,window [(20566,20586)],op33,op4,op0,window [(3437,3471)],op1,op1,op1,op1,op1,op1,op0,op1,window [(9681,9681)],window [(9955,9956)],op1,window [(10188,10192)],window [(10492,10497)],op3,op0,window [(3249,3279)],op1,op1,op9,op0,op1,window [(8326,8326)],window [(8524,8524)],op1,window [(8698,8701)],op0,window [(8914,8918)],op5,op0,window [(3192,3220)],op1,op0,op1,window [(7959,7959)],window [(8139,8139)],op1,window [(8299,8302)],window [(8494,8498)],op15,op0,window [(3033,3058)],op1,op1,op0,op1,window [(7042,7042)],window [(7179,7180)],op1,window [(7307,7308)],window [(7454,7457)],op2,op0,window [(2892,2915)],op1,op0,op1,window [(6327,6327)],window [(6435,6436)],op1,window [(6540,6541)],window [(6655,6657)],op3,op58,op0,window [(2766,2786)],op1,op0,op1,window [(5754,5754)],window [(5842,5842)],op1,window [(5929,5931)],window [(6022,6024)],op12,op0,window [(2550,2567)],op1,op0,window [(4893,4954)],op1,op1,op1,op1,op1,op1,window [(5019,5084)],op1,op1,op1,op1,op1,op3,op0,window [(2400,2414)],op1,op107,op0,window [(4367,4414)],op1,window [(4467,4517)],op1,op1,op1,op1,op2,op0,window [(2372,2386)],op0,window [(4277,4321)],op1,window [(4373,4420)],op1,op6,op11,op4,op3,op59,op0,window [(2156,2167)],op0,window [(3623,3653)],op1,window [(3692,3724)],op1,op1,op2,op0,window [(2038,2047)],op0,window [(3302,3326)],op1,op1,window [(3359,3384)],op1,op7,op45,op0,window [(1952,1960)],window [(3081,3152)],op0,op1]
def states124 : List Cell := [cell 147 1367 6243 6 4 4 [66],cell 147 1382 1386 4 4 4 [66],cell17]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block124 : Covers states123 states124 :=
  Covers.ofReplay (code := steps124) (by rfl)

private def steps125 : List Step := [op0,op51,op57,op0,window [(1819,1826)],window [(2762,2819)],op0,op1,op0,op0,op0,op1,op43,op13,op24,op18,op2,op16,op0,window [(1587,1591)],window [(2261,2297)],op0,op1,op0,op0,op0,op1,op6,op5,op2,op52,op2,op60,op0,window [(1466,1469)],window [(2022,2051)],op0,op1,op6,op50,op61,op0,window [(1387,1390)],op107,window [(1875,1899)],op3,op53,op0,window [(1346,1349)],window [(1802,1824)],op0,op3,op2,op0,window [(1315,1317)],window [(1746,1766)],op0,op1,op3,op0,window [(1305,1307)],op1,op6,window [(1728,1748)],op39,op0,op0,op0,op1,op10,op63,op0,window [(1276,1278)],op1,window [(1678,1697)],op0,op1,op6,op2,op3,op0,window [(1236,1239)],op1,window [(1611,1628)],op0,op1,op0,op2,op0,window [(1232,1234)],window [(1604,1621)],op0,op0,op0,op1,op6,op0,op1,op64,op2,op3,op0,window [(1190,1192)],window [(1532,1548)],op141,op0,op2,op0,window [(1186,1188)],window [(1526,1541)],op141,op65,op2,op56,op47,op0,window [(1127,1128)],window [(1430,1443)],op13,op0,window [(1112,1114)],window [(1406,1419)],op2,op27,op14,op66,op2,op7,op0,window [(1058,1059)],window [(1320,1331)],op0,op1,op0,op62,op11,op67,op5,op0,window [(1035,1036)],window [(1285,1295)],op0,op71,op2,op0,window [(1016,1017)],window [(1256,1265)],op0,op4,op0,window [(1250,1259)],op0,op1,op6,op3,op0,window [(1241,1250)],op17,op3,op24,op10,op3,op0,window [(1199,1208)],op0,op12,op0,window [(1196,1205)],op0,op3,op18,op0,window [(1181,1190)],op0,op1,quadratics [[2163365092879292317312655516662,4321244052829515953169753003625]],op73,op0,window [(1174,1182)],op0,op1,op6,op2,op3,window [(1093,1156)],op0,op0,op0,op0,op2,window [(1095,1154)],op0]
def states125 : List Cell := [cell 147 2187 2219 4 4 4 [66],cell 147 2187 2259 4 4 4 [66],cell 147 2194 2198 4 4 4 [66],cell17]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block125 : Covers states124 states125 :=
  Covers.ofReplay (code := steps125) (by rfl)

private def steps126 : List Step := [op0,op0,op7,op4,window [(1105,1143)],op0,op0,op20,window [(1111,1137)],op0,op0,op1,quadratics [[2342494991908568994250618564464,4678776469269541336889850374685]],op21,op48,op84,op95,op13,window [(133,139)],op39,op0,op1,op2,op3,window [(113,117)],op2,window [(111,114)],op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op0,op1,window [(53656,53656)],op1,window [(167428,167428)],window [(169993,169998)],op26,op0,op1,window [(22978,22978)],op1,window [(32224,32224)],window [(32316,32316)],op29,op0,op1,window [(6139,6139)],window [(6613,6616)],op1,op0,window [(56411,56411)],op0,window [(70276,70276)],window [(70381,70383)],op0,op1,window [(164514,164514)],window [(166694,166698)],op1,op0,window [(387417,387417)],window [(390605,390683)],op0,op0,op0,window [(399730,399752)],op1,op1,op0,window [(403125,403147)],op1,window [(403208,403230)],op2,op0,op1,window [(3154,3154)],window [(3264,3264)],op1,op0,window [(5820,5820)],window [(5941,5941)],op0,window [(6203,6205)],op1,quadratics [[84308696255835035326654991620410017,168576630853549334685270848535689262]],window [(6340,6344)],op1,op6,op0,op3,op0,op1,window [(2789,2789)],window [(2872,2872)],op1,window [(4688,4766)],op0,op0,op0,op0,op0,op0,op0,op0,window [(4926,4928)],window [(5013,5015)],op2,op36,op5,op0,window [(1814,1845)],window [(2464,2543)],op23,op1,op0,op9,op1,op0,op22,op0,window [(1654,1679)],op1,op1,op1,window [(2177,2238)],op9,op1,op3,op0,window [(1451,1468)],op1,window [(1838,1879)],op1,op0,op6,op1,op2,op4,op0,window [(1355,1370)],op1,window [(1687,1721)],op1,op0,op6,op30,op8,op0,window [(1183,1193)],op1,op6,window [(1429,1451)],op1,op0,quadratics [[97163303539827636244656354196,194122910431638863625370954786]],op15,op2,op4,op35,op0,window [(1001,1008)],window [(1172,1186)]]
def states126 : List Cell := [cell 167 779 2363 6 4 4 [66],cell 167 794 798 4 4 4 [66],cell 178 182 186 4 4 4 [65,66,67,68]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block126 : Covers states125 states126 :=
  Covers.ofReplay (code := steps126) (by rfl)

private def steps127 : List Step := [op1,op0,op6,op2,op0,window [(952,958)],window [(1105,1118)],op1,op0,op38,op0,window [(930,936)],window [(1076,1087)],op10,op0,window [(890,895)],op9,window [(1022,1032)],op3,op0,window [(846,850)],window [(965,974)],op1,op0,op12,op0,window [(838,842)],op1,window [(955,963)],op129,op3,op21,op2,op0,window [(775,778)],window [(874,881)],op1,op0,op6,op4,op0,window [(763,766)],window [(858,865)],op1,op0,op20,op0,window [(746,749)],window [(837,843)],op9,op1,op0,op6,op2,op0,window [(725,728)],window [(811,816)],op1,op0,quadratics [[75405850429099481934588223732,150533450490161088296077409051]],op3,op2,op0,window [(710,713)],window [(792,798)],op1,op0,op37,op0,window [(701,704)],op1,quadratics [[8924434064190360973355278,17810783796445371376457224]],window [(781,786)],op31,op2,window [(661,735)],op0,op1,quadratics [[9387415464307794185293151,18732353958727296284541361]],op0,op0,op0,op9,op49,window [(654,726)],op0,op0,op0,op0,op2,window [(640,709)],op0,op1,op0,op0,op0,op0,op0,op4,op54,window [(624,690)],op0,op0,op0,op0,op0,op0,op3,op55,op5,op42,window [(575,631)],op0,op0,op0,op0,op0,op0,op0,op0,op0,op1,op6,op14,op4,op3,op5,op40,window [(579,595)],op0,op0,op1,quadratics [[102635311232271250314056453453,204753133502517853304848561485]],.prime .p [7,3,5],.skip .q [7,3,5],op2,op3,window [(104,107)],op2,window [(105,105)],op3,op2,op28,op2,op7,op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op0,op1,window [(12899,12899)],quadratics [[246218366484447046213697609,492379479646976436447929373]],window [(16919,16965)],op1,op3,op0,op1,window [(5437,5437)],window [(6009,6015)],op1,op1,op0,window [(17341,17341)],window [(18238,18244)],op0,op1,window [(24901,24901)],window [(24992,24993)],op1,window [(26794,26806)],op0,window [(26900,26912)],op0,op17,op0,op1]
def states127 : List Cell := [cell 179 483 486 5 5 4 [66],cell 179 483 486 5 6 4 [66],cell 179 483 486 6 4 4 [66],cell 179 502 506 4 4 4 [66],cell30]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block127 : Covers states126 states127 :=
  Covers.ofReplay (code := steps127) (by rfl)

private def steps128 : List Step := [window [(4583,4583)],quadratics [[35595646052007315209671980,71168001918905219276060660]],window [(4975,4979)],op1,op0,window [(10875,10875)],window [(11221,11223)],op0,window [(13380,13406)],op1,op1,window [(13908,13939)],op11,op7,op4,op0,window [(1781,1829)],op1,op1,op1,op1,op1,window [(2298,2314)],op0,window [(2378,2394)],op3,op0,window [(1550,1584)],op1,window [(1927,1991)],op1,op0,op1,op1,op5,op2,op0,window [(1330,1354)],op62,window [(1599,1641)],op1,op0,op1,op1,op1,op3,op0,window [(1246,1266)],op1,window [(1479,1514)],op1,op0,op1,op1,op1,op26,op0,window [(1208,1227)],op1,op1,window [(1426,1458)],op1,op0,op29,op0,window [(1056,1069)],op1,op1,op6,window [(1219,1241)],op1,op1,op0,op2,op0,window [(908,917)],window [(1026,1040)],op3,op0,window [(875,883)],op1,op1,op6,window [(984,997)],op1,op2,op36,op5,op0,window [(749,754)],window [(827,835)],op1,op0,quadratics [[32798311348498597475770246661,65477931584060942271755524074]],op22,window [(720,799)],op9,op0,op0,op0,op1,op0,op6,op3,window [(678,748)],op0,op0,op9,op0,op1,op0,op6,op2,op4,window [(657,722)],op0,op0,op0,op0,op30,op8,window [(613,669)],op0,op1,quadratics [[3444012968362340915802361,6871225886470779027430140]],op0,op0,op0,op0,op0,op15,op2,op4,op35,window [(561,607)],op0,op0,op0,op0,op0,op1,op0,op6,op2,window [(545,588)],op0,op1,op6,op0,op38,window [(537,580)],op0,op0,op1,op6,op0,op10,window [(524,564)],op0,op3,window [(508,546)],op0,op1,op12,window [(505,542)],op0,op3,op21,op2,window [(482,515)],op0,op0,op0,op0,op4,window [(477,510)],op0,op0,op0,op0,op1,op6,op0,op20,window [(470,502)],op0,op0,op0,op2,window [(462,492)],op0,op1]
def states128 : List Cell := [cell 179 915 927 5 6 4 [66],cell 179 915 935 4 4 4 [66],cell 179 915 975 4 4 4 [66],cell 179 915 983 4 4 4 [66],cell 179 922 926 4 4 4 [66],cell30]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block128 : Covers states127 states128 :=
  Covers.ofReplay (code := steps128) (by rfl)

private def steps129 : List Step := [op6,op0,op0,op0,op1,op6,op3,op2,window [(465,486)],op0,op37,window [(469,481)],op48,op70,op3,window [(332,357)],op39,op0,op1,op2,op3,window [(281,298)],op2,op28,op2,window [(200,207)],op7,op3,op25,window [(176,181)],op3,window [(163,167)],op0,op1,quadratics [[9503964258645315325451,18835129347739439079674]],op5,window [(160,164)],op0,op1,op6,op8,op2,op14,op4,op3,op19,op3,op0,op1,window [(22961,22961)],quadratics [[497012875812095203621521055,993960825281968559766146718]],op1,window [(61958,61958)],window [(63080,63083)],op2,op3,op34,op0,op1,window [(3987,3987)],window [(4433,4438)],op1,op0,window [(6920,6920)],window [(7026,7027)],op6,op0,op0,window [(8385,8403)],window [(8542,8562)],op32,op0,op1,window [(1878,1878)],window [(1960,1961)],op1,window [(2346,2358)],op0,op0,window [(2477,2492)],op0,op1,quadratics [[3613834304947190518052608499082941,7223295272697686541820649065997701]],op2,op0,window [(1275,1309)],op1,op1,op1,op1,op1,op1,window [(1475,1526)],op1,op1,op1,op1,op1,op0,op3,op2,op4,op0,window [(1026,1046)],window [(1152,1180)],op1,op3,op0,window [(925,940)],op1,window [(1026,1047)],op17,op0,window [(896,911)],window [(991,1011)],op1,op0,quadratics [[22165998292078486435307222940,44265029823635270304013039275]],op1,op0,op11,op7,op4,window [(685,748)],op0,op9,op0,op1,op3,window [(648,704)],op0,op0,op0,op0,op1,op5,op2,window [(606,654)],op0,op1,op0,op0,op0,op0,op0,op3,window [(588,633)],op0,op0,op0,op0,op0,op0,op0,op1,op26,window [(579,623)],op0,op0,op0,op0,op0,op0,op1,op29,window [(542,580)],op0,op0,op1,op2,window [(500,532)],op0,op3,window [(490,520)],op0,op1,op0,op0,op2,op36,op5,window [(447,472)],op0,op1,op6,op0,op0,op0,op22,window [(437,461)],op0,op1]
def states129 : List Cell := [cell 195 675 879 5 6 4 [66],cell 195 675 887 4 4 4 [66],cell 195 675 899 4 4 4 [66],cell 195 675 915 4 4 4 [66],cell 195 694 698 4 4 4 [66],cell 202 206 210 4 4 4 [65,66,67]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block129 : Covers states128 states129 :=
  Covers.ofReplay (code := steps129) (by rfl)

private def steps130 : List Step := [op6,op0,op0,op0,op3,window [(421,443)],op0,op1,quadratics [[1837283793973951883323414,3661537212940166345349025]],op0,op0,op1,op6,op2,op4,window [(413,434)],op0,op0,op30,op8,window [(395,414)],op0,op0,op0,op15,op2,op4,op44,op2,op3,window [(253,266)],op0,op1,op2,op28,op2,window [(185,191)],op9,op7,op3,op25,window [(165,169)],op3,window [(153,156)],op5,window [(153,154)],op8,op2,op14,op4,op3,op19,op3,op0,op1,window [(2276,2276)],window [(2427,2429)],op1,window [(2930,2946)],window [(3185,3208)],op0,op1,op2,op3,op34,op0,window [(1546,1609)],op1,op1,op1,op6,op1,window [(1822,1829)],window [(1910,1918)],op32,op0,window [(1077,1104)],op9,op1,op1,op1,op6,op1,window [(1204,1241)],op1,op1,op1,op1,op0,op6,op1,op2,op0,window [(847,862)],op1,op1,window [(924,943)],op1,op3,op2,op4,window [(729,798)],op9,op0,op0,op0,op1,op0,op6,op3,window [(677,735)],op0,op1,op0,op9,op17,window [(661,717)],op0,op1,quadratics [[1234442827572270526380192,2463299949392164044801941]],op0,op0,op0,op11,op7,op4,window [(539,574)],op0,op3,window [(515,548)],op0,op1,op6,op0,op5,op2,window [(488,517)],op0,op1,op0,op0,op3,window [(477,504)],op0,op0,op0,op26,window [(471,497)],op0,op0,op29,window [(446,469)],op0,op0,op0,op0,op1,op6,op0,op2,window [(417,437)],op0,op1,op6,op0,op3,window [(410,429)],op0,op0,op2,op36,op5,window [(380,396)],op0,op22,window [(372,388)],op3,window [(361,376)],op9,op0,op2,op4,window [(355,369)],op9,op0,op1,op6,op0,op30,op48,op44,op2]
def states130 : List Cell := [cell 215 226 230 4 4 4 [67],cell 218 222 226 4 4 4 [65,66,67]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block130 : Covers states129 states130 :=
  Covers.ofReplay (code := steps130) (by rfl)

private def steps131 : List Step := [op28,op2,window [(168,173)],op7,op3,op25,window [(151,154)],op0,op1,quadratics [[9163786274480403474848,18147890629199474519802]],op48,.prime .p [5,3,7,11,3,5],op48,op70,op7,op221,.skip .q [7,3],op3,op25,op3,op5,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24,op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op3,op2]
def states131 : List Cell := [cell 263 2566 2570 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block131 : Covers states130 states131 :=
  Covers.ofReplay (code := steps131) (by rfl)

private def steps132 : List Step := [op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105,op5,op24,op8,op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op10,op117,op11,op27,op118,op3,op119,op3,op120,op4,op13,op18,op2,op3,op2,op16,op5,op82,op3,op103,op121,op122,op4,op131,op3,op2,op3,op10,op91,op3,op142,op3,op5,op2,op3,op42,op79,op143,op144,op2,op109,op16,op145,op3,op2,op45,op146,op3,op2,op147,op5,op93,op2,op123,op3,op148,op4,op3,op5,op2,op14,op149,op5,op2,op3,op8,op2,op4,op150,op33,op132,op28,op2,op7,op151,op110,op8,op2,op152,op153,op12,op154,op2,op4,op3,op5,op155,op156,op3,op157,op13,op2,op158,op159,op22,op3,op2,op79,op5,op8,op2,op3,op2,op4,op94,op2,op3,op18,op10,op3,op12]
def states132 : List Cell := [cell 263 5482 5486 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block132 : Covers states131 states132 :=
  Covers.ofReplay (code := steps132) (by rfl)

private def steps133 : List Step := [op160,op2,op161,op162,op37,op3,op5,op2,op3,op163,op164,op2,op69,op16,op5,op2,op165,op133,op40,op14,op4,op124,op166,op167,op168,op2,op11,op4,op3,op169,op3,op90,op170,op2,op29,op2,op171,op172,op5,op173,op2,op4,op174,op25,op3,op175,op176,op2,op3,op177,op5,op2,op178,op4,op31,op2,op56,op179,op3,op2,op3,op180,op181,op3,op5,op8,op74,op2,op4,op3,op188,op2,op134,op3,op12,op3,op189,op3,op190,op7,op191,op192,op13,op2,op3,op2,op3,op193,op52,op194,op5,op50,op3,op2,op4,op3,op5,op195,op3,op135,op12,op3,op196,op197,op83,op2,op7,op125,op5,op18,op198,op182,op3,op2,op199,op5,op2,op136,op200,op201,op8,op202,op203,op137,op3,op10,op204,op2,op41,op205,op3,op82,op206,op2,op3,op26,op207,op2,op138,op208,op2,op7,op3,op2,op4,op3,op209,op2,op210,op211,op212,op3,op2,op33,op4,op3,op5,op213,op3,op5,op214,op4,op183,op3,op24,op78,op215,op3,op2,op4,op223,op2,op3,op224,op230,op12,op11,op3,op139,op3,op53,op3,op231,op4,op3,op51,op3,op40,op4,op13,op232,op233]
def states133 : List Cell := [cell 263 8674 8678 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block133 : Covers states132 states133 :=
  Covers.ofReplay (code := steps133) (by rfl)

private def steps134 : List Step := [op3,op140,op30,op8,op225,op234,op27,op235,op91,op3,op236,op5,op2,op237,op7,op238,op3,op216,op184,op15,op2,op3,op2,op239,op3,op240,op5,op241,op45,op5,op217,op242,op243,op3,op2,op4,op3,op5,op111,op244,op4,op245,op246,op247,op3,op93,op2,op248,op249,op250,op2,op3,op2,op4,op3,op251,op2,op252,op253,op90,op0,op1,window [(1002057,1002057)],window [(1046434,1046453)],op1,op11,op0,op1,window [(704215,704215)],window [(725755,725764)],op254,op0,op1,window [(597930,597930)],window [(613349,613356)],op255,op0,op1,window [(459684,459684)],window [(468698,468702)],op8,op126,op0,op1,window [(332421,332421)],window [(337071,337073)],op218,op3,op2,op11,op16,op0,op1,window [(226831,226831)],window [(228956,228957)],op5,op0,op1,window [(211181,211181)],window [(213016,213017)],op22,op3,op0,op1,window [(185683,185683)],window [(187092,187092)],op2,op256,op8,op0,op1,window [(161487,161487)],window [(162542,162543)],op21,op2,op4,op0,op1,window [(146341,146341)],window [(147202,147202)],op3,op257,op3,op0,op1,window [(132459,132459)],window [(133159,133159)],op258,op226,op0,op1,window [(121058,121058)],window [(121638,121638)],op259,op260,op2,op0,op1,window [(102616,102616)],window [(103027,103027)],op14,op0,op1,window [(101010,101010)],window [(101407,101407)],op37,op0,op1,window [(98697,98697)],window [(99075,99075)],op3,op0,op1,window [(94390,94390)],window [(94734,94734)],op5,op0,op1,window [(93710,93710)],window [(94049,94049)],op21,op8,op0,op1,window [(89839,89839)],quadratics [[12996532441190900805978920285120349,25992630898044664567467606814084399]],window [(90149,90149)],op261,op0,op1,window [(88027,88027)],window [(88324,88324)],op33,op0,op1,window [(80500,80500)],window [(80746,80746)],op185,op2,op227,op0,op1,window [(75055,75055)],window [(75266,75267)],op265,op0,op1,window [(73410,73410)],window [(73612,73612)],op127,op266,op267]
def states134 : List Cell := [cell 263 10454 10458 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block134 : Covers states133 states134 :=
  Covers.ofReplay (code := steps134) (by rfl)

private def steps135 : List Step := [op2,op3,op2,op0,op1,window [(64047,64047)],window [(64197,64197)],op268,op0,op1,window [(63454,63454)],window [(63601,63602)],op269,op0,op1,window [(60132,60132)],window [(60263,60263)],op4,op0,op1,window [(58609,58609)],window [(58732,58733)],op6,op1,op3,op270,op7,op4,op271,op0,op1,window [(54503,54503)],window [(54609,54609)],op272,op0,op1,window [(53071,53071)],window [(53170,53170)],op186,op0,op1,window [(52097,52097)],window [(52193,52193)],op2,op0,op1,window [(50799,50799)],window [(50889,50889)],op273,op0,op1,window [(50441,50441)],window [(50530,50530)],op7,op0,op1,window [(47923,47923)],window [(48003,48003)],op69,op0,window [(47453,47531)],op1,op1,op1,op1,op1,op1,op4,op0,window [(46993,47069)],op1,op1,op1,op1,op20,op8,op2,op0,window [(45528,45599)],op1,op1,op1,op6,op1,op3,op274,op0,window [(45108,45177)],op1,op5,op2,op0,window [(43899,43964)],op1,op1,op1,op1,op1,op3,op15,op275,op14,op3,op2,op0,window [(41341,41398)],op1,op1,op276,op0,window [(41115,41171)],op1,op1,op1,op3,op0,window [(40131,40184)],op1,op1,op2,op277,op3,op0,window [(39199,39249)],op1,op1,op1,op1,op1,op1,op5,op2,op278,op228,op21,op2,op0,window [(36850,36894)],op1,op1,op1,op16,op128,op279,op280,op3,op0,window [(34054,34091)],op5,op2,op3,op0,window [(33623,33659)],op1,quadratics [[2716445429765409702399067423647095,5432648500107250383680979962669825]],op1,op2,op0,window [(33552,33588)],op1,op1,op1,op3,op0,window [(33412,33447)],op10,op0,window [(33343,33378)],op1,op1,op281,op0,window [(33000,33034)],op1,op18,op2,.prime .q [5,3,41],op17,op0,window [(31956,31988)],op1,op1,op41,op282,op0,window [(31463,31493)],op1,op2,op3,op0,window [(30756,30784)],op1]
def states135 : List Cell := [cell 263 11486 11490 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block135 : Covers states134 states135 :=
  Covers.ofReplay (code := steps135) (by rfl)

private def steps136 : List Step := [op8,op283,op0,window [(30528,30556)],op1,op1,op2,op16,op0,window [(29604,29631)],op1,op19,op7,op72,op46,op5,op284,op0,window [(28503,28527)],op1,op2,op0,window [(28219,28243)],op4,op0,window [(28126,28150)],op3,op5,op0,window [(27943,27965)],op1,quadratics [[2156273226231708151241385236212950,4312314968503304986771345868015468]],op1,op2,op0,window [(27807,27829)],op1,op1,op11,op3,op0,window [(27584,27606)],op10,op3,op285,op69,op0,window [(26940,26960)],op1,op1,op1,op286,op2,op287,op0,window [(26331,26351)],op1,op288,op289,op219,op0,window [(25316,25334)],op290,op0,window [(25209,25227)],op2,op0,window [(24861,24878)],op291,op0,window [(24792,24809)],op1,op1,op1,op6,op94,op8,op2,op0,window [(24263,24279)],op27,op292,op0,window [(24103,24119)],op1,quadratics [[1837689514524238759336567790415302,3675150318479731232911053905402520]],op1,op15,op0,window [(23884,23899)],op1,op111,op0,window [(23791,23806)],op1,op10,op0,window [(23699,23715)],op3,op0,window [(23549,23564)],op1,op12,.prime .q [17,3,31,41,3],op0,window [(23371,23386)],op187,op19,op0,window [(23082,23096)],op1,op3,op0,window [(22941,22955)],.prime .q [3,17,7,3],op0,window [(22913,22927)],op46,.prime .q [3,5,47,3,61],op0,window [(22666,22679)],.prime .q [3,7,31,3],op0,window [(22504,22517)],op1,op296,op0,window [(22372,22385)],op1,op3,op2,op0,window [(22037,22050)],op1,quadratics [[1689839607888139161270377957799609,3379449190884220582132181191441310]],op16,op0,window [(21987,21999)],op1,op1,op5,op2,op52,op297,op0,window [(21666,21678)],op50,op0,window [(21451,21463)],op11,op0,window [(21334,21346)],op4,op3,op0,window [(21196,21207)],op5,.prime .q [3,11,61,3],op293,op0,window [(20993,21004)],op1,op3,op12,op220,op0,window [(20730,20741)],op1,.prime .q [71,3],op4,op31,op24,op22,op4,op3,op5,op83,op0,window [(20148,20158)],op1,op8,op0,window [(20088,20098)],op1,op47,op13,op298,op0,window [(19853,19863)],op1,op5,op0]
def states136 : List Cell := [cell 263 12843 12846 5 4 4 [65],cell 263 12854 12858 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block136 : Covers states135 states136 :=
  Covers.ofReplay (code := steps136) (by rfl)

private def steps137 : List Step := [window [(19626,19635)],op299,op0,window [(19570,19579)],op1,op3,op300,op0,window [(19351,19360)],op2,op46,op0,window [(19156,19164)],op1,op17,op301,op0,window [(19000,19008)],op1,.prime .q [11,3,61],op0,window [(18747,18756)],op1,op302,op2,op0,window [(18536,18544)],op1,op1,op3,.prime .q [3,79,7,3],op0,window [(18488,18496)],op4,op0,window [(18409,18417)],op1,op3,op0,window [(18362,18370)],op5,op0,window [(18346,18354)],op1,op2,op0,window [(18300,18307)],op1,op1,op6,op303,op13,op0,window [(18131,18139)],op1,quadratics [[1469017624449253031855029399083753,2937792208434727425164808309169167]],op1,.prime .q [3,11,17,3,13],op304,op0,window [(17982,17990)],op305,op0,window [(17851,17858)],op4,op3,.prime .q [3,5,59,3,7],op18,op0,window [(17595,17602)],op139,op3,op0,window [(17485,17492)],op128,op0,window [(17472,17478)],op3,op21,op10,op0,window [(17350,17357)],op1,.prime .q [11,3,5,7,3,53],op2,op0,window [(17192,17198)],op306,op3,op307,op0,window [(16999,17006)],op0,op1,window [(1797435,1797435)],window [(1870960,1870983)],op3,op0,window [(16899,16905)],op1,op1,op0,op1,window [(1104745,1104745)],window [(1131958,1131966)],op1,op1,op0,window [(64128757,64128757)],op0,window [(81979043,81979043)],op0,window [(82328910,82328910)],window [(82330251,82330272)],op19,op0,window [(16887,16893)],op1,op0,op1,window [(1054102,1054102)],window [(1078833,1078841)],op1,op6,op1,op0,window [(16925478,16925478)],op0,window [(17957469,17957469)],window [(17974200,17974265)],op0,op0,op0,op0,op1,window [(26784615,26784615)],window [(26789218,26789218)],op0,op1,window [(29464214,29464214)],window [(29469784,29469784)],op1,op0,window [(29509286,29509286)],window [(29509458,29509461)],op0,window [(29514872,29514873)],window [(29515045,29515048)],op3,op50,op0,window [(16813,16819)],op0,op1,window [(827081,827081)],window [(842176,842181)],op1,op0,window [(3130103,3130103)],op0,window [(3163727,3163727)],window [(3164245,3164247)],op0,window [(3357875,3357946)],op1,op1,op1,op0,window [(3396600,3396674)],op1,op1,op1,window [(3397198,3397274)],op1,op1,op1,.prime .q [5,3,11,7,3,5,17,3,19],op0,window [(16752,16758)],op0,op1,window [(701574,701574)],window [(712373,712376)],op1,op0,window [(1866461,1866461)],op0,window [(1878365,1878365)],window [(1878548,1878548)],op0,window [(1944897,1944921)],op0]
def states137 : List Cell := [cell 263 13607 13610 11 6 4 [65],cell 263 13607 13610 12 6 4 [65],cell 263 13646 13650 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block137 : Covers states136 states137 :=
  Covers.ofReplay (code := steps137) (by rfl)

private def steps138 : List Step := [window [(1957826,1957850)],op1,window [(1958024,1958049)],op1,op1,op2,op0,window [(16632,16638)],op1,op0,op1,window [(538777,538777)],quadratics [[25435516784004114553043305597104840543636,50870891939344483555691554922362430824854]],window [(545085,545087)],op1,op0,window [(1034702,1034702)],window [(1038350,1038406)],op0,op0,op0,window [(1058222,1058229)],window [(1062038,1062104)],op0,op3,op0,window [(16608,16614)],op0,op1,window [(514962,514962)],window [(520715,520717)],op1,op0,window [(950302,950302)],window [(953378,953425)],op0,op0,window [(970081,970087)],window [(973287,973342)],op0,op2,op0,window [(16596,16602)],op0,op1,window [(503836,503836)],window [(509339,509341)],op1,op0,window [(913094,913094)],window [(915934,915978)],op0,op0,window [(931329,931335)],window [(934284,934335)],op0,op16,op0,window [(16573,16578)],op1,quadratics [[1411002970666241726102324229860751,2821750556186518416977587891903173]],op0,op1,window [(482985,482985)],window [(488034,488035)],op1,op0,window [(846839,846839)],window [(849281,849319)],op0,op0,op0,window [(862483,862488)],op1,quadratics [[52532972818620527430205012852924996362153328341007132,105065762910679484677000080632420132519754627801352794]],window [(865016,865060)],op0,op0,op1,.prime .q [3,5,41,3,13,7,3],op0,window [(16526,16532)],op1,op0,op1,window [(446125,446125)],window [(450419,450420)],op1,op0,window [(739684,739684)],window [(741546,741575)],op0,op0,window [(751562,751566)],window [(753485,753518)],op33,op0,window [(16433,16439)],op1,quadratics [[1406860981543780538992359677713456,2813465158534524757149521860955996]],op0,op1,window [(387227,387227)],window [(390443,390444)],op1,op0,window [(590713,590713)],window [(591900,591919)],op0,op0,window [(598229,598231)],op1,quadratics [[25810895790476347445035360511605372175389662102974544,51621662144852975169115466776028074388515177539661609]],window [(599447,599468)],op4,op0,window [(16399,16404)],op0,op1,window [(369016,369016)],window [(371930,371931)],op1,op0,window [(549356,549356)],window [(550383,550399)],op0,window [(555840,555841)],window [(556891,556909)],op0,op1,quadratics [[385860617348438701402880527067755756513372856094398181501,771719156053669380230446316902079365842207206728657051124]],op3,op0,window [(16365,16370)],op1,op0,op1,window [(352469,352469)],window [(355122,355123)],op1,op0,window [(513470,513470)],window [(514367,514381)],op0,window [(519120,519121)],op1,op6,window [(520036,520052)],op0,op229,.prime .q [3,71,83,3,61,5,3],.prime .q [67,3,5],op2,op219,op0,window [(16131,16137)],op0,op1,window [(268710,268710)],window [(270230,270231)],op1,op0,window [(353121,353121)],window [(353545,353552)],op0,window [(355751,355752)],window [(356182,356189)],.prime .q [11,3,7,5,3,13,29,3,5,7,3,11,53,3],op0,window [(16099,16104)],op0,op1,window [(259946,259946)],window [(261366,261367)],op1,op0,window [(338141,338141)],quadratics [[181606863450113143321024401294485124647116341,363212115686655895502705472443235968964408946]],window [(338529,338535)],op0,window [(340547,340548)],window [(340942,340948)],op3,op126,op3,op0,window [(15876,15881)],op1,op1,op6,op0,op1]
def states138 : List Cell := [cell 263 13919 13922 7 5 4 [65],cell 263 13919 13922 7 6 4 [65],cell 263 13919 13922 8 4 4 [65],cell 263 13922 13926 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block138 : Covers states137 states138 :=
  Covers.ofReplay (code := steps138) (by rfl)

private def steps139 : List Step := [window [(211904,211904)],window [(212835,212836)],op1,op0,window [(261130,261130)],window [(261361,261365)],op0,window [(262545,262546)],window [(262780,262784)],op5,op0,window [(15865,15870)],op0,op1,window [(210067,210067)],window [(210982,210982)],op1,op0,window [(258345,258345)],window [(258572,258576)],op0,window [(259730,259731)],window [(259960,259963)],op2,op33,op7,op0,window [(15783,15788)],op1,op0,op1,window [(196476,196476)],window [(197272,197272)],op1,op0,window [(238090,238090)],window [(238283,238286)],op0,window [(239260,239261)],window [(239455,239458)],op187,op5,op2,op0,window [(15681,15686)],op0,op1,window [(181845,181845)],window [(182523,182523)],op1,op0,window [(216939,216939)],window [(217098,217101)],op0,window [(217904,217904)],window [(218065,218068)],.prime .q [47,3,7,43,3],op4,op13,op0,window [(15572,15577)],op0,op1,window [(168153,168153)],window [(168729,168729)],op1,op0,window [(197731,197731)],window [(197864,197866)],op0,window [(198528,198528)],window [(198662,198664)],.prime .q [3,79,13,3,31],op0,window [(15533,15538)],op0,op1,window [(163690,163690)],window [(164235,164235)],op1,op0,window [(191589,191589)],window [(191714,191716)],op0,window [(192335,192336)],window [(192461,192463)],op2,op0,window [(15475,15479)],op0,op1,window [(157440,157440)],window [(157942,157943)],op1,op0,window [(183083,183083)],window [(183197,183199)],op0,window [(183762,183762)],window [(183877,183879)],op28,op0,window [(15455,15460)],op0,op1,window [(155466,155466)],window [(155955,155955)],op1,op0,window [(180419,180419)],window [(180530,180531)],op0,window [(181078,181078)],window [(181189,181191)],.prime .q [3,23,7,3,37],op0,window [(15388,15393)],op1,op0,op1,window [(148947,148947)],window [(149393,149393)],op1,op0,window [(171697,171697)],window [(171797,171799)],op0,window [(172291,172291)],window [(172392,172394)],op25,.prime .q [73,3,5,19,3,7,41,3,47,31,3],op4,op0,window [(15174,15179)],op0,op1,window [(131042,131042)],window [(131383,131384)],op1,window [(148334,148410)],op0,op0,op0,window [(148772,148848)],op0,op0,op0,op262,op0,window [(15147,15151)],op0,op1,window [(129034,129034)],window [(129364,129364)],op1,window [(145766,145839)],op0,op0,op0,op0,window [(146188,146262)],op0,op0,op0,op0,op69,op0,window [(15093,15097)],op0,op1,window [(125206,125206)],window [(125516,125516)],op1,window [(140900,140968)],op0,op0,window [(141292,141361)],op0,op0,op0,op3,op0,window [(15066,15070)],op0,op1,window [(123380,123380)],window [(123681,123681)],op1,window [(138592,138658)],op0,op0,op0]
def states139 : List Cell := [cell 263 14255 277283 8 5 4 [65],cell 263 14255 14258 8 6 4 [65],cell 263 14258 14262 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block139 : Covers states138 states139 :=
  Covers.ofReplay (code := steps139) (by rfl)

private def steps140 : List Step := [op0,window [(138971,139038)],op0,op0,.prime .q [3,7,5,3,11,37,3,5,7,3],op0,window [(15057,15061)],op1,op6,op0,op1,window [(122784,122784)],window [(123081,123082)],op1,window [(137840,137906)],op0,op0,window [(138215,138281)],op0,op0,op0,.prime .q [23,3,17],op0,window [(14960,14964)],op0,op1,window [(116608,116608)],window [(116874,116874)],op1,window [(130104,130163)],window [(130436,130495)],op0,op0,op0,op0,.prime .q [3,13,5,3,67,71,3,5],op0,window [(14925,14929)],op0,op1,window [(114522,114522)],window [(114778,114778)],op1,window [(127513,127569)],op0,op0,op0,window [(127831,127887)],op0,op0,op0,op0,op0,.prime .q [3,43,11,3],op0,window [(14847,14851)],op1,op6,op0,op1,window [(110106,110106)],window [(110342,110342)],op1,window [(122062,122114)],window [(122352,122404)],op0,op0,op0,op0,op7,.prime .q [5,3,23,19,3,5],op2,op0,window [(14720,14725)],op1,op0,op1,window [(103499,103499)],window [(103706,103706)],op1,window [(113995,114040)],window [(114246,114291)],op0,op0,op0,op3,op0,window [(14704,14708)],op0,op1,window [(102682,102682)],window [(102885,102885)],op1,window [(113004,113048)],op0,op0,op0,op0,window [(113250,113294)],op8,op0,window [(14695,14700)],op0,op1,window [(102278,102278)],window [(102479,102479)],op1,window [(112515,112559)],window [(112759,112803)],op0,op0,op263,op13,op15,op2,op0,window [(14572,14577)],op0,op1,window [(96606,96606)],window [(96785,96785)],op1,window [(105689,105728)],op0,op0,op6,op0,window [(105903,105942)],op0,op0,op11,op0,window [(14556,14560)],op0,op1,window [(95901,95901)],window [(96076,96076)],op1,window [(104845,104883)],op0,op0,window [(105055,105093)],op0,.prime .q [5,3,7,53,3,5,13,3,11,7,3,19,29,3],op0,window [(14532,14536)],op0,op1,window [(94863,94863)],window [(95034,95034)],op1,window [(103606,103643)],op0,op0,op0,op6,op0,window [(103810,103848)],op0,op0,op0,op0,op0,.prime .q [5,3,37,23,3,5],op0,window [(14413,14417)],op0,op1,window [(90015,90015)],window [(90168,90168)],op1,window [(97851,97884)],op0,op0,op6,op0,window [(98031,98065)],op216,op0,window [(14359,14363)],op0,op1,window [(87931,87931)],window [(88076,88076)],op1,window [(95393,95424)],op0,quadratics [[17901481003055883529371293909412339225436991,35802399036951866344127514252940394905624070]],op0,op0,window [(95564,95595)],op0]
def states140 : List Cell := [cell 263 14595 191163 8 6 4 [65],cell 263 14614 14618 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block140 : Covers states139 states140 :=
  Covers.ofReplay (code := steps140) (by rfl)

private def steps141 : List Step := [op0,op3,.prime .q [3,71,5,3,13],op51,op3,.prime .q [3,11,41,3,7,5,3],op3,.prime .q [3,5,7,3,17,37,3,53],op0,window [(14154,14158)],op0,op1,window [(80782,80782)],window [(80903,80903)],op1,window [(87037,87064)],op0,window [(87178,87204)],op0,op0,.prime .q [3,73,5,3,47,11,3,5,83,3,19],.prime .q [3,13,7,3,11,5,3,31],op5,.prime .q [3,41,13,3,7,17,3],op0,window [(13916,13919)],op0,op1,window [(73589,73589)],window [(73688,73688)],op1,window [(78744,78766)],window [(78857,78878)],op0,.prime .q [5,3,43,7,3,5,11,3],op41,op3,op0,window [(13777,13781)],op1,op6,op0,op1,window [(69872,69872)],window [(69960,69960)],op1,window [(74503,74522)],op0,op0,op0,window [(74603,74622)],op0,.prime .q [3,17,5,3,7,31,3,5],op2,op7,op3,.prime .q [3,59,5,3],op0,window [(13669,13673)],op0,op1,window [(67183,67183)],window [(67264,67264)],op1,window [(71454,71471)],window [(71545,71562)],op0,op31,op40,op0,window [(13610,13613)],op0,window [(65769,65846)],op1,op1,window [(69856,69873)],op0,op0,window [(69943,69960)],op0,op6,op0,.prime .q [73,3],op4,op35,op0,window [(13538,13541)],op0,window [(64128,64200)],op1,op1,op1,op1,op1,op1,window [(68008,68024)],window [(68089,68105)],op0,op2,op33,op3,op10,op0,window [(13474,13477)],op0,window [(62713,62782)],op1,op1,op1,op1,window [(66419,66434)],window [(66496,66511)],op0,op0,op3,.prime .q [3,5,7,3,67],op2,op0,window [(13398,13401)],op0,window [(61105,61170)],op1,op1,op1,window [(64618,64632)],op0,window [(64690,64705)],op11,op0,window [(13386,13389)],op0,window [(60846,60910)],op1,op1,op1,op1,window [(64328,64342)],window [(64400,64414)],op4,op3,op0,window [(13348,13351)],op0,window [(60083,60146)],op1,quadratics [[484159104732721626345687322751553196684,968294035756309650093180728123508701730]],op1,op1,op1,op1,op1,op1,op1,window [(63476,63490)],op0,window [(63546,63560)],.prime .q [3,5,71,3,11],op0,window [(13342,13345)],op0,window [(59958,60021)],op1,op1,op1,op1,window [(63337,63350)],window [(63406,63420)],op0,op0,op2,op0,window [(13305,13308)],op0,window [(59220,59281)],op1,op1,op1,op1,op1,op1,window [(62514,62527)],window [(62581,62595)],op0,op6,op0,.prime .q [7,3,23,5,3,19],.prime .q [3,5,29,3,13,17,3,7],op0,window [(13251,13254)],op0,window [(58151,58209)],op1]
def states141 : List Cell := [cell 263 15243 116303 7 5 4 [65],cell 263 15243 116379 7 4 4 [65],cell 263 15243 116387 7 4 4 [65],cell 263 15243 116415 7 4 4 [65],cell 263 15243 15246 8 4 4 [65],cell 263 15278 15282 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block141 : Covers states140 states141 :=
  Covers.ofReplay (code := steps141) (by rfl)

private def steps142 : List Step := [quadratics [[461221831068648903584676282397075703488,922419868601411817785147748867502659782]],op1,op1,op1,window [(61323,61401)],op1,op0,.composite .r 83,op1,op2,op4,op0,window [(13185,13188)],op0,window [(56901,56957)],op1,op1,op1,op1,op6,window [(59935,60009)],op1,op1,op1,op0,.prime .q [7,3,5,13,3,47,79,3,11],op0,window [(13167,13170)],op0,window [(56571,56626)],op1,op1,op1,window [(59569,59642)],op1,op1,op2,op16,op5,op2,.prime .q [7,3,43],op2,op0,window [(13021,13024)],op0,window [(53979,54029)],op1,op1,window [(56702,56768)],op1,op1,op0,.prime .q [5,3,13,11,3,5],op8,op2,op0,window [(12953,12956)],op0,window [(52829,52876)],window [(55434,55496)],op1,op0,op1,op1,op0,.prime .q [59,3,11,5,3,71],op0,window [(12942,12945)],op0,window [(52642,52689)],op1,op1,window [(55229,55291)],op1,op0,quadratics [[7545183639282850594220958630897170028089354,15089957444397973770447384082399816791982933]],.prime .q [3,5,61,3,23],op0,window [(12903,12906)],op0,window [(52002,52047)],op1,window [(54524,54584)],op1,op1,op1,op0,op2,op3,op0,window [(12859,12861)],op0,window [(51291,51335)],op1,op1,window [(53744,53802)],op1,.prime .q [3,7,5,3,17,19,3,5,7,3,31,43,3,13],op2,.prime .q [5,3,11,29,3,5,37,3,73,13,3],op0,window [(12761,12764)],op0,window [(49772,49813)],op1,op1,op1,op1,window [(52078,52132)],op1,op0,op1,op1,op0,op7,op4,.prime .q [41,3,5,17,3],.prime .q [11,3,7,47,3],op0,window [(12634,12637)],op1,op6,op0,window [(47900,47937)],op1,op1,op1,window [(50032,50081)],op1,.prime .q [5,3,29,7,3,5],op24,op2,op0,window [(12552,12555)],op1,op0,window [(46739,46775)],op1,op1,op1,op1,op1,window [(48767,48814)],op1,op0,quadratics [[6340289073233734295355022724271756474646171,12680188126839843810077265313321427077397064]],op1,op1,op3,op0,window [(12542,12545)],op0,window [(46599,46634)],op1,op1,window [(48614,48661)],op1,op0,op6,op0,op1,op1,op0,op6,op2,.prime .q [5,3,7,13,3,5,53,3],op0,window [(12527,12529)],op1,quadratics [[1428150894447602421545707740909793,2855959826039770915826023472423107]],op0,window [(46390,46425)],window [(48387,48433)],op1,op1,op1,op7,.prime .q [11,3,41,5,3],op0,window [(12467,12469)],op0,window [(45576,45610)],op1,window [(47502,47546)],op1,op0,op1,op1,op1,op264,op0,window [(12437,12439)]]
def states142 : List Cell := [cell 263 15839 24875 5 4 4 [65],cell 263 15839 15842 6 4 4 [65],cell 263 15854 15858 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block142 : Covers states141 states142 :=
  Covers.ofReplay (code := steps142) (by rfl)

private def steps143 : List Step := [op1,quadratics [[1433598303973857020348370563876455,2866850857095945288284399787193716]],op0,window [(45182,45214)],window [(47074,47117)],op1,op1,op0,op8,op2,.prime .q [17,3,13,5,3],op3,.prime .q [3,5,73,3,19],op0,window [(12359,12361)],op0,window [(44168,44199)],window [(45974,46015)],.prime .q [3,31,13,3,7,5,3,79,23,3,5,7,3,61],.prime .q [3,11,19,3,53,5,3],op3,op5,op0,window [(12217,12219)],op0,window [(42404,42432)],op1,window [(44067,44104)],op1,op0,.prime .q [3,13,71,3,23,7,3,29,5,3],op0,window [(12203,12205)],op0,window [(42237,42265)],op1,window [(43886,43923)],op1,.prime .q [11,3,5,13,3,83],op8,op0,window [(12120,12123)],op0,window [(41266,41292)],op1,window [(42838,42873)],op1,op1,op25,.prime .q [7,3,5,41,3],op220,op0,window [(12057,12060)],op0,window [(40546,40571)],window [(42063,42096)],op1,op3,op0,window [(12044,12046)],op0,window [(40396,40420)],window [(41901,41934)],op1,op1,op2,op16,op0,window [(12031,12033)],op0,window [(40247,40271)],window [(41741,41774)],op1,op19,op7,op27,op0,window [(11978,11980)],op0,window [(39663,39687)],op1,op1,window [(41114,41146)],op1,op0,op1,op0,.prime .q [5,3,11,47,3,5,79,3,7,17,3],.prime .q [29,3,31,5,3,41],op5,op0,window [(11884,11886)],op0,window [(38646,38668)],op1,op1,window [(40022,40051)],op1,op1,op2,op0,window [(11871,11873)],op0,window [(38512,38534)],window [(39878,39907)],op1,op0,op6,op0,op1,op138,.prime .q [3,7,5,3,19],.prime .q [3,5,7,3,59,13,3,29],op140,op0,window [(11783,11785)],op0,window [(37605,37626)],window [(38906,38934)],op1,op1,op1,op0,op3,op0,window [(11763,11765)],op0,window [(37396,37417)],window [(38683,38711)],op1,op53,op3,op2,op0,window [(11734,11736)],op0,window [(37109,37130)],window [(38376,38403)],op1,op0,op1,op7,.prime .q [5,3,73,37,3,5,23,3,11],op0,window [(11714,11716)],op0,window [(36908,36928)],op1,op1,window [(38161,38187)],op1,op0,op8,op2,op0,window [(11662,11664)],op0,window [(36395,36415)],window [(37613,37639)],op1,.prime .q [5,3,17,7,3,5],op2,op0,window [(11626,11628)],op0,window [(36051,36070)],op1,window [(37245,37270)],op3,op0,window [(11618,11620)],op0,window [(35975,35994)],op1,op1,window [(37165,37190)],op1,op2,.prime .q [43,3,19,5,3,7],op5,op0,window [(11579,11581)],op0,window [(35604,35622)],op1,window [(36768,36793)],op1,op0,op6,.prime .q [3,53,7,3,11],op0,window [(11568,11570)]]
def states143 : List Cell := [cell 263 16635 16638 6 4 4 [65],cell 263 16658 16662 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block143 : Covers states142 states143 :=
  Covers.ofReplay (code := steps143) (by rfl)

private def steps144 : List Step := [op0,window [(35494,35512)],op1,window [(36651,36675)],op1,op0,op6,.prime .q [3,13,5,3,31,19,3,5,17,3,7],.prime .q [3,61,13,3],op0,window [(11499,11501)],op0,window [(34853,34871)],op1,op6,window [(35968,35991)],op1,op0,op1,op1,op4,op0,window [(11480,11482)],op0,window [(34680,34697)],window [(35784,35807)],op20,op0,window [(11469,11471)],op0,window [(34577,34595)],window [(35675,35697)],.prime .q [3,17,83,3],op0,window [(11454,11456)],op0,window [(34442,34459)],window [(35530,35553)],op1,op0,op1,op0,op3,.prime .q [3,7,5,3,37,31,3,5,7,3,13,47,3,19],op2,op4,op3,op0,window [(11358,11360)],op0,window [(33590,33606)],window [(34625,34646)],.prime .q [3,5,11,3,23],op2,op0,window [(11333,11334)],op0,window [(33369,33385)],window [(34390,34411)],op1,.prime .q [7,3,79,5,3,11],op0,window [(11325,11327)],op0,window [(33307,33323)],window [(34324,34345)],op1,op0,op1,op5,op0,window [(11300,11302)],op0,window [(33091,33107)],op1,quadratics [[226922113503338317195189627635505272264,453823655697326561983671483170726943084]],window [(34095,34115)],op308,.prime .q [11,3,47,67,3],op0,window [(11230,11232)],op0,window [(32493,32508)],op1,window [(33461,33480)],op16,op0,window [(11209,11211)],op0,window [(32319,32334)],op1,window [(33276,33295)],op1,op5,op42,op3,op2,.prime .q [5,3,83,17,3,5,43,3,7],op0,window [(11157,11159)],op0,window [(31894,31908)],op1,window [(32826,32844)],op1,op1,op0,.prime .q [3,13,11,3],op0,window [(11123,11125)],op0,window [(31619,31632)],window [(32534,32552)],op67,.prime .q [3,5,31,3,11,13,3],op0,window [(11093,11095)],op0,window [(31376,31389)],op1,window [(32277,32294)],op3,op10,op0,window [(11063,11065)],op0,window [(31137,31151)],op1,op1,op6,window [(32025,32042)],op1,.prime .q [79,3,5,7,3,37],op2,op3,.prime .q [3,89,5,3,53],op5,.prime .q [3,41,17,3,11,7,3],op0,window [(10985,10986)],op23,op0,window [(30524,30537)],op1,window [(31376,31393)],op1,op0,op6,op0,op1,op0,op6,op4,op0,window [(10959,10961)],op0,window [(30326,30339)],window [(31167,31184)],op1,op1,op0,op31,op0,window [(10950,10951)],op0,window [(30253,30265)],op1,quadratics [[209020117451102177691563803344045815769,418019509060121974235692209364585339988]],window [(31090,31106)],op2,op0,window [(10937,10938)],op1,quadratics [[1598117865944591182765378227229051,3195797451100872952667928329788077]],op0,window [(30156,30168)],op1,window [(30987,31004)],op57,op0,window [(10930,10932)],op0,window [(30108,30120)],op1,window [(30937,30953)],op1,op0,quadratics [[3771828367536194560162339126120141399962671,7543290999751189747662350582007367995483528]],op1,op1,op0,op6]
def states144 : List Cell := [cell 263 17378 17382 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block144 : Covers states143 states144 :=
  Covers.ofReplay (code := steps144) (by rfl)

private def steps145 : List Step := [op2,op4,op0,window [(10911,10913)],op0,window [(29965,29976)],window [(30785,30801)],op13,op0,window [(10902,10904)],op0,window [(29893,29905)],window [(30710,30726)],op129,op74,op83,op0,window [(10880,10882)],op0,window [(29729,29741)],op1,op6,window [(30537,30553)],op1,op0,op6,op0,op78,op0,window [(10871,10872)],op0,window [(29660,29671)],op1,window [(30464,30479)],op5,op0,window [(10852,10854)],op1,op0,window [(29522,29533)],op1,window [(30318,30333)],op2,op7,op0,window [(10837,10838)],op0,window [(29408,29419)],window [(30198,30213)],op1,op1,op0,op14,op125,op0,window [(10818,10820)],op0,window [(29273,29284)],window [(30056,30071)],op1,op0,op6,op1,op0,op6,.prime .q [3,5,11,3,7,31,3,67],op2,op0,window [(10779,10780)],op0,window [(28986,28997)],window [(29753,29768)],.prime .q [5,3,11,59,3,5,19,3,13],op0,window [(10773,10774)],op0,window [(28943,28953)],op1,window [(29707,29722)],op1,op2,op0,window [(10743,10744)],op0,window [(28727,28738)],window [(29481,29495)],.prime .q [23,3,7,5,3],op3,op0,window [(10719,10721)],op0,window [(28558,28569)],op1,op68,window [(29303,29317)],op1,op0,quadratics [[3604302012691611095142375000619601171258064,7208235047187076268188099417330260832639881]],op12,op0,window [(10716,10718)],op0,window [(28538,28548)],op1,window [(29281,29295)],op11,op0,window [(10702,10703)],op0,window [(28433,28444)],window [(29171,29185)],op1,op3,op0,window [(10693,10694)],op0,window [(28371,28382)],window [(29106,29120)],.prime .q [3,37,5,3],.prime .q [53,3,5,17,3],op0,window [(10675,10677)],op0,window [(28248,28259)],window [(28977,28990)],op3,op2,op0,window [(10655,10656)],op0,window [(28107,28117)],op1,op1,window [(28828,28841)],.prime .q [7,3,19,5,3,13,83,3,5],op24,op0,window [(10621,10622)],op0,window [(27868,27878)],window [(28577,28590)],op1,op0,op6,.prime .q [3,7,11,3,29,5,3,59,7,3,5,37,3,11],.prime .q [3,79],op2,op0,window [(10561,10563)],op0,window [(27463,27473)],window [(28151,28164)],op1,op0,quadratics [[3495594159507949559382955858903328385016413,6990815826475903134118783212489490150015685]],op1,op0,op16,op0,window [(10556,10557)],op0,window [(27425,27435)],op1,op1,window [(28111,28124)],op1,op0,quadratics [[3491918295985887209733037184671945735236735,6983463961697953026318629937137337193724441]],op1,op0,op294,.prime .q [7,3,13,17,3],op4,op0,window [(10514,10515)],op0,window [(27146,27156)],window [(27818,27831)],op1,op3,.prime .q [3,5,47,3,7,13,3,11,89,3,17,5,3],op0,window [(10503,10504)],op0,window [(27073,27083)],window [(27742,27754)],op1,op1,op0,op6,op3,op5]
def states145 : List Cell := [cell 263 18014 18018 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block145 : Covers states144 states145 :=
  Covers.ofReplay (code := steps145) (by rfl)

private def steps146 : List Step := [op2,op3,op0,window [(10449,10450)],op0,window [(26716,26724)],op1,op1,window [(27366,27378)],op1,op0,.prime .q [3,71,29,3,7,5,3],op91,op3,.prime .q [3,83],op0,window [(10406,10407)],op0,window [(26438,26447)],window [(27075,27087)],op25,op31,op0,window [(10385,10386)],op0,window [(26303,26311)],window [(26933,26944)],.prime .q [3,47,43,3,29,7,3,31,5,3,61],op0,window [(10374,10376)],op0,window [(26235,26244)],op1,window [(26862,26874)],.prime .q [3,5,11,3,19],op8,.prime .q [3,13,5,3,11,7,3,5],op0,window [(10320,10321)],op1,op6,op0,window [(25890,25898)],window [(26500,26511)],op83,op0,window [(10297,10298)],op0,window [(25746,25754)],op1,window [(26349,26360)],op1,op2,.prime .q [13,3,41,5,3,7],op0,window [(10284,10286)],op0,window [(25666,25674)],op1,window [(26266,26277)],op5,op0,window [(10267,10268)],op0,window [(25557,25564)],window [(26151,26162)],op1,op0,op2,.prime .q [7,3,89,53,3],.prime .q [5,3,67],op5,.prime .q [3,7,29,3,17],op0,window [(10222,10223)],op1,op6,op0,window [(25280,25288)],window [(25862,25872)],op2,op4,op0,window [(10202,10203)],op0,window [(25160,25167)],window [(25736,25746)],op1,.prime .q [61,3,5,13,3],op0,window [(10195,10196)],op0,window [(25115,25122)],op1,window [(25689,25699)],op1,op27,op123,op3,.prime .q [3,5,7,3,11,19,3],op0,window [(10156,10157)],op0,window [(24880,24887)],window [(25443,25453)],.prime .q [47,3,59,5,3,13,73,3,5],op2,op0,window [(10113,10114)],op0,window [(24623,24630)],op1,quadratics [[181593569757925261366985228731453641481,363165016441366030345455803939440935659]],window [(25174,25184)],op3,op0,window [(10108,10109)],op0,window [(24595,24602)],window [(25145,25155)],op1,op0,op6,op295,op0,window [(10105,10107)],op0,window [(24581,24588)],window [(25130,25140)],.prime .q [5,3,17,71,3,5,41,3],.prime .q [67,3,7],op0,window [(10072,10074)],op0,window [(24387,24394)],op1,window [(24927,24937)],op2,op186,op2,op3,op0,window [(10038,10039)],op0,window [(24183,24190)],window [(24715,24724)],op15,op0,window [(10035,10036)],op0,window [(24170,24177)],window [(24701,24710)],op1,op0,.prime .q [3,47,5,3,7,11,3,5,17,3],op7,op0,window [(10003,10004)],op0,window [(23985,23991)],window [(24507,24516)],op1,op0,.prime .q [83,3,11,5,3,41],op0,window [(9996,9997)],op0,window [(23945,23952)],window [(24467,24475)],op1,op0,op6,op5,op8,op0,window [(9974,9975)],op0,window [(23816,23822)],window [(24331,24340)],op1,.prime .q [3,23,97,3],op4,op3,op19,op0,window [(9947,9948)],op0,window [(23663,23669)],op1,op6,window [(24172,24181)],op1]
def states146 : List Cell := [cell 263 18843 48363 8 6 4 [65],cell 263 18862 18866 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block146 : Covers states145 states146 :=
  Covers.ofReplay (code := steps146) (by rfl)

private def steps147 : List Step := [op0,op6,op3,op0,window [(9936,9937)],op0,window [(23600,23607)],op1,window [(24106,24115)],op1,op0,op2,op0,window [(9933,9935)],op0,window [(23588,23594)],op1,window [(24093,24102)],op3,op0,window [(9929,9930)],op1,quadratics [[1842879570194690440690572852028602,3685202435257739035736032576088803]],op0,window [(23563,23569)],window [(24067,24076)],op1,.prime .q [3,7,5,3,11,13,3,5,7,3],op0,window [(9927,9928)],op0,window [(23550,23557)],op1,op6,window [(24054,24063)],op3,op2,op0,window [(9900,9902)],op0,window [(23402,23408)],window [(23900,23908)],op69,op4,op0,window [(9890,9891)],op0,window [(23341,23347)],window [(23836,23845)],.prime .q [19,3,5,53,3],op0,window [(9883,9884)],op0,window [(23305,23311)],window [(23799,23807)],op1,op11,op0,window [(9870,9871)],op0,window [(23233,23239)],window [(23723,23731)],.prime .q [7,3,13,5,3,37],op0,window [(9863,9865)],op0,window [(23197,23203)],window [(23686,23694)],op90,.prime .q [89,3,7,13,3],op4,op0,window [(9825,9826)],op0,window [(22985,22991)],window [(23465,23473)],op1,op0,op6,op13,op2,op309,.prime .q [43,3,53,5,3,29],op229,op0,window [(9754,9755)],op0,window [(22599,22605)],window [(23063,23071)],op1,op0,op6,op0,op111,op0,window [(9741,9742)],op0,window [(22533,22539)],window [(22994,23002)],op2,op0,window [(9735,9736)],op0,window [(22500,22506)],op1,window [(22960,22967)],op1,op0,op1,op4,op3,op0,window [(9725,9726)],op0,window [(22446,22451)],window [(22903,22910)],op1,.prime .q [3,5,23,3,31],op0,window [(9723,9724)],op0,window [(22435,22440)],window [(22892,22899)],op18,op81,.prime .q [3,5,7,3,19,17,3],op0,window [(9693,9694)],op0,window [(22274,22279)],op1,op1,op6,window [(22724,22731)],op1,op3,op0,op0,window [(22189,22194)],window [(22636,22643)],op1,op0,op1,op43,op20,.prime .q [3,89,31,3,17,7,3,11,5,3],op0,op0,window [(22085,22090)],window [(22527,22534)],op3,.prime .q [3,5,71,3,37],op0,op0,window [(21961,21966)],op1,quadratics [[174158572704254698041977593763449881356,348293356503622076552562506866076055123]],window [(22399,22406)],op8,op2,op0,op0,window [(21870,21875)],op1,window [(22304,22311)],op4,.prime .q [7,3,5,11,3,43,13,3],op3,op0,op0,window [(21730,21735)],window [(22158,22165)],.prime .q [3,29,5,3,7],op5,op0,op0,window [(21661,21666)],window [(22087,22094)],op1,op2,op0,op0,window [(21632,21637)],window [(22056,22063)],op1,op0,op6,.prime .q [7,3,97,41,3],op0,op0,window [(21612,21617)],op1]
def states147 : List Cell := [cell 263 19583 19586 8 4 4 [65],cell 263 19606 19610 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block147 : Covers states146 states147 :=
  Covers.ofReplay (code := steps147) (by rfl)

private def steps148 : List Step := [window [(22036,22043)],op1,op0,op79,op0,op0,window [(21554,21559)],op1,op1,op6,window [(21975,21982)],op5,.prime .q [3,7,11,3,31],op0,op0,window [(21487,21491)],op1,quadratics [[173406485965344245379247726408326421477,346788763291020441226930915347389433861]],window [(21905,21912)],op2,op4,op0,op0,window [(21410,21415)],window [(21826,21833)],.prime .q [13,3,5,43,3],op0,op0,window [(21382,21387)],window [(21797,21803)],op220,op3,.prime .q [3,7,5,3,71],op0,op0,window [(21288,21293)],window [(21699,21706)],op1,op0,op6,.prime .q [3,5,7,3,41],op2,.prime .q [11,3,13,5,3,19],op0,op0,window [(21159,21163)],window [(21565,21571)],op5,.prime .q [3,11,23,3,47,7,3],op4,op3,op0,op0,window [(20969,20974)],window [(21368,21374)],op53,op0,op0,window [(20960,20965)],window [(21358,21365)],.prime .q [61,3,7],.prime .q [3,37,5,3,23,7,3,5],op15,op0,op0,window [(20802,20806)],window [(21194,21200)],op310,op3,.prime .q [3,17,5,3,43,11,3,5,37,3,7,79,3],op0,op0,window [(20621,20625)],window [(21006,21012)],op1,op0,op6,op3,op0,op0,window [(20503,20507)],window [(20884,20890)],.prime .q [3,11,5,3,13,19,3,5,89,3],op41,op0,op0,window [(20404,20408)],op1,window [(20781,20787)],op3,op10,.prime .q [17,3,5,7,3],op0,op0,window [(20330,20334)],window [(20705,20710)],op3,op83,op2,op46,.prime .q [3,5,67,3,29,53,3,13,7,3],op0,op0,window [(20201,20205)],window [(20571,20577)],op4,op3,op0,op0,window [(20090,20094)],window [(20456,20462)],.prime .q [3,5,73,3],op0,op0,window [(20083,20087)],window [(20448,20453)],op56,op2,op0,op0,window [(20012,20016)],window [(20375,20381)],op4,op0,op0,window [(19997,20001)],op1,quadratics [[172513078290978958293875619286139650571,345000278326304481133399972735623277822]],window [(20359,20365)],op1,op0,quadratics [[3068642268136203828473425289205975376756339,6136832400974318155779082942240067317158812]],op13,op2,.prime .q [17,3,61,23,3],op0,op0,window [(19928,19931)],window [(20287,20293)],.prime .q [5,3,7,101,3,5,59,3],op0,op0,window [(19882,19886)],window [(20240,20245)],.prime .q [7,3,17,11,3],op0,op0,window [(19814,19817)],window [(20169,20174)],op1,op0,op6,.prime .q [5,3,53,13,3,5,29,3,7],op0,op0,window [(19769,19772)],window [(20123,20128)],op1,op0,quadratics [[3069344066055509891735214142228199703041307,6138230590138440482036639260384405498431976]],op2,op72,op4,.prime .q [31,3,5],op0,op0,window [(19635,19639)],window [(19985,19990)],op2,op3,.prime .q [3,43,19,3,7,5,3],.prime .q [41,3,5,7,3],op3,op0,op0,window [(19483,19487)],op1,quadratics [[172836765394852648297289022471879583210,345646920048307931324444668800308273882]],window [(19827,19832)],.prime .q [3,11,13,3],op79,op294,op0,op0,window [(19412,19416)],window [(19753,19758)],op3,op0,op0,window [(19377,19381)],op1,op1]
def states148 : List Cell := [cell 263 20663 38763 7 6 4 [65],cell 263 20663 20666 8 4 4 [65],cell 263 20666 20670 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block148 : Covers states147 states148 :=
  Covers.ofReplay (code := steps148) (by rfl)

private def steps149 : List Step := [op6,window [(19717,19722)],op2,op7,.prime .q [5,3,79,11,3,5],op0,op0,window [(19335,19338)],window [(19673,19678)],.prime .q [3,13,43,3,7],.prime .q [3,11,5,3,97,7,3,5,13,3],.prime .q [19,3,37],.prime .q [3,101,5,3,7,29,3,5,11,3,17,7,3],op3,op2,.prime .q [5,3,11,53,3,5,31,3,7],op2,op3,op2,op0,op0,window [(18942,18946)],window [(19267,19272)],.prime .q [5,3,19,37,3,5],.prime .q [3,47,11,3],op134,op3,op0,op0,window [(18812,18816)],window [(19133,19137)],.prime .q [3,5,7,3,23],op0,op0,window [(18806,18809)],window [(19126,19131)],.prime .q [3,13,67,3,17,5,3],op0,op0,window [(18768,18771)],window [(19086,19091)],op1,op0,op3,.prime .q [3,5,41,3,83,13,3,53,7,3,61,5,3],op0,op0,window [(18711,18714)],op1,window [(19027,19032)],op1,op0,op6,.prime .q [59,3,5],.prime .q [3,11,97,3,7,71,3,19,5,3],op0,op0,window [(18598,18601)],window [(18911,18915)],op1,op0,quadratics [[3094482476288026877430744436731381112404479,6188474102503148509362986435586577920858905]],op1,op13,op2,op27,.prime .q [103,3],op0,op0,window [(18475,18479)],window [(18784,18789)],op1,op0,op6,op185,op0,op0,window [(18457,18460)],op1,quadratics [[174777996920571165555360883112752173960,349527588510912612997428230923849979323]],window [(18765,18770)],op2,op0,op0,window [(18415,18418)],window [(18722,18726)],op136,.prime .q [3,29,5,3,23],op5,op8,op0,op0,window [(18326,18329)],window [(18629,18634)],op2,.prime .q [47,3,13,5,3,59,11,3,5],op2,.prime .q [17,3,19,13,3,7,5,3],op3,op0,op0,window [(18174,18177)],window [(18473,18477)],.prime .q [3,5,7,3,71],op0,op0,window [(18168,18171)],window [(18467,18471)],op24,op0,op0,window [(18134,18137)],window [(18431,18435)],op1,op2,op4,op0,op0,window [(18105,18108)],window [(18402,18406)],.prime .q [23,3,5,11,3,13],op0,op0,window [(18088,18091)],op1,window [(18384,18388)],.prime .q [3,31,7,3,47,5,3,11],op17,op0,op0,window [(17998,18001)],window [(18291,18295)],.prime .q [41,3,7],op0,op0,window [(17970,17973)],op1,window [(18262,18266)],op140,op311,op5,op295,op33,op4,op0,op0,window [(17774,17777)],window [(18059,18063)],op1,op0,op6,op3,op0,op0,window [(17758,17760)],window [(18043,18047)],op5,.prime .q [3,7,83,3,73,11,3],op4,op0,op0,window [(17694,17697)],window [(17977,17981)],op3,op0,op0,window [(17678,17681)],op1,op6,window [(17961,17964)],.prime .q [3,5,17,3,11],op15,.prime .q [3,7,5,3,61,67,3,5,7,3,17,13,3],op0,op0,window [(17626,17628)],op1,window [(17907,17910)],op3,op0,op0,window [(17553,17556)],window [(17832,17835)],op263,.prime .q [47,3,5],.prime .q [3,97,19,3,11,7,3],op4,op0,op0,window [(17461,17464)],window [(17737,17740)],op1]
def states149 : List Cell := [cell 263 21947 35475 8 5 4 [65],cell 263 21958 21962 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block149 : Covers states148 states149 :=
  Covers.ofReplay (code := steps149) (by rfl)

private def steps150 : List Step := [op0,quadratics [[3165338335504603369857106754397631149704242,6330141352501595970861081423079708983150884]],.prime .q [79,3,5],op93,op26,op0,op0,window [(17411,17413)],window [(17685,17688)],.prime .q [5,3,101,7,3,5,23,3,103,73,3],.prime .q [41,3,11,5,3,7,61,3,5],op82,op0,op0,window [(17277,17279)],window [(17547,17550)],op3,op0,op0,window [(17253,17255)],window [(17522,17525)],op47,op3,op0,op0,window [(17224,17226)],window [(17492,17495)],.prime .q [3,5,11,3,7],op0,op0,window [(17219,17221)],window [(17487,17490)],op2,op0,op0,window [(17190,17192)],op1,window [(17457,17460)],op14,op0,op0,window [(17180,17183)],window [(17447,17450)],op1,op0,op6,.prime .q [5,3,11,17,3,5,29,3,41],op2,op3,op0,op0,window [(17109,17111)],window [(17373,17377)],op1,op0,op6,.prime .q [3,7,5,3,31],.prime .q [3,5,7,3,13,11,3,71],op103,op3,op17,op0,op0,window [(17005,17008)],window [(17267,17270)],op3,op2,.prime .q [7,3,53,5,3,67,19,3,5],.prime .q [3,23,17,3,7,11,3],.prime .q [5,3,13,7,3,5,103,3,11,47,3,17],op2,op16,op0,op0,window [(16819,16821)],window [(17074,17077)],op1,op0,op6,op5,op2,op0,op0,window [(16787,16790)],window [(17042,17045)],.prime .q [7,3,19,59,3],op4,op0,op0,window [(16752,16754)],window [(17005,17009)],op127,op0,op0,window [(16739,16741)],op1,op6,window [(16992,16995)],.prime .q [3,7,23,3,11],op0,op0,window [(16721,16723)],window [(16974,16977)],.prime .q [3,89,5,3,43],op5,op2,.prime .q [13,3,47],.prime .q [3,7,5,3,17,11,3,5,7,3],op0,op0,window [(16630,16632)],op1,window [(16879,16883)],op1,op6,op0,op3,.prime .q [3,41,37,3,11,5,3],op0,op0,window [(16578,16580)],window [(16827,16830)],op1,op6,op0,.prime .q [83,3,5,31,3,19],op0,op0,window [(16544,16546)],window [(16791,16795)],.prime .q [3,59,7,3],op4,op0,op0,window [(16494,16496)],window [(16739,16743)],op1,op262,op0,op0,window [(16481,16483)],window [(16726,16730)],.prime .q [101,3,7,19,3],op0,op0,window [(16456,16458)],window [(16701,16704)],op184,op24,op0,op0,window [(16402,16404)],window [(16645,16648)],op2,.prime .q [107,3,13,5,3,7,73,3,5],op2,.prime .q [7,3,23,13,3],op4,op3,op5,op8,.prime .q [3,37,17,3,29,5,3],op124,.prime .q [3,13,19,3,83,11,3,7,5,3],op0,op0,window [(16221,16223)],window [(16458,16461)],op3,.prime .q [3,5,7,3,11,31,3,43,23,3,71,5,3],op94,op228,op2,.prime .q [7,3,41,5,3,13,17,3,5],op0,op0,window [(16084,16086)],window [(16318,16321)],op2,op0,op0,window [(16046,16048)],window [(16278,16281)],.prime .q [59,3,7,29,3],.prime .q [5,3,103,7,3,5,19,3,61,43,3],.prime .q [89,3,107,5,3,7,11,3,5],op0,op0,window [(15970,15972)],op1,window [(16200,16203)],op2]
def states150 : List Cell := [cell 263 23355 23358 4 4 4 [65],cell 263 23362 23366 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block150 : Covers states149 states150 :=
  Covers.ofReplay (code := steps150) (by rfl)

private def steps151 : List Step := [op0,op0,window [(15933,15935)],window [(16162,16165)],op52,op0,op0,window [(15925,15927)],window [(16154,16157)],op25,op0,op0,window [(15911,15912)],window [(16139,16142)],op1,op6,op0,op1,op6,op0,op3,op0,op0,window [(15892,15894)],window [(16120,16123)],.prime .q [3,5,23,3,7,13,3],op3,.prime .q [3,19,5,3,37],op0,op0,window [(15855,15857)],window [(16082,16085)],.prime .q [3,5,11,3,59],op312,op0,op0,window [(15812,15813)],window [(16037,16040)],op3,op2,op4,.prime .q [13,3,5,47,3],op11,op7,.prime .q [5,3,53],op0,op0,window [(15686,15688)],window [(15908,15911)],op5,op0,op0,window [(15672,15674)],window [(15894,15897)],op2,op0,op0,window [(15662,15664)],window [(15883,15886)],op3,op0,op0,window [(15655,15657)],window [(15876,15879)],op1,op6,op0,op8,.prime .q [3,13,5,3,17,7,3,5,71,3,29],op0,op0,window [(15641,15643)],window [(15862,15864)],op2,.prime .q [11,3,31,5,3,7,109,3,5],op22,.prime .q [73,3],op4,.prime .q [43,3,5,17,3,7],op0,op0,window [(15520,15522)],window [(15738,15740)],op1,op6,op0,op6,op0,op2,.prime .q [79,3],op4,op0,op0,window [(15480,15481)],window [(15696,15699)],op3,op0,op0,window [(15470,15471)],window [(15686,15688)],.prime .q [3,5,13,3,17],op18,op0,op0,window [(15446,15448)],window [(15661,15664)],op1,op6,op0,op10,op0,op0,window [(15436,15438)],window [(15651,15654)],op3,op0,op0,window [(15420,15421)],window [(15634,15637)],op12,op27,.prime .q [19,3,67,5,3,13,11,3,5],op0,op0,window [(15390,15392)],op1,window [(15604,15606)],op2,.prime .q [41,3,61,7,3,11,5,3,23,53,3,5],op2,op3,op8,.prime .q [3,17,5,3,31,7,3,5,11,3],op0,op0,window [(15289,15290)],op1,quadratics [[199247809830230063568644463018909145285,398456528467637350865399973348211899055]],window [(15500,15502)],op3,op0,op0,window [(15254,15255)],window [(15463,15466)],.prime .q [3,13,47,3,43,5,3,7,107,3,5],op2,op0,op0,window [(15212,15214)],window [(15421,15423)],op7,op0,op0,window [(15206,15208)],window [(15414,15417)],op3,op0,op0,window [(15196,15198)],window [(15405,15407)],op2,op0,op0,window [(15193,15195)],window [(15402,15404)],op4,op0,op0,window [(15187,15189)],op1,quadratics [[200808917435768431832611445598040884510,401578172829778351437202531182906497549]],window [(15395,15398)],.prime .q [17,3,5,67,3,7,11,3,53,61,3],op0,op0,window [(15178,15179)],window [(15385,15388)],op4,op127,op0,op0,window [(15131,15132)],op1,quadratics [[201711172832231864972890928401134164033,403382357987303905467215918760234104563]],window [(15337,15340)],op2,op3,op313,op11,op187,.prime .q [3,5,19,3,11,17,3],op77]
def states151 : List Cell := [cell 263 24455 24458 4 4 4 [65],cell 263 24478 24482 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block151 : Covers states150 states151 :=
  Covers.ofReplay (code := steps151) (by rfl)

private def steps152 : List Step := [op0,op0,window [(15012,15013)],window [(15215,15217)],op3,op128,op3,op0,op0,window [(14976,14977)],window [(15178,15180)],op50,op4,op0,op0,window [(14958,14959)],window [(15159,15162)],op13,op2,op0,op0,window [(14937,14938)],window [(15138,15140)],op1,op6,op0,.prime .q [71,3,11],op0,op0,window [(14931,14932)],window [(15132,15134)],.prime .q [3,19,5,3,7],.prime .q [3,5,31,3,13,7,3,109,97,3],op4,.prime .q [11,3,5,13,3,7],op0,op0,window [(14861,14862)],window [(15060,15062)],op1,op6,op0,op6,op0,op2,.prime .q [53,3,11,5,3,17,47,3,5,83,3,89],op2,op0,op0,window [(14797,14799)],op1,quadratics [[207530796789840571397139833165160025778,415019523683719688589186331229599255168]],window [(14995,14997)],op3,op0,op0,window [(14792,14793)],window [(14989,14991)],op81,op0,op0,window [(14789,14790)],window [(14986,14988)],op12,op0,op0,window [(14772,14773)],window [(14968,14971)],op1,op6,op0,.prime .q [79,3,19],op2,op0,op0,window [(14746,14748)],op1,window [(14942,14944)],op46,.prime .q [3,5,17,3,31],op0,op0,window [(14729,14731)],op1,op6,window [(14925,14927)],op2,.prime .q [7,3,23,5,3,59],op0,op0,window [(14707,14708)],window [(14902,14904)],op5,.prime .q [3,17,11,3,7,37,3],op4,op13,op2,op14,op41,op0,op0,window [(14624,14625)],window [(14817,14819)],op16,op0,op0,window [(14616,14617)],window [(14808,14810)],op5,op0,op0,window [(14605,14606)],window [(14797,14799)],op1,op6,op0,op42,op0,op0,window [(14596,14598)],window [(14788,14791)],.prime .q [11,3,83,5,3],op0,op0,window [(14583,14584)],window [(14775,14777)],op3,op5,op0,op0,window [(14564,14565)],window [(14755,14757)],op8,op0,op0,window [(14556,14557)],window [(14747,14749)],op1,op6,op0,.prime .q [3,29,19,3,17,5,3],op0,op0,window [(14548,14549)],op1,op6,window [(14739,14741)],op31,op83,.prime .q [3,41],op0,op0,window [(14508,14509)],window [(14697,14700)],op135,op0,op0,window [(14500,14501)],window [(14689,14691)],op12,op3,op0,op0,window [(14471,14472)],window [(14659,14662)],op18,.prime .q [3,13,5,3,73,17,3,5],op2,op0,op0,window [(14437,14438)],op1,quadratics [[214965090336459756739852066092383363233,429885517242559063367954299702873314482]],window [(14624,14627)],op1,op6,op0,op109,op7,op0,op0,window [(14424,14425)],window [(14611,14613)],op4,op0,op0,window [(14416,14417)],window [(14603,14605)],.prime .q [11,3,5,53,3],.prime .q [19,3,7,31,3,11,5,3],op13,op0]
def states152 : List Cell := [cell 263 25379 25382 6 4 4 [65],cell 263 25394 25398 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block152 : Covers states151 states152 :=
  Covers.ofReplay (code := steps152) (by rfl)

private def steps153 : List Step := [op0,window [(14369,14371)],op1,quadratics [[216471800593298441787097329180869009726,432898411888583853032191389155494952730]],window [(14555,14557)],op15,.prime .q [3,97,71,3],op0,op0,window [(14351,14353)],window [(14537,14539)],op16,.prime .q [3,5,11,3,29,7,3,47],op0,op0,window [(14329,14330)],window [(14514,14516)],op2,.prime .q [5,3,11,41,3,5],op0,op0,window [(14301,14302)],window [(14485,14487)],op8,op0,op0,window [(14283,14284)],window [(14467,14469)],.prime .q [3,17,113,3,53,5,3,13],op53,op0,op0,window [(14253,14254)],window [(14436,14438)],op1,op6,op0,.prime .q [11,3,67],op0,op0,window [(14241,14242)],window [(14423,14425)],op1,op6,op0,op10,op0,op0,window [(14231,14232)],window [(14413,14415)],.prime .q [23,3,5,7,3],op0,op0,window [(14219,14220)],window [(14401,14403)],op1,op6,op3,.prime .q [3,101],op0,op0,window [(14201,14203)],window [(14383,14385)],.prime .q [3,41,5,3,37],.prime .q [3,5,29,3,71],op314,op0,op0,window [(14165,14166)],window [(14345,14347)],op1,op6,op2,op0,op0,window [(14121,14122)],window [(14301,14303)],op1,op6,op0,op4,op13,op2,op0,op0,window [(14100,14101)],window [(14279,14281)],op1,op6,op0,op72,op0,op0,window [(14095,14096)],window [(14274,14276)],op3,op0,op0,window [(14088,14089)],window [(14267,14269)],op2,op0,op0,window [(14085,14087)],op1,op6,window [(14264,14266)],.prime .q [5,3,7,67,3,5,17,3],.prime .q [7,3,11,23,3],op4,op31,op8,op21,op2,.prime .q [5,3,31,11,3,5,41,3],op0,op0,window [(14010,14011)],op1,op6,window [(14187,14189)],op3,op2,op0,op0,window [(13987,13988)],window [(14163,14165)],op3,op0,op0,window [(13982,13983)],window [(14158,14160)],op1,op6,op0,.prime .q [3,7,5,3,47,29,3,5,7,3,83],op0,op0,window [(13980,13981)],window [(14156,14158)],op2,op14,op4,op0,op0,window [(13941,13942)],window [(14116,14118)],.prime .q [31,3,5,11,3,37],op0,op0,window [(13934,13935)],window [(14109,14111)],op315,op0,op0,window [(13918,13919)],window [(14093,14094)],op8,op0,op0,window [(13884,13885)],window [(14058,14060)],op2,op4,op218,op0,op0,window [(13866,13867)],window [(14039,14041)],op11,.prime .q [19,3,23,5,3,7,17,3,5],op2,op0,op0,window [(13824,13825)],window [(13996,13998)],op1,op6,op0,op6,op0,.prime .q [7,3,59],op2,op45,op0,op0,window [(13806,13807)],op1,op6,window [(13978,13980)],op5,op8]
def states153 : List Cell := [cell 263 26355 26358 4 4 4 [65],cell 263 26366 26370 4 4 4 [65],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block153 : Covers states152 states153 :=
  Covers.ofReplay (code := steps153) (by rfl)

private def steps154 : List Step := [op0,op0,window [(13791,13792)],window [(13962,13964)],op1,op6,op0,op6,op0,op2,op0,op0,window [(13784,13786)],window [(13956,13957)],op316,op3,op10,op0,op0,window [(13745,13746)],window [(13915,13917)],.prime .q [101,3,5,7,3],op0,op0,window [(13735,13736)],window [(13904,13906)],.prime .q [17,3,13],.prime .q [3,29,5,3],op264,op0,op0,window [(13702,13703)],window [(13871,13873)],.prime .q [3,23,13,3,11,7,3,37,5,3,97],op5,op0,op0,window [(13668,13669)],window [(13837,13838)],.prime .q [3,47,53,3,7],op0,op0,window [(13662,13663)],window [(13830,13832)],op1,op6,op0,op6,op0,op2,op186,op2,.prime .q [67,3],op0,op0,window [(13626,13627)],op1,op6,window [(13794,13795)],op3,.prime .q [3,11,5,3,7,13,3,5,19,3,31,7,3],op0,op0,window [(13618,13619)],window [(13785,13787)],.prime .q [29,3,43,5,3,17],op0,op0,window [(13589,13590)],window [(13755,13757)],op1,op6,op0,.prime .q [3,5,11,3,7,59,3],op0,op0,window [(13574,13575)],window [(13740,13742)],op3,.prime .q [3,13,5,3,11],op5,op2,.prime .q [31,3,29,13,3,7,5,3,89],op12,op11,.prime .q [43,3],op4,op30,op0,op0,window [(13485,13486)],window [(13649,13650)],op1,op6,.prime .q [3,13,97,3],.prime .q [7,3,103,5,3],.prime .q [23,3,5,13,3,59],op0,op0,window [(13618,13620)],op40,.prime .q [5,3,83,7,3,5],.prime .q [3,11,29,3,19,17,3],.prime .q [5,3,7,71,3,5],op44,op25,op3,window [(655,701)],op0,op1,op0,op1,op0,op1,op0,op1,op6,op5,op8,window [(537,566)],op0,op1,op2,op14,window [(447,466)],op0,op1,op0,op0,op1,op4,window [(409,425)],op0,op1,quadratics [[426423189684608782688619,849733804388473095118499]],op0,op1,op6,op0,op0,op1,op3,op19,op3,window [(335,345)],op0,op1,op2,op3,op34,window [(313,322)],op32,window [(288,294)],op0,op1,op2,window [(268,274)],op0,op1,op3,op2,op4,window [(255,260)],op3,window [(248,253)],op17,window [(246,251)],op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2]
def states154 : List Cell := [cell 275 802 806 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block154 : Covers states153 states154 :=
  Covers.ofReplay (code := steps154) (by rfl)

private def steps155 : List Step := [op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op3,op2,op64,op2,op3,op2,op65,op2,op56,op47,op13,op2,op27,op14,op66,op2,op7,op11,op67,op5,op71,op2,op4,op3,op17,op3,op24,op10,op3,op12,op3,op18,op73,op2,op3,op2,op7,op4,op20,op21,op8,op75,op3,op76,op16,op19,op7,op41,op46,op80,op2,op27,op4,op3,op5,op85,op10,op86,op3,op2,op4,op3,op5,op2,op3,op2,op77,op3,op5,op87,op41,op72,op16,op88,op43,op89,op2,op3,op2,op4,op20,op2,op3,op74,op81,op12,op3,op2,op3,op2,op4,op96,op97,op46,op98,op8,op2,op4,op13,op2,op99,op2,op92,op2,op7,op3,op2,op4,op3,op5,op100,op101,op18,op2,op3,op102,op2,op3,op47,op104,op3,op22,op105]
def states155 : List Cell := [cell 275 3482 3486 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block155 : Covers states154 states155 :=
  Covers.ofReplay (code := steps155) (by rfl)

private def steps156 : List Step := [op5,op24,op8,op113,op15,op2,op3,op78,op17,op114,op106,op115,op116,op5,op2,op3,op2,op3,op0,op1,window [(951853,951853)],op1,window [(1304217,1304217)],window [(1304732,1304732)],op10,op117,op11,op27,op118,op0,op1,window [(90410,90410)],window [(92700,92703)],op3,op0,op1,window [(62790,62790)],window [(63866,63867)],op119,op3,op0,op1,window [(48306,48306)],window [(48928,48928)],op120,op0,op1,window [(47110,47110)],window [(47701,47701)],op6,op4,op0,op1,window [(37128,37128)],window [(37486,37486)],op13,op0,op1,window [(35127,35127)],window [(35445,35445)],op18,op2,op3,op0,op1,window [(30288,30288)],window [(30520,30520)],op2,op0,op1,window [(29836,29836)],window [(30061,30061)],op16,op0,op1,window [(28974,28974)],window [(29185,29185)],op5,op82,op0,op1,window [(26334,26334)],window [(26505,26505)],op3,op103,op0,op1,window [(24449,24449)],window [(24595,24595)],op121,op0,op1,window [(23086,23086)],window [(23215,23215)],op122,op0,op1,window [(21434,21434)],window [(21543,21543)],op4,op0,op1,window [(20402,20402)],window [(20501,20501)],op131,op3,op2,op3,op0,window [(18322,18399)],op1,op1,op1,op0,op1,window [(767775,767775)],op1,window [(932076,932076)],window [(932267,932267)],op1,op0,window [(1905832,1905832)],op0,window [(1916199,1916199)],window [(1916351,1916351)],op0,op1,window [(3388523,3388523)],quadratics [[941912600896876333455482211710119621823790519400266,1883824367879939817186936037595762156127065201550182]],window [(3391051,3391051)],op1,op0,window [(3421431,3421431)],window [(3421917,3421918)],op0,window [(3424009,3424010)],window [(3424495,3424497)],op10,op0,window [(18169,18245)],op1,op1,op0,op1,window [(568004,568004)],op1,window [(652998,652998)],window [(653092,653092)],op1,op0,window [(1017513,1017513)],window [(1020460,1020503)],op0,op0,op1,window [(1326899,1326899)],window [(1327286,1327286)],op1,window [(1331916,1331990)],op0,op0,op0,op0,window [(1332305,1332379)],op0,op0,op0,op0,op91,op3,op0,window [(16661,16723)],op1,quadratics [[15539304552500234383643569054514,31075811415437854545705880451115]],op1,op1,op0,op1,window [(148318,148318)],window [(153425,153430)],op1,op0,window [(167659,167659)],window [(167739,167740)],op0,window [(174213,174220)],window [(174300,174307)],op142,op0,window [(16537,16599)],op1,op1]
def states156 : List Cell := [cell 275 4227 33147 5 4 4 [65],cell 275 4227 4230 6 4 4 [65],cell 275 4258 4262 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block156 : Covers states155 states156 :=
  Covers.ofReplay (code := steps156) (by rfl)

private def steps157 : List Step := [op1,op0,op1,window [(139082,139082)],window [(143554,143558)],op1,window [(155952,156022)],op0,window [(161596,161602)],window [(161671,161677)],op3,op5,op0,window [(15513,15566)],op1,op0,op1,window [(89430,89430)],window [(91227,91228)],op1,window [(96115,96142)],op0,window [(98194,98224)],op0,op0,op0,op1,op6,op0,op2,op3,op42,op79,op143,op144,op0,window [(13372,13409)],op1,op0,op1,window [(46501,46501)],window [(46961,46961)],op1,window [(48246,48252)],window [(48741,48748)],op2,op109,op0,window [(12407,12439)],op1,op1,op1,op0,op1,window [(36604,36604)],window [(36881,36881)],op1,window [(37676,37680)],window [(37970,37974)],op16,op0,window [(12221,12251)],op1,op1,op6,op0,op1,window [(35031,35031)],window [(35283,35283)],op1,window [(36012,36015)],op0,window [(36278,36283)],op145,op3,op2,op45,op0,window [(11381,11407)],op1,op1,op0,op1,window [(28916,28916)],window [(29083,29084)],op1,window [(29582,29584)],window [(29757,29759)],op146,op0,window [(11180,11205)],op0,op1,window [(27651,27651)],window [(27803,27803)],op1,window [(28259,28261)],window [(28417,28420)],op3,op2,op147,op0,window [(10668,10690)],op0,op1,window [(24716,24716)],window [(24835,24835)],op1,window [(25201,25202)],window [(25324,25326)],op5,op0,window [(10495,10516)],op1,op1,op1,op0,op1,window [(23809,23809)],window [(23919,23919)],op1,window [(24258,24260)],window [(24372,24374)],op0,op93,op0,window [(10370,10391)],op0,op1,window [(23175,23175)],window [(23278,23279)],op1,window [(23601,23602)],window [(23708,23709)],op2,op0,window [(10249,10269)],op1,op0,op1,window [(22577,22577)],window [(22675,22675)],op1,window [(22981,22983)],window [(23082,23084)],op123,op0,window [(10169,10189)],op1,op0,op1,window [(22197,22197)],window [(22291,22291)],op1,window [(22587,22589)],window [(22684,22686)],op3,op148,op4,op0,window [(9520,9537)],op1,op0,window [(19320,19389)],op1,op1,op1,op1,window [(19615,19687)],op1,op1,op0,op6,op3,op5,op2,op14,op0,window [(9232,9247)],op1,op0,window [(18169,18229)],op1,op1,window [(18430,18492)],op1,op1,op1,op1,op1,op1,op149]
def states157 : List Cell := [cell 275 4742 4746 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block157 : Covers states156 states157 :=
  Covers.ofReplay (code := steps157) (by rfl)

private def steps158 : List Step := [op5,op0,window [(8936,8950)],op0,window [(17058,17110)],op1,op1,op1,window [(17288,17342)],op1,op1,op1,op1,op2,op3,op0,window [(8797,8811)],op1,op0,window [(16559,16607)],op1,op1,op1,op6,window [(16775,16825)],op8,op2,op4,op150,op33,op0,window [(8411,8423)],op0,window [(15241,15281)],op1,op1,window [(15424,15466)],op1,op1,op1,op1,op132,op0,window [(8339,8350)],op0,window [(15006,15045)],op1,window [(15183,15224)],op1,op1,op28,op2,op0,window [(8109,8120)],op1,op0,window [(14279,14314)],op1,op1,op1,window [(14440,14475)],op1,op1,op7,op0,window [(8065,8076)],op0,window [(14144,14177)],op1,op1,op1,op6,window [(14301,14336)],op1,op1,op151,op0,window [(8000,8011)],op1,op6,op0,window [(13946,13978)],op1,window [(14099,14133)],op1,op110,op8,op2,op0,window [(7735,7745)],op1,op0,window [(13158,13187)],op1,op1,op1,window [(13294,13324)],op1,op152,op153,op12,op0,window [(7301,7309)],op0,window [(11949,11971)],op1,op1,op1,window [(12061,12084)],op1,op154,op2,op4,op0,window [(7122,7130)],op1,op1,op0,window [(11479,11499)],window [(11582,11603)],op1,op3,op0,window [(7076,7083)],op0,window [(11358,11378)],op1,window [(11459,11480)],op5,op155,op156,op0,window [(6855,6862)],op1,op0,window [(10799,10817)],window [(10890,10909)],op62,op1,op6,op0,op3,op157,op13,op0,window [(6651,6658)],op0,window [(10303,10319)],op68,window [(10387,10403)],op2,op0,window [(6600,6606)],op0,window [(10181,10196)],op1,quadratics [[257264446703428102637015411193708232,514453101072621607639396281934218230]],op1,window [(10262,10278)],op158,op0,window [(6575,6581)],op1,op0,window [(10121,10135)],window [(10201,10216)],op1,op159,op22,op3,op0,window [(6359,6365)],op0,window [(9618,9631)],op1,op1,op1,op6,window [(9690,9704)],op1,op2,op79,op5,op8,op0,window [(6247,6253)],op1,quadratics [[5651800105779315477138131758679,11300886913549398078527324687213]],op0,window [(9365,9377)],op1,op1]
def states158 : List Cell := [cell 275 5355 18755 7 6 4 [65],cell 275 5355 5358 8 4 4 [65],cell 275 5366 5370 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block158 : Covers states157 states158 :=
  Covers.ofReplay (code := steps158) (by rfl)

private def steps159 : List Step := [op6,window [(9434,9446)],op1,op1,op2,op0,window [(6215,6220)],window [(9292,9372)],op0,op0,op0,op0,op1,op3,op2,op4,op0,window [(6162,6167)],op1,window [(9174,9252)],op0,op0,op0,op0,op1,op94,op2,op0,window [(6090,6095)],window [(9016,9091)],op0,op0,op0,op3,op18,op0,window [(6060,6065)],window [(8950,9024)],op0,op0,op0,op10,op0,window [(6030,6035)],window [(8885,8958)],op0,op1,op0,op0,op3,op0,window [(5981,5986)],op1,quadratics [[5595313246609689432333668531077,11187820887540755555109167677197]],window [(8780,8851)],op0,op1,op0,op0,op0,op0,op0,op0,op1,op12,op0,window [(5972,5977)],window [(8759,8830)],op0,op0,op0,op0,op0,op1,op160,op2,op161,op0,window [(5869,5874)],window [(8541,8608)],op0,op1,op0,op0,op0,op1,op162,op0,window [(5807,5811)],window [(8409,8474)],op0,op0,op0,op0,op37,op3,op0,window [(5712,5716)],window [(8212,8274)],op0,op1,op0,op0,op0,op1,op5,op0,window [(5704,5708)],window [(8195,8256)],op0,op0,op0,op0,op2,op0,window [(5679,5683)],window [(8144,8204)],op0,op0,op3,op163,op0,window [(5654,5659)],op1,op1,op6,window [(8093,8153)],op0,op1,quadratics [[213963399283489154564795939096226892,427847503916267366599046349217688854]],op0,op23,op164,op2,op69,op0,window [(5521,5525)],window [(7823,7879)],op0,op0,op1,op0,op1,op16,op0,window [(5499,5502)],op1,window [(7778,7833)],op0,op5,op0,window [(5469,5473)],window [(7718,7773)],op0,op1,op0,op0,op0,op2,op0,window [(5447,5451)],window [(7675,7728)],op0,op0,op1,op0,op1,op165,op133,op40,op14,op4,op124,op0,window [(5268,5271)],window [(7323,7372)],op0,op166,op167,op0,window [(5210,5213)],window [(7212,7259)],op0,op1,op0,op0,op0,op1,op6,op0,op168,op2]
def states159 : List Cell := [cell 275 5907 5910 4 4 4 [65],cell 275 5914 5918 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block159 : Covers states158 states159 :=
  Covers.ofReplay (code := steps159) (by rfl)

private def steps160 : List Step := [op0,window [(5129,5132)],window [(7059,7104)],op0,op1,op11,op4,op0,window [(5099,5102)],op1,quadratics [[5652095757073183078442102322262,11300867403860816404185332906514]],op1,window [(7002,7046)],op0,op0,op0,op0,op1,op3,op169,op0,window [(5076,5079)],op1,window [(6958,7002)],op0,op1,op0,op1,op0,op0,op1,op3,op90,op170,op2,op29,op0,window [(4931,4934)],window [(6689,6729)],op0,op1,quadratics [[197764367806375784016235866557314881,395440065293936399005999309058592283]],op0,op1,.composite .r 37,op0,op2,op0,window [(4894,4897)],window [(6621,6661)],op0,op171,op0,window [(4884,4886)],window [(6602,6641)],op0,op0,op1,op6,op0,op172,op5,op0,window [(4833,4836)],window [(6510,6548)],op0,op0,op1,op173,op0,window [(4818,4821)],window [(6483,6521)],op0,op0,op1,op6,op2,op0,window [(4789,4791)],op1,quadratics [[5813843832986228365429974047326,11624047187811617909160690080715]],window [(6430,6467)],op0,op4,op174,op25,op0,window [(4718,4721)],op1,op6,window [(6303,6339)],op0,op3,op175,op176,op0,window [(4655,4657)],op1,op6,window [(6191,6225)],op0,op0,op2,op3,op0,window [(4591,4593)],window [(6078,6110)],op0,op1,op0,op0,op177,op0,window [(4587,4589)],window [(6070,6103)],op0,op1,op0,op0,op0,op1,op5,op0,window [(4562,4564)],window [(6027,6059)],op0,op0,op2,op0,window [(4549,4551)],window [(6005,6037)],op0,op1,op0,op178,op4,op31,op0,window [(4505,4507)],op1,op6,window [(5929,5960)],op2,op0,window [(4490,4492)],window [(5902,5933)],op0,op56,op0,window [(4482,4484)],window [(5888,5919)],op0,op179,op3,op2,op3,op180,op181,op0,window [(4389,4390)],window [(5728,5757)],op0,op0,op3,op0,window [(4339,4341)],window [(5645,5673)],op0,op0,op0,op0,op0,op1,op6,op0,op5,op8,op0,window [(4325,4327)],op1,op6,window [(5621,5649)],op0,op74,op0,window [(4315,4317)],window [(5604,5632)],op2,op0,window [(4305,4307)],window [(5587,5614)],op4]
def states160 : List Cell := [cell 275 6658 6662 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block160 : Covers states159 states160 :=
  Covers.ofReplay (code := steps160) (by rfl)

private def steps161 : List Step := [op3,op188,op2,op0,window [(4265,4267)],window [(5520,5547)],op134,op3,op12,op0,window [(4236,4238)],window [(5472,5498)],op0,op0,op3,op0,window [(4221,4222)],window [(5446,5472)],op189,op3,op0,window [(4193,4194)],window [(5399,5425)],op0,op0,op190,op7,op191,op0,window [(4157,4158)],window [(5340,5364)],op0,op0,op192,op0,window [(4127,4129)],window [(5291,5316)],op0,op13,op2,op3,op0,window [(4088,4089)],window [(5226,5250)],op0,op0,op2,op0,window [(4085,4086)],window [(5222,5245)],op0,op0,op3,op0,window [(4079,4081)],window [(5213,5236)],op0,op193,op0,window [(4077,4078)],window [(5208,5232)],op52,op194,op5,op0,window [(4020,4021)],op1,op6,window [(5116,5139)],op0,op50,op3,op0,window [(3999,4001)],op1,op6,window [(5083,5105)],op0,op0,op0,op2,op4,op3,op0,window [(3984,3985)],window [(5058,5080)],op0,op5,op195,op0,window [(3974,3975)],window [(5042,5064)],op3,op0,window [(3961,3963)],window [(5022,5043)],op0,op135,op12,op3,op0,window [(3932,3933)],window [(4975,4996)],op0,op196,op0,window [(3930,3931)],window [(4971,4992)],op0,op197,op83,op2,op7,op0,window [(3890,3891)],window [(4907,4928)],op0,op1,op6,op125,op0,window [(3883,3884)],window [(4896,4916)],op0,op5,op18,op0,window [(3867,3868)],window [(4870,4891)],op0,op1,op0,op0,op1,op6,op198,op0,window [(3860,3861)],window [(4860,4880)],op0,op1,op0,op0,op182,op3,op0,window [(3829,3830)],window [(4811,4831)],op0,op1,op6,op2,op0,window [(3827,3828)],window [(4807,4827)],op0,op199,op5,op2,op136,op0,window [(3797,3798)],window [(4760,4780)],op200,op0,window [(3789,3790)],window [(4747,4766)],op0,op0,op201,op8,op0,window [(3770,3771)],window [(4718,4737)],op0,op0,op202,op0,window [(3764,3765)],window [(4708,4727)],op0,op0,op203,op0,window [(3758,3759)],window [(4699,4718)],op0,op137,op3,op10,op0,window [(4652,4671)]]
def states161 : List Cell := [cell 275 7539 9315 6 4 4 [65],cell 275 7558 7562 4 4 4 [65],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block161 : Covers states160 states161 :=
  Covers.ofReplay (code := steps161) (by rfl)

private def steps162 : List Step := [op0,op204,op0,window [(4637,4656)],op0,op2,op0,window [(4616,4635)],op41,op205,op3,op0,window [(4576,4593)],op82,op206,op2,op3,op26,op207,op0,window [(4517,4534)],op0,op1,quadratics [[240545325139485827504696302220952325,480930960972641850458637628684051739]],op2,op138,op0,window [(4492,4510)],op0,op208,op2,op0,window [(4458,4475)],op0,op7,op0,window [(4453,4470)],op0,op0,op3,op2,op4,op3,op0,window [(4430,4446)],op209,op2,op210,op211,op212,op0,window [(4356,4372)],op3,op0,window [(4342,4358)],op0,op2,op0,window [(4339,4355)],op0,op33,op4,op3,op0,window [(4321,4337)],op0,op5,op0,window [(4318,4334)],op0,op213,op3,op0,window [(4287,4302)],op0,op0,op5,op214,op0,window [(4278,4293)],op0,op0,op4,op183,op3,op0,window [(4241,4256)],op0,op24,op78,op0,window [(4232,4247)],op0,op215,op3,op2,op4,op223,op2,window [(4155,4191)],op0,op0,op1,op6,op3,op224,.prime .p [3,11,5,3],op44,op5,op8,window [(410,425)],op0,op1,op0,op1,op2,op14,window [(355,366)],op9,op4,window [(331,340)],op0,op1,quadratics [[391660825644671676337917,779793177741170959354559]],op0,op1,op3,op19,op3,window [(281,287)],op0,op1,quadratics [[420286125420292050416536,836116922959946005390307]],op0,op1,op6,op2,op3,op34,window [(265,270)],op0,op1,op6,op32,window [(247,251)],op2,window [(232,236)],op0,op1,op6,op3,op108,op130,op8,op2,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2]
def states162 : List Cell := [cell 303 766 770 4 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block162 : Covers states161 states162 :=
  Covers.ofReplay (code := steps162) (by rfl)

private def steps163 : List Step := [op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op13,op24,op18,op2,op16,op5,op2,op52,op2,op60,op50,op61,op3,op53,op3,op2,op3,op10,op63,op2,op0,op1,window [(39095,39095)],window [(41315,41320)],op3,op2,op0,op1,window [(29639,29639)],window [(30880,30883)],op64,op0,op1,window [(25565,25565)],window [(26473,26476)],op2,op3,op0,op1,window [(15946,15946)],window [(16280,16281)],op1,op0,window [(53040,53040)],window [(54726,54732)],op0,op0,window [(56931,56940)],window [(58878,58895)],op2,op0,op1,window [(15320,15320)],window [(15627,15628)],op1,op0,window [(46694,46694)],window [(47996,48001)],op0,window [(49669,49676)],op1,quadratics [[110897485579066167734506282295922969626025,221788273236674586850491194507873567729232]],window [(51145,51157)],op1,op0,op6,op65,op0,op1,window [(14212,14212)],window [(14473,14474)],op1,op0,window [(37727,37727)],window [(38573,38576)],op0,window [(39628,39632)],window [(40561,40569)],op2,op0,op1,window [(10510,10510)],window [(10646,10647)],op1,op0,window [(19499,19499)],window [(19722,19723)],op0,window [(19973,19974)],window [(20207,20209)],op56,op0,op1,window [(10003,10003)],window [(10125,10125)],op1,op0,window [(17822,17822)],window [(18009,18009)],op0,window [(18213,18214)],window [(18408,18410)],op47,op0,op1,window [(9133,9133)],window [(9232,9233)],op1,op0,window [(15236,15236)],window [(15372,15372)],op0,window [(15516,15516)],window [(15657,15658)],op13,op2,op27,op0,window [(7415,7478)],op1,op1,op1,window [(10989,11060)],op0,op0,op0,window [(11127,11200)],op0,op14,op66,op0,window [(6747,6798)],op1,op1,op1,op1,op1,window [(9584,9638)],op0,op0]
def states163 : List Cell := [cell 303 1907 19239 6 5 4 [65],cell 303 1907 19259 6 5 4 [65],cell 303 1907 19263 6 5 4 [65],cell 303 1907 1910 6 6 4 [65],cell 303 1934 1938 4 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block163 : Covers states162 states163 :=
  Covers.ofReplay (code := steps163) (by rfl)

private def steps164 : List Step := [op0,op0,op0,window [(9686,9742)],op0,op0,op0,op2,op0,window [(6122,6162)],op1,op1,op1,op1,window [(8369,8410)],op0,quadratics [[5810483241975425069081099416255497,11618884122265859036085115290026909]],op0,op129,window [(8445,8487)],op0,op0,op7,op0,window [(5967,6005)],op1,op1,op1,window [(8082,8120)],op0,op0,op0,window [(8152,8191)],op0,op0,op11,op0,window [(5750,5785)],op1,op1,window [(7690,7725)],op0,op0,window [(7752,7788)],op0,op67,op5,op0,window [(5310,5339)],op1,op1,window [(6922,7000)],op39,op1,op1,op1,op0,op1,op0,op71,op0,window [(5144,5171)],op1,op1,op6,window [(6644,6715)],op1,op1,op0,op6,op1,op0,.composite .r 37,op1,op0,op2,op0,window [(4848,4871)],op1,op1,op6,window [(6157,6217)],op1,op0,op1,op0,op1,op0,op1,op0,op4,op0,window [(4758,4780)],op1,window [(6013,6070)],op1,op1,op0,op1,op0,op3,op0,window [(4630,4651)],op1,op6,window [(5810,5863)],op1,op0,op1,op1,op0,op6,op1,op0,op1,op0,op17,op3,op24,op0,window [(4362,4380)],op1,window [(5394,5439)],op1,op1,op1,op0,op10,op3,op0,window [(4099,4114)],op1,quadratics [[84699196248223584955556128046,169336432600566796943020956259]],window [(4997,5035)],op1,op0,op1,op0,op12,op3,op0,window [(3926,3939)],op1,window [(4742,4776)],op1,op0,op1,op18,op0,window [(3899,3912)],op1,op1,window [(4703,4736)],op1,op0,quadratics [[2680427068841563887456116233591574,5359145044974632331367788189723801]],op1,op1,op0,op6,op73,op2,op3,op2,op7,op0,window [(3501,3512)],op1,window [(4137,4161)],op1,op0,op4,op0,window [(3442,3452)],window [(4054,4077)],op1,op0,op20,op21,op8,op0,window [(3261,3269)],window [(3805,3826)],op1,op0,op75,op0,window [(3211,3220)],op1,window [(3738,3758)],op1,op0]
def states164 : List Cell := [cell 303 2302 2306 4 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block164 : Covers states163 states164 :=
  Covers.ofReplay (code := steps164) (by rfl)

private def steps165 : List Step := [op3,op0,window [(3046,3053)],window [(3516,3533)],op1,op0,op76,op0,window [(3032,3039)],op1,window [(3498,3514)],op1,op0,op16,op0,window [(2965,2972)],op1,window [(3409,3424)],op1,op0,op19,op0,window [(2915,2921)],window [(3342,3357)],op1,op0,op7,op41,op0,window [(2820,2826)],window [(3219,3232)],op1,op0,op46,op80,op2,op0,window [(2684,2689)],window [(3042,3054)],op27,op0,window [(2664,2669)],window [(3017,3029)],op1,op0,op6,op0,op6,op4,op3,op5,op85,op10,op86,op3,op2,op0,window [(2409,2413)],op1,op107,window [(2694,2703)],op4,op0,window [(2395,2399)],window [(2677,2685)],op1,op0,quadratics [[1844182018714659179942108357284376,3686298883994217055833083036914202]],op1,op0,op3,op0,window [(2375,2378)],window [(2651,2659)],op1,op0,op5,op2,op3,op0,window [(2335,2338)],window [(2602,2610)],op1,op0,op2,op77,op3,op0,window [(2279,2282)],op1,window [(2533,2540)],op5,op0,window [(2273,2276)],op1,quadratics [[65549875224159942588104465888,131013311059046391661480828643]],window [(2525,2533)],op87,op41,op0,window [(2164,2166)],window [(2391,2398)],op72,op0,window [(2149,2151)],window [(2373,2379)],op16,op88,op0,window [(2115,2118)],window [(2332,2338)],op0,op1,op43,op89,op0,window [(2053,2055)],op1,quadratics [[69225398307123819069638529355,138349737644766571659904439361]],window [(2256,2262)],op2,op0,window [(2024,2026)],window [(2221,2227)],op3,op0,window [(2016,2018)],op1,window [(2212,2217)],op0,op1,op2,op4,op0,window [(2004,2006)],window [(2197,2203)],op68,op20,op0,window [(1992,1994)],window [(2183,2189)],op2,op0,window [(1977,1979)],op1,op6,window [(2165,2170)],op3,op74,op0,window [(1966,1968)],window [(2152,2157)],op81,op0,window [(1955,1957)],window [(2139,2144)],op12,op0,window [(1934,1936)],window [(2114,2118)],op3,op2,op3,op2,op4,op96,op97,op0,window [(1869,1871)],op1,op6,window [(2036,2041)],op0,op1,op6,op46,op98,op8,op0,window [(1823,1824)],op1,quadratics [[78521275484073623285586409102,156913474904673195998856354211]],window [(1981,1985)],op2,op0,window [(1814,1816)],window [(1971,1975)],op0,op1,op6,op1,op6]
def states165 : List Cell := [cell 303 3106 3110 4 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block165 : Covers states164 states165 :=
  Covers.ofReplay (code := steps165) (by rfl)

private def steps166 : List Step := [op4,op13,op0,window [(1801,1802)],op1,quadratics [[79868181409238602185076974249,159603470675503360974902742179]],window [(1955,1959)],op2,op0,window [(1790,1791)],window [(1943,1947)],op99,op2,op0,window [(1775,1776)],window [(1925,1928)],op92,op2,op7,op3,op2,op4,op3,op0,window [(1727,1728)],window [(1869,1872)],op0,op1,op6,op5,op100,op0,window [(1718,1719)],window [(1858,1861)],op0,op1,op6,op101,op0,window [(1707,1708)],window [(1845,1848)],op0,op1,op6,op18,op2,op3,op102,op2,op3,op47,window [(1701,1775)],op0,op0,op0,op104,op3,op22,window [(1725,1750)],op0,op0,op1,quadratics [[2556657102186719370442939871387080,5108928857715461813032606666110006]],op105,op222,.skip .q [3,7],op2,op14,window [(317,325)],op4,window [(298,305)],op39,op3,op19,op3,window [(256,261)],op2,op3,op34,window [(243,248)],op9,op32,window [(228,231)],op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op15,op2,op3,op58,op12,op3,op2,op11,op4,op3,op59,op2,op7,op45,op51,op57,op43,op0,op1,window [(27394,27394)],window [(28973,28978)],op13,op0,op1,window [(17844,17844)],window [(18483,18484)],op1,op0,window [(64642,64642)],window [(66876,66884)],op0,op0,window [(73881,73910)],op1,window [(76814,76855)],op24,op18,op0,op1,window [(12122,12122)],window [(12401,12402)],op1,op0,window [(23852,23852)],window [(24150,24151)],op6]
def states166 : List Cell := [cell 315 1467 48303 8 5 6 [65],cell 315 1467 1470 6 6 4 [65],cell 315 1478 1482 4 4 4 [65],cell18]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block166 : Covers states165 states166 :=
  Covers.ofReplay (code := steps166) (by rfl)

private def steps167 : List Step := [op0,op0,window [(24960,24963)],window [(25286,25291)],op2,op0,op1,window [(10692,10692)],window [(10905,10906)],op1,op0,window [(18883,18883)],window [(19069,19070)],op6,op0,op0,window [(19559,19561)],window [(19759,19762)],op1,op6,op0,op16,op5,op0,op1,window [(8690,8690)],window [(8826,8827)],op1,op0,window [(13424,13424)],window [(13517,13518)],op0,window [(13751,13752)],window [(13849,13851)],op2,op52,op0,op1,window [(7547,7547)],window [(7647,7647)],op1,window [(10878,10940)],op0,op0,op62,op0,op0,window [(11087,11151)],op0,op6,op0,op2,op0,window [(6844,6924)],op1,op1,op1,op1,op1,op1,window [(9475,9521)],op0,op0,op0,window [(9629,9678)],op0,op6,op0,op0,op0,op6,op1,op0,op60,op0,window [(6543,6616)],op1,op1,op1,op1,op1,op1,op1,op1,window [(8909,8950)],op0,op0,window [(9044,9087)],op0,op0,op50,op61,op3,op0,window [(4757,4792)],op1,op1,op1,window [(5896,5968)],op1,op0,op1,op53,op0,window [(4690,4723)],op1,op1,op1,op1,op6,window [(5792,5861)],op1,op1,op1,op0,op6,op1,op1,op0,op1,op0,op3,op0,window [(4382,4411)],op1,op1,window [(5330,5388)],op1,op0,op1,op1,op1,op0,op1,op0,op6,op1,op0,op2,op0,window [(4326,4354)],op1,op1,window [(5247,5303)],op1,op0,op1,op3,op0,window [(4219,4245)],op1,quadratics [[40508050914462384726628567471,80987311468368988649057004128]],op23,op1,op1,window [(5091,5143)],op1,op0,op1,op0,op1,op1,op10,op0,window [(4168,4194)],op1,window [(5017,5067)],op1,op0,op1,op63,op2,op0,window [(3653,3671)],op1,op6,window [(4289,4324)],op1,op0,quadratics [[1167887670401151387156754221998274,2334958826469038418430846378408840]],op1,op0,op3,op2,op0,window [(3547,3564)],op1,quadratics [[33332912702025861340370440683,66637648815738465483225061098]],op1,window [(4144,4176)],op1,op0]
def states167 : List Cell := [cell 315 1719 8307 8 5 4 [65],cell 315 1726 1730 4 4 4 [65],cell18]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block167 : Covers states166 states167 :=
  Covers.ofReplay (code := steps167) (by rfl)

private def steps168 : List Step := [op6,op64,op0,window [(3481,3497)],window [(4053,4084)],op1,op0,op2,op3,op0,window [(3216,3230)],op1,op1,window [(3699,3724)],op1,op0,op1,.composite .r 61,op2,op0,window [(3190,3203)],op9,window [(3665,3689)],op1,op0,op1,op65,op0,window [(3139,3152)],window [(3597,3621)],op1,op0,op2,op0,window [(2912,2923)],window [(3303,3322)],op1,op0,op1,op1,op0,op56,op0,window [(2872,2882)],window [(3251,3269)],op47,op0,window [(2795,2805)],op1,op1,window [(3153,3170)],op1,op0,op1,op0,op13,op2,op27,op0,window [(2610,2618)],op1,window [(2920,2934)],op1,op14,op66,op0,window [(2522,2529)],window [(2810,2823)],op2,op0,window [(2430,2436)],window [(2695,2707)],op1,op0,op6,op7,op0,window [(2405,2411)],op1,op6,window [(2665,2676)],op11,op0,window [(2369,2375)],op1,window [(2621,2632)],op1,op0,quadratics [[751039503923652682758185158998880,1501220022521485599562842686021107]],op67,op5,op0,window [(2290,2296)],op1,window [(2525,2535)],op71,op0,window [(2259,2264)],window [(2487,2497)],op2,op0,window [(2200,2205)],window [(2416,2425)],op1,op0,op4,op0,window [(2181,2186)],window [(2393,2402)],op3,op0,window [(2154,2158)],window [(2360,2369)],op17,op3,op24,op0,window [(2094,2098)],window [(2289,2296)],op1,op10,op3,op0,window [(2031,2035)],window [(2214,2221)],op12,op3,op0,window [(1988,1991)],window [(2163,2169)],op18,op0,window [(1981,1984)],window [(2154,2161)],op73,op2,op3,op2,op7,op0,window [(1873,1876)],op1,quadratics [[24746723990845224440172608209,49453853226659173108192212857]],window [(2027,2033)],op1,op0,op6,op4,op0,window [(1856,1859)],window [(2007,2012)],op20,op21,op8,op0,window [(1802,1804)],window [(1944,1949)],op1,op0,op6,op75,op0,window [(1787,1789)],window [(1926,1931)],op1,op0,op6,op3,op0,window [(1734,1737)],window [(1866,1870)],op76,op0,window [(1730,1732)],window [(1860,1865)],op1,op0,op16,op0,window [(1708,1710)],window [(1835,1839)],op19,op0,window [(1691,1693)],window [(1816,1820)],op7,op41,op0,window [(1659,1661)],window [(1778,1782)],op46,op80]
def states168 : List Cell := [cell 315 2426 2430 4 4 4 [65],cell18]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block168 : Covers states167 states168 :=
  Covers.ofReplay (code := steps168) (by rfl)

private def steps169 : List Step := [op2,op0,window [(1610,1612)],window [(1723,1727)],op1,op0,quadratics [[771808145187012213718786869106704,1542274015339461403568547312872987]],op27,op0,window [(1603,1605)],window [(1715,1719)],op4,op3,op5,op85,op10,op86,op3,op2,op0,window [(1507,1509)],window [(1606,1609)],op4,op0,window [(1502,1503)],window [(1599,1602)],op3,op0,window [(1494,1495)],window [(1590,1593)],op5,op2,op3,op0,window [(1478,1479)],window [(1572,1575)],op2,op77,op3,op0,window [(1455,1457)],window [(1547,1549)],op1,op0,op6,op5,op0,window [(1453,1454)],op1,quadratics [[31334731567839768620402403971,62604855444651765618407286503]],window [(1544,1547)],op87,op41,op0,window [(1407,1409)],op1,op6,window [(1493,1495)],op72,op0,window [(1401,1402)],window [(1486,1488)],op16,op88,op0,window [(1387,1388)],window [(1469,1472)],op1,op0,op6,op0,op6,op43,op89,window [(1411,1441)],op0,op0,op0,op0,op0,op1,quadratics [[980527838230802040490235332345273,1959014327735751467994026310031913]],op2,window [(1425,1427)],op0,op0,op1,op6,op48,op70,op14,op4,op3,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op5,op40,op33,op4,op3,op5,op0,op1,window [(70262,70262)],window [(87231,87302)],op1,op1,op1,op15,op2,op0,op1,window [(21439,21439)],window [(22736,22740)],op1,op0,window [(111022,111022)],window [(117022,117041)],op0,op0,op6,op0,op1,window [(157580,157580)],window [(157795,157796)],op1,window [(169947,169988)],window [(170198,170240)],op0,op0,op0]
def states169 : List Cell := [cell 327 1227 340479 10 8 4 [65],cell 327 1234 1238 4 4 4 [65],cell19]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block169 : Covers states168 states169 :=
  Covers.ofReplay (code := steps169) (by rfl)

private def steps170 : List Step := [op6,op0,op1,op3,op58,op12,op0,op1,window [(10757,10757)],window [(11056,11057)],op6,op1,op1,op0,window [(18077,18077)],window [(18229,18229)],op0,window [(18936,18939)],window [(19103,19107)],op3,op2,op11,op0,op1,window [(7577,7577)],quadratics [[56843569860328777067171097043,113664639317763230857760965457]],window [(7717,7717)],op1,window [(10601,10653)],op0,op0,op0,window [(10876,10932)],op0,op0,op62,op0,op4,op0,op1,window [(6844,6844)],window [(6956,6956)],op1,window [(9219,9259)],op0,window [(9423,9465)],op0,op0,op0,op0,op0,op3,op0,op1,window [(6250,6250)],window [(6341,6342)],op1,window [(8173,8204)],window [(8330,8363)],op0,op0,op6,op1,op0,op1,op6,op59,op0,op1,window [(6076,6076)],window [(6162,6162)],op1,window [(7879,7908)],op0,op0,op6,op0,window [(8023,8054)],op0,op6,op1,op2,op0,window [(5224,5285)],op1,op1,op1,op1,op1,window [(6503,6522)],op0,window [(6597,6618)],op0,op7,op0,window [(4996,5051)],op1,op1,op1,op1,window [(6153,6170)],op0,window [(6236,6255)],.composite .r 79,op0,op45,op0,window [(4693,4740)],op1,op1,op1,op1,window [(5700,5715)],op0,window [(5770,5786)],op0,op51,op57,op43,op0,window [(3751,3779)],op1,op1,op6,window [(4368,4416)],op1,op0,op1,op1,op0,op13,op0,window [(3495,3519)],op1,window [(4025,4064)],.composite .r 37,op1,op1,op0,op24,op18,op0,window [(3199,3218)],op9,op1,op1,window [(3637,3668)],op1,op0,quadratics [[573582161704162865562818975511603,1146691460951194263129750319929158]],op1,op0,op6,op2,op0,window [(3090,3107)],op107,window [(3497,3525)],op1,op16,op5,op0,window [(2897,2912)],op1,window [(3252,3276)],op1,op0,op6,op2,op52,op0,window [(2758,2771)],op1,window [(3077,3098)],op1,op0,op107,op2,op0,window [(2658,2670)],window [(2953,2972)],op1,op0,quadratics [[458179810861683373474356914887023,915894464555699217179115437647176]],op1,op1,op0,op60,op0,window [(2611,2623)],op1,op1]
def states170 : List Cell := [cell 327 1547 1550 6 4 4 [65],cell 327 1574 1578 4 4 4 [65],cell19]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block170 : Covers states169 states170 :=
  Covers.ofReplay (code := steps170) (by rfl)

private def steps171 : List Step := [window [(2896,2914)],op1,op50,op61,op3,op0,window [(2271,2279)],op1,window [(2483,2496)],op53,op0,window [(2255,2263)],window [(2465,2477)],op1,op3,op0,window [(2182,2189)],window [(2377,2388)],op1,op2,op0,window [(2168,2175)],window [(2360,2371)],op1,op0,op6,op3,op0,window [(2140,2147)],window [(2328,2339)],op1,op10,op0,window [(2127,2134)],op1,window [(2313,2323)],op63,op2,op0,window [(1984,1990)],window [(2145,2153)],op3,op2,op0,window [(1953,1958)],window [(2108,2116)],op1,op1,op64,op0,window [(1932,1937)],window [(2084,2092)],op1,op1,op2,op3,op0,window [(1848,1852)],window [(1986,1993)],op2,op0,window [(1839,1844)],window [(1976,1983)],op1,op65,op0,window [(1822,1826)],op1,window [(1957,1963)],op2,op0,window [(1743,1747)],op1,op6,window [(1866,1872)],op1,op0,op56,op0,window [(1729,1732)],window [(1849,1855)],op47,op0,window [(1701,1704)],window [(1817,1823)],op1,op0,op6,op13,op2,op27,op0,window [(1630,1633)],window [(1737,1742)],op14,op66,op0,window [(1596,1598)],window [(1698,1702)],op1,op0,op6,op2,op0,window [(1558,1561)],op1,window [(1655,1659)],op7,op0,window [(1548,1550)],op1,window [(1644,1648)],op11,op0,window [(1533,1535)],window [(1627,1631)],op1,op0,quadratics [[362774011050154543534725917262690,724879929999280263770414370894142]],op67,op5,op0,window [(1500,1502)],window [(1589,1593)],op71,op0,window [(1486,1488)],window [(1574,1578)],op2,op0,window [(1460,1462)],window [(1545,1549)],op1,op0,op6,op4,op0,window [(1452,1454)],op1,window [(1536,1539)],op3,op0,window [(1440,1442)],window [(1522,1526)],op23,op17,op3,op24,op0,window [(1413,1415)],window [(1492,1495)],op10,op3,window [(1384,1463)],op0,op0,op0,op0,op0,op0,op0,op0,op12,op3,window [(1364,1440)],op0,op0,op0,op0,op0,op0,op0,op1,op6,op0,op18,window [(1360,1437)],op0,op1,op0,op0,op0,op0,op0,op0,op73,op2,op3,op2,op7,window [(1309,1379)],op0]
def states171 : List Cell := [cell 327 2195 2643 4 4 4 [65],cell 327 2195 2723 4 4 4 [65],cell 327 2195 2735 4 4 4 [65],cell 327 2206 2210 4 4 4 [65],cell19]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block171 : Covers states170 states171 :=
  Covers.ofReplay (code := steps171) (by rfl)

private def steps172 : List Step := [op0,op0,op0,op4,window [(1300,1370)],op0,op1,op6,op0,op0,op0,op0,op1,op6,op0,op20,op21,op8,window [(1273,1340)],op0,op0,op0,op0,op0,op0,op75,window [(1266,1331)],op0,op0,op0,op0,op0,op0,op3,window [(1239,1302)],op0,op0,op0,op0,op1,op6,op0,op6,op0,op76,window [(1237,1299)],op0,op0,op0,op16,window [(1226,1287)],op0,op0,op19,window [(1217,1277)],op0,op1,quadratics [[15778858198007883234612608389,31518884097021080906191719013]],op7,op41,window [(1200,1259)],op0,op0,op46,op80,op2,window [(1215,1231)],op0,op27,window [(1219,1227)],.prime .p [13,3],.skip .q [13,3],op4,window [(268,273)],op0,op1,op3,op19,op3,window [(234,237)],op2,op3,op34,window [(223,226)],op0,op1,quadratics [[494012341094419287618497,981437852751042233716310]],op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op4,op54,op3,op55,op5,op42,op14,op4,op3,op0,op1,window [(15293,15293)],window [(16051,16054)],op1,op0,window [(33863,33863)],window [(34363,34364)],op0,window [(37819,37834)],window [(38443,38461)],op1,op1,op0,op6,op1,op0,op6,op5,op0,op1,window [(13984,13984)],window [(14610,14613)],op1,op0,window [(28047,28047)],window [(28389,28390)],op0,window [(30687,30697)],window [(31097,31108)],op40,op33,op4,op3,op5,op0,op1,window [(6309,6309)],window [(6421,6422)],op6,op1,op1,window [(8154,8183)],op0,op0,window [(8342,8373)],op0]
def states172 : List Cell := [cell 335 1203 16727 6 6 4 [65],cell 335 1203 16739 6 6 4 [65],cell 335 1214 1218 4 4 4 [65],cell31]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block172 : Covers states171 states172 :=
  Covers.ofReplay (code := steps172) (by rfl)

private def steps173 : List Step := [op0,op0,op15,op2,op0,window [(5238,5312)],op1,op1,op1,op1,window [(6449,6467)],op0,window [(6562,6581)],op0,op0,op0,op0,op3,op58,op12,op0,window [(4215,4260)],op1,op23,op1,op1,op1,window [(4966,5039)],op1,op0,op1,op1,op1,op1,op0,op6,op3,op2,op11,op0,window [(3619,3651)],op1,op1,op1,window [(4160,4209)],op1,op1,op0,op6,op4,op0,window [(3443,3471)],op1,op1,op1,op1,window [(3928,3972)],op1,op0,op3,op0,window [(3286,3311)],op1,op1,window [(3725,3764)],op1,op0,op1,op1,op59,op0,window [(3237,3262)],window [(3663,3700)],op1,op1,op2,op0,window [(2978,2998)],op62,window [(3335,3364)],op1,op1,op0,op7,op0,window [(2903,2921)],op1,window [(3240,3268)],op45,op0,window [(2798,2815)],op1,window [(3110,3135)],op23,op51,op57,op43,op0,window [(2433,2445)],op1,op1,window [(2666,2684)],op1,op1,op0,op13,op0,window [(2323,2334)],op1,op6,window [(2534,2550)],op1,op1,op0,op24,op18,op0,window [(2188,2197)],op68,window [(2375,2388)],op1,op2,op0,window [(2137,2145)],window [(2314,2326)],op16,op5,op0,window [(2043,2050)],window [(2204,2215)],op1,op1,op0,op6,op2,op52,op0,window [(1972,1979)],op1,op1,op6,window [(2123,2132)],op1,op0,op2,op0,window [(1921,1927)],window [(2063,2072)],op1,op0,quadratics [[258782164326755706674387928155629,517188373935739001901711059186823]],op60,op0,window [(1896,1902)],window [(2035,2044)],op1,op50,op61,op3,op0,window [(1710,1715)],window [(1822,1829)],op1,op0,op6,op53,op0,window [(1701,1706)],window [(1812,1818)],op3,op0,window [(1659,1663)],window [(1764,1770)],op2,op0,window [(1651,1655)],window [(1755,1761)],op3,op0,window [(1635,1639)],op1,window [(1737,1743)],op10,op0,window [(1627,1631)],op1,quadratics [[7798591811606912774532326280,15582821577313823001939483555]],window [(1728,1734)],op63,op2,op0,window [(1542,1546)]]
def states173 : List Cell := [cell 335 1707 3087 5 4 4 [65],cell 335 1707 1710 6 4 4 [65],cell 335 1714 1718 4 4 4 [65],cell31]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block173 : Covers states172 states173 :=
  Covers.ofReplay (code := steps173) (by rfl)

private def steps174 : List Step := [op1,window [(1633,1638)],op1,op0,op3,op2,op0,window [(1523,1526)],op23,window [(1611,1616)],op64,op0,window [(1511,1514)],op1,quadratics [[7900908830851229495086489716,15786151617961405804713383844]],window [(1597,1602)],op2,op3,op0,window [(1459,1461)],op1,quadratics [[8001291636721866029695493891,15986153517974436664848594457]],window [(1539,1543)],op1,op0,op6,op2,op0,window [(1453,1456)],op1,quadratics [[8008012118755684557016890847,15999512873797519199241735546]],window [(1533,1537)],op65,op0,window [(1443,1445)],window [(1521,1525)],op23,op2,window [(1393,1470)],op0,op0,op0,op0,op0,op0,op0,op0,op56,window [(1383,1459)],op0,op0,op0,op0,op0,op0,op0,op0,op1,op6,op0,op47,window [(1365,1439)],op0,op1,op0,op0,op0,op0,op0,op0,op1,op6,op0,op13,op2,op27,window [(1320,1388)],op0,op1,op0,op0,op0,op14,op66,window [(1297,1363)],op0,op0,op0,op0,op1,op6,op0,op2,window [(1272,1335)],op0,op0,op0,op0,op0,op0,op7,window [(1265,1328)],op0,op0,op0,op0,op0,op0,op11,window [(1255,1317)],op0,op0,op0,op0,op67,op5,window [(1233,1292)],op0,op0,op0,op71,window [(1223,1282)],op0,op2,window [(1206,1263)],op0,op0,op4,window [(1200,1256)],op0,op0,op3,window [(1192,1247)],op0,op0,op17,op3,op24,window [(1173,1227)],op0,op0,op0,op10,op3,window [(1153,1205)],op0,op1,quadratics [[10051290871624799053110320317,20076474495546957760230606120]],op0,op0,op0,op12,op3,window [(1139,1190)],op0,op0,op0,op0,op0,op18,window [(1137,1187)],op0,op0,op0,op0,op0,op1,op6,op73,op2,op3,op2,op7,window [(1100,1147)],op0,op0,op0,op4,window [(1105,1141)],op0,op0,op20,op21,op84,op95,op3,op19,op3,window [(223,226)],op0,op1,quadratics [[482809809172833176718930,959182155979899277442947]]]
def states174 : List Cell := [cell 347 386 390 4 4 4 [65,66],cell20]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block174 : Covers states173 states174 :=
  Covers.ofReplay (code := steps174) (by rfl)

private def steps175 : List Step := [op2,op3,op34,window [(213,216)],op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op37,op31,op2,op49,op2,op0,op1,window [(41294,41294)],window [(49504,49543)],op1,op1,op1,op1,op4,op54,op0,op1,window [(15784,15784)],window [(16808,16812)],op1,op0,window [(33397,33397)],window [(33834,33835)],op0,window [(38340,38362)],window [(38916,38941)],op1,op0,op1,op1,op3,op55,op0,op1,window [(8647,8647)],quadratics [[40106332779595759613389852793,80198754259893469426416008399]],window [(8929,8930)],op1,quadratics [[11697275356934895554638369892202030,23390621498107558355932329709297425]],op1,window [(12161,12218)],window [(12727,12792)],op0,op0,op0,op0,op1,op5,op0,op1,window [(5589,5589)],window [(5698,5698)],op1,window [(6873,6891)],window [(7038,7058)],op0,op6,op1,op0,op0,op6,op1,op42,op0,op1,window [(5023,5023)],window [(5108,5109)],op1,window [(6036,6050)],op0,window [(6160,6175)],op0,op0,op14,op4,op3,op0,window [(3712,3755)],.composite .r 61,op1,op1,op1,window [(4237,4301)],op1,op0,op1,op1,op1,op1,op1,op0,op5,op0,window [(3629,3670)],op1,op1,window [(4130,4190)],op1,op1,op40,op33,op4,op3,op5,op0,window [(2758,2779)],op1,window [(3038,3068)],op1,op0,op1,op1,op0,op15,op2,op0,window [(2532,2549)],op1,op1,op6,window [(2766,2789)],op1,op0,op1,op0,op6,op3,op58,op12,op0,window [(2266,2279)],op1,window [(2451,2469)],op3,op2,op11,op0,window [(2082,2092)],op1,op1,window [(2237,2251)],op1,op1,op0]
def states175 : List Cell := [cell 347 1295 4503 8 6 4 [65],cell 347 1306 1310 4 4 4 [65],cell20]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block175 : Covers states174 states175 :=
  Covers.ofReplay (code := steps175) (by rfl)

private def steps176 : List Step := [op6,op4,op0,window [(2022,2032)],op1,window [(2169,2182)],op1,op3,op0,window [(1967,1976)],op1,window [(2105,2117)],op1,op1,op59,op0,window [(1949,1958)],op1,quadratics [[5207086708577006205518549840,10406166622176038897441740831]],op1,window [(2085,2097)],op1,op0,op6,op1,op2,op0,window [(1852,1860)],window [(1974,1985)],op1,op7,op0,window [(1823,1830)],op1,quadratics [[5013660548729326012999159216,10019079465149255786586554078]],window [(1941,1951)],op1,op0,op6,op1,op0,op6,op45,op0,window [(1781,1787)],op1,window [(1893,1903)],op51,op57,op43,op0,window [(1626,1631)],op1,window [(1719,1726)],op1,op13,op0,window [(1576,1580)],op1,window [(1663,1670)],op24,op18,op0,window [(1512,1517)],window [(1593,1599)],op2,op0,window [(1488,1492)],window [(1566,1571)],op1,op16,op5,window [(1441,1519)],op0,op0,op0,op0,op0,op2,op52,window [(1406,1480)],op0,op1,op6,op0,op0,op0,op0,op0,op0,op0,op0,op2,window [(1380,1451)],op0,op1,op0,op0,op0,op0,op0,op0,op1,op6,op0,op60,window [(1367,1437)],op0,op1,quadratics [[4795119193851797883768692721,9579730457749440336134887449]],op0,op0,op0,op0,op0,op1,op6,op0,op50,op61,op3,window [(1267,1327)],op0,op0,op0,op0,op0,op0,op53,window [(1263,1322)],op0,op0,op0,op0,op0,op1,op6,op0,op0,op1,op6,op0,op3,window [(1239,1296)],op0,op0,op0,op2,window [(1235,1291)],op0,op0,op0,op1,op3,window [(1226,1281)],op0,op1,op6,op0,op10,window [(1221,1276)],op63,op2,window [(1173,1223)],op0,op0,op0,op3,op2,window [(1162,1211)],op0,op1,op0,op0,op64,window [(1154,1203)],op0,op0,op0,op2,op3,window [(1124,1170)],op0,op0,op0,op0,op2,window [(1121,1167)],op0,op0,op0,op0]
def states176 : List Cell := [cell 347 1767 2327 4 4 4 [65],cell 347 1774 1778 4 4 4 [65],cell20]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block176 : Covers states175 states176 :=
  Covers.ofReplay (code := steps176) (by rfl)

private def steps177 : List Step := [op0,op65,window [(1114,1160)],op0,op0,op0,op0,op2,window [(1084,1127)],op0,op0,op0,op56,window [(1079,1121)],op0,op0,op47,window [(1068,1109)],op0,op0,op13,op2,op27,window [(1039,1079)],op0,op0,op0,op14,op66,window [(1025,1063)],op0,op0,op0,op0,op1,op6,op2,window [(1009,1046)],op0,op1,quadratics [[6404461685403554321925257662,12789919034379636770301536706]],op0,op0,op0,op7,window [(1005,1042)],op0,op0,op0,op0,op11,window [(999,1035)],op0,op0,op0,op0,op1,op6,op0,op67,op5,window [(993,1020)],op0,op0,op0,op0,op1,op6,op0,op6,op0,op71,window [(999,1013)],op0,op0,op1,op6,op44,op19,op3,op2,op3,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op2,op4,op35,op2,op38,op10,op3,op12,op3,op21,op2,op4,op20,op2,op3,op2,op0,op1,window [(16723,16723)],window [(18138,18145)],op1,op0,window [(34983,34983)],window [(35415,35416)],op0,window [(41805,41840)],window [(42424,42462)],op1,op1,op1,op1,op0,op37,op0,op1,window [(12791,12791)],quadratics [[63931432205590895701926002197,127847872319804941557623600627]],window [(13588,13592)],op1,op0,window [(21292,21292)],window [(21451,21451)],op0,window [(23595,23606)],op1,window [(23791,23803)],op1,op31,op2,op0,op1,window [(6039,6039)],window [(6197,6198)],op1,window [(7442,7462)],op0,window [(7683,7705)],op0,op49,op0,op1,window [(5488,5488)],window [(5616,5616)],op1,window [(6623,6638)],op0,window [(6810,6827)],op112,op0,op0,op6,op1,op2,op0,op1,window [(4658,4658)],window [(4747,4747)],op1,window [(5451,5461)],window [(5573,5584)],op4]
def states177 : List Cell := [cell 359 1018 1022 4 4 4 [65],cell32]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block177 : Covers states176 states177 :=
  Covers.ofReplay (code := steps177) (by rfl)

private def steps178 : List Step := [op54,op0,window [(3940,4001)],op1,op1,op6,op1,op1,window [(4492,4499)],window [(4571,4579)],op3,op55,op0,window [(3266,3306)],op1,op1,window [(3637,3691)],op1,op0,quadratics [[260722819145662717037084017401513,521230697798057397871568254416605]],op1,op1,op1,op5,op0,window [(2707,2732)],op1,quadratics [[5163084428899956732209981819,10320451158543567647768604676]],op1,op1,op1,op1,window [(2957,2990)],op1,op1,op9,op62,op42,op0,window [(2567,2589)],op1,window [(2790,2819)],op1,op0,op1,op1,op14,op4,op3,op0,window [(2174,2189)],op1,window [(2332,2351)],op1,op0,op1,op0,op6,op5,op0,window [(2145,2160)],window [(2299,2318)],op40,op33,op4,op3,op5,op0,window [(1808,1817)],op1,window [(1916,1928)],op15,op2,op0,window [(1708,1715)],window [(1804,1814)],op1,op3,op58,op12,op0,window [(1582,1589)],window [(1665,1673)],op3,op2,op11,window [(1490,1570)],op0,op23,op0,op0,op0,op0,op1,op4,window [(1459,1536)],op0,op1,quadratics [[3187537369183411770450325947,6368529488032664080576528741]],op0,op0,op23,op3,window [(1430,1503)],op0,op1,op0,op0,op0,op0,op0,op59,window [(1421,1493)],op0,op1,op0,op0,op0,op0,op0,op0,op0,op2,window [(1369,1435)],op0,op0,op0,op0,op0,op1,op7,window [(1353,1417)],op0,op0,op0,op0,op45,window [(1329,1392)],op0,op0,op0,op51,op57,op43,window [(1241,1295)],op0,op0,op0,op13,window [(1212,1263)],op0,op1,op0,op24,op18,window [(1174,1222)],op0,op0,op0,op2,window [(1159,1206)],op0,op0,op0,op16,op5,window [(1131,1175)],op0,op0,op0,op0,op2,op52,window [(1109,1151)],op0,op0,op0,op1,op6,op2,window [(1092,1133)],op0,op0,op0,op0,op60,window [(1084,1125)],op0,op0,op0,op1,op6]
def states178 : List Cell := [cell 359 1547 2247 6 5 6 [65],cell 359 1574 1578 4 4 4 [65],cell32]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block178 : Covers states177 states178 :=
  Covers.ofReplay (code := steps178) (by rfl)

private def steps179 : List Step := [op0,op50,op61,op3,window [(1021,1056)],op0,op0,op53,window [(1017,1053)],op0,op1,op6,op0,op0,op3,window [(1002,1037)],op0,op0,op0,op0,op2,window [(999,1033)],op0,op0,op0,op0,op1,op6,op3,window [(993,1027)],op0,op0,op0,op0,op10,window [(991,1024)],op0,op1,quadratics [[3824891746417465100263375799,7638227929343050214682212654]],op0,op0,op0,op0,op63,op2,window [(958,990)],op0,op0,op0,op3,op2,window [(951,982)],op0,op0,op0,op0,op64,window [(946,977)],op0,op0,op0,op0,op1,op6,op0,op2,op3,window [(925,954)],op0,op0,op1,op6,op2,window [(923,952)],op0,op65,window [(919,948)],op0,op1,quadratics [[4312371605309076527427967837,8610696398257392949132558460]],op0,op2,window [(909,926)],op0,op0,op56,window [(913,922)],op0,.prime .p [3,5,11,3],op44,op2,op48,op44,op34,op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op0,op1,window [(22386,22386)],window [(26679,26707)],op1,op1,op1,op0,window [(52904,52904)],window [(53646,53648)],op0,op1,window [(85364,85364)],window [(85646,85646)],op1,window [(87314,87319)],op0,window [(87609,87614)],op2,op4,op35,op2,op38,op0,op1,window [(4339,4339)],window [(4460,4460)],op1,window [(4886,4892)],op0,window [(5039,5046)],op0,op6,op1,op10,op0,window [(3585,3664)],op1,op1,op1,op1,op1,window [(3951,3955)],window [(4046,4051)],op0,op3,op12,op0,window [(2872,2920)],op1,window [(3102,3160)],op1,op23,op1,op3,op21,op0,window [(2418,2450)],op1,op1,op1,window [(2579,2617)],op1,op0,quadratics [[109500215760381225934559810732436,218873155020767144819538882553663]],op1,op1,op0,op6,op2]
def states179 : List Cell := [cell 395 879 882 4 4 4 [65],cell 395 886 890 4 4 4 [65],cell33]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block179 : Covers states178 states179 :=
  Covers.ofReplay (code := steps179) (by rfl)

private def steps180 : List Step := [op0,window [(2248,2274)],op1,op1,window [(2386,2418)],op1,op107,op1,op0,op6,op1,op4,op20,op2,op3,op2,op0,window [(1778,1793)],op1,window [(1864,1881)],op1,op1,op1,op37,op0,window [(1722,1736)],op1,window [(1802,1818)],op1,op31,op2,window [(1497,1568)],op0,op23,op0,op0,op0,op1,op0,op1,op6,op0,op49,window [(1460,1528)],op0,op0,op23,op2,window [(1394,1455)],op0,op0,op0,op0,op0,op0,op1,op6,op0,op0,op1,op4,op54,window [(1322,1376)],op0,op0,op3,op55,window [(1236,1283)],op0,op1,op0,op1,op6,op5,window [(1146,1187)],op0,op1,op6,op0,op0,op0,op0,op1,op6,op0,op42,window [(1120,1159)],op0,op1,op0,op0,op0,op14,op4,op3,window [(1039,1071)],op0,op0,op0,op5,window [(1032,1064)],op0,op1,op0,op0,op1,op0,op1,op40,op33,op4,op3,op5,window [(947,973)],op0,op0,op0,op1,op6,op15,op2,window [(919,943)],op0,op1,quadratics [[1443166839540184236042210400,2881632810292959308614068963]],op0,op1,op6,op3,op58,op12,window [(881,904)],op0,op1,quadratics [[1489340582614469236590503511,2973621118335725216611402939]],op0,op1,op6,op0,op3,op2,op11,window [(852,873)],op0,op1,op6,op0,op0,op4,window [(841,862)],op23,op0,op0,op3,window [(832,852)],op23,op59,window [(829,849)],op0,op1,quadratics [[1588412675008354417216284573,3171091008605026030661622194]],op23,op2,window [(811,830)],op0,op1,quadratics [[1633792446726554348618276319,3261556139409523067236219300]],op0,op0,op0,op0,op1,op6,op0,op7,window [(805,824)],op0,op0,op0,op0,op1,op6,op0,op45,window [(796,815)],op0,op0,op51,op57,op43,window [(764,781)],op0]
def states180 : List Cell := [cell 395 1419 1547 4 4 4 [65],cell 395 1438 1442 4 4 4 [65],cell33]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block180 : Covers states179 states180 :=
  Covers.ofReplay (code := steps180) (by rfl)

private def steps181 : List Step := [op0,op13,window [(753,769)],op0,op0,op1,op6,op24,op18,window [(738,753)],op0,op1,op6,op0,op2,window [(741,747)],.prime .p [3,7,5,3,11],.skip .q [3,7,5,3,11],op32,op2,op3,op2,op4,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op2,op3,op2,op36,op5,op22,op3,op2,op4,op30,op8,op15,op0,op1,window [(10536,10536)],window [(11399,11404)],op1,quadratics [[4391786058852796346543893680454018,8782416485912031919362528855884919]],op1,window [(14356,14408)],op0,op0,op0,op0,window [(16008,16083)],op0,op0,op0,op0,op0,op2,op4,op35,op2,op38,op0,op1,window [(3562,3562)],window [(3643,3643)],op6,op1,window [(3915,3918)],window [(4012,4017)],op10,op0,window [(3038,3094)],op1,op1,op1,op1,window [(3291,3360)],op1,op1,op1,op1,op1,op3,op12,op0,window [(2510,2546)],op1,op1,window [(2680,2723)],op1,op1,op1,op1,op1,op3,op21,op0,window [(2156,2181)],op1,window [(2280,2310)],op1,op0,op1,op1,op1,op2,op0,window [(2019,2041)],op1,op1,window [(2128,2153)],op1,op4,op20,op2,op3,op2,op0,window [(1632,1645)],op1,window [(1703,1717)],op37,window [(1585,1664)],op0,op23,op0,op0,op31,op2,window [(1392,1452)],op0,op0,op0,op0,op0,op0,op1,op49,window [(1360,1418)],op0,op1,op0,op1,op0,op0,op1,op6,op2,window [(1303,1355)],op0,op0,op4,op54,window [(1239,1286)],op0,op1,op6,op0,op0,op1,op3,op55,window [(1164,1205)],op0,op0,op5,window [(1084,1119)],op0,op0,op42,window [(1061,1094)],op0,op1,quadratics [[1269166068559278954344258146,2534750295398096765141456345]],op0,op1,op14,op4,op3,window [(987,1016)],op0,op0,op0,op0]
def states181 : List Cell := [cell 399 1139 2027 6 4 4 [65],cell 399 1142 1146 4 4 4 [65],cell 422 426 430 4 4 4 [65]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block181 : Covers states180 states181 :=
  Covers.ofReplay (code := steps181) (by rfl)

private def steps182 : List Step := [op1,op5,window [(981,1009)],op0,op0,op0,op1,op6,op40,op33,op4,op3,op5,window [(904,927)],op0,op0,op0,op15,op2,window [(878,900)],op0,op0,op0,op3,op58,op12,window [(844,864)],op23,op0,op0,op0,op1,op3,op2,op11,window [(817,836)],op0,op0,op0,op0,op4,window [(807,826)],op0,op1,op6,op0,op0,op0,op3,window [(798,816)],op0,op0,op59,window [(795,813)],op0,op0,op2,window [(779,796)],op7,window [(773,790)],op0,op1,quadratics [[1582925241834016486233791048,3159723031468297340766288222]],op45,window [(766,782)],op0,op0,op51,op57,op43,window [(736,751)],op0,op0,op1,op6,op13,window [(725,740)],op0,op0,op1,op6,op24,.prime .p [3,5,7,3,13],op48,op44,op48,op84,op95,op3,op17,op11,op7,op4,op3,op5,op2,op3,op26,op29,op0,op1,window [(10801,10801)],window [(12355,12367)],op1,window [(13483,13512)],op0,window [(15996,16057)],op0,op0,op1,op6,op2,op3,op2,op0,op1,window [(3241,3241)],window [(3352,3352)],op1,window [(3446,3448)],window [(3572,3575)],op36,op0,op1,window [(2869,2869)],window [(2954,2954)],op1,window [(3029,3031)],window [(3124,3126)],op23,op5,op0,window [(2080,2120)],op1,op1,op1,op1,window [(2163,2207)],op1,op68,op1,op6,op0,op1,op22,op0,window [(1872,1904)],op1,op1,window [(1939,1973)],op1,op1,op1,op6,op3,op2,window [(1574,1643)],op0,op1,op0,op23,op0,op1,op0,op1,op4,window [(1498,1560)],op0,op1,op23,op0,op1,op0,op1,op0,op1,op30,window [(1399,1453)],op0,op1,op0,op0,op0,op0,op1,op0,op1,op0,op1,op6,op8,op15]
def states182 : List Cell := [cell 467 747 750 4 4 4 [65],cell 467 758 762 4 4 4 [65],cell 478 482 486 4 4 4 [65]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block182 : Covers states181 states182 :=
  Covers.ofReplay (code := steps182) (by rfl)

private def steps183 : List Step := [window [(1222,1262)],op2,op4,op35,op2,op38,window [(995,1021)],op0,op1,op0,op0,op0,op1,op10,window [(950,972)],op0,op1,op0,op1,op6,op0,op0,op1,op3,op12,window [(891,911)],op0,op1,op0,op1,op6,op0,op3,op21,window [(842,859)],op23,op0,op0,op1,op6,op2,window [(820,836)],op0,op1,op0,op1,op0,op0,op4,op20,op2,op3,op2,window [(748,761)],op0,op1,op6,op0,op1,op6,op37,window [(738,751)],op0,op1,op0,op1,op6,op31,op2,window [(693,704)],op49,window [(685,696)],op2,window [(670,680)],op0,op0,op4,op54,window [(653,663)],op0,op1,quadratics [[678997164960548035842945115,1354884419435006839302888337]],op0,op0,op1,op6,op3,op55,window [(631,640)],op0,op1,quadratics [[706851255396420557012269561,1410352505033466963028166116]],op5,window [(607,615)],op0,op42,window [(600,608)],op0,op1,op6,op14,op4,op3,window [(575,583)],op5,window [(573,581)],op44,.prime .p [3,5,13,3],.prime .p [11,3],op221,op84,op44,op5,op2,op0,window [(2150,2212)],op1,op68,op1,window [(2216,2283)],op1,op1,op1,op1,op3,op0,window [(1938,1987)],op1,op1,op1,op1,window [(1991,2044)],op1,op1,op1,op1,op1,op1,op26,op29,window [(1514,1575)],op23,op0,op0,op1,op0,op1,op0,op1,op2,op3,op2,window [(1141,1173)],op0,op1,op0,op1,op0,op1,op0,op1,op36,window [(1091,1120)],op0,op1,op0,op1,op6,op5,window [(953,975)],op0,op1,quadratics [[458583030170214839585904371,915725485608501219692705108]],op0,op1,op0,op1,op22,window [(907,926)],op0,op1,quadratics [[446423186300989112803189824,891373028970579567042994716]],op0,op1,op0,op1,op6,op3,op2,window [(831,846)],op23,op4]
def states183 : List Cell := [cell 539 707 710 4 4 4 [65],cell 539 718 722 4 4 4 [65],cell 542 546 550 4 4 4 [65]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block183 : Covers states182 states183 :=
  Covers.ofReplay (code := steps183) (by rfl)

private def steps184 : List Step := [window [(809,824)],op0,op1,quadratics [[427799234713467283923309880,854015981695754073039180175]],op0,op1,op0,op1,op0,op1,op30,window [(779,793)],op8,op15,window [(721,732)],op2,op4,op35,op2,op38,window [(636,644)],op10,window [(616,624)],op3,op12,window [(591,598)],op3,op21,window [(569,575)],op0,op1,quadratics [[480090822103818060009715326,957659275756549818078325191]],op0,op1,op6,op2,window [(559,565)],op9,op4,op20,op2,op3,op2,window [(525,530)],op37,window [(520,525)],op0,op1,op6,op31,op2,window [(497,501)],op0,op49,window [(493,497)],op108,op48,op70,op3,window [(1607,1677)],op0,op1,op23,op0,op1,op0,op1,op26,op29,window [(1304,1348)],op0,op1,op0,op1,op2,op3,op2,window [(1017,1042)],op0,op1,op0,op1,op36,window [(977,1000)],op0,op1,quadratics [[455839037816360389617352189,910281224885709647471990943]],op0,op1,op0,op1,op5,window [(865,882)],op0,op1,op22,window [(827,843)],op0,op1,quadratics [[417482183866896842302906617,833453575945540787387676998]],op0,op1,op3,op2,window [(763,776)],op0,op0,op1,op4,window [(745,757)],op0,op30,window [(720,731)],op8,op15,window [(669,679)],op0,op1,op6,op0,op1,op2,op4,op35,op2,op38,window [(595,602)],op0,op1,op10,window [(578,585)],op3,op12,window [(556,562)],op9,op3,op21,window [(537,542)],op0,op1,op2,window [(528,533)],op4,op20,op2,op3,op2,window [(497,501)],op0,op37,window [(492,497)],op31,op44,op26,op29,window [(1223,1261)],op2,op3,op2,window [(967,989)],op0,op1,quadratics [[449511020691508537306929793,897630366629391537733481540]],op0,op1,op0,op1,op6,op36,window [(931,951)],op0,op5,window [(829,844)],op0,op1,quadratics [[413456379906799036742380917,825420137694966114126451873]],op22,window [(794,808)],op3,op2,window [(735,746)],op0,op1,op6,op4,window [(718,728)],op0,op1,op30,window [(694,704)],op8,op15]
def states184 : List Cell := [cell 563 747 750 4 4 4 [65],cell 563 758 762 4 4 4 [65],cell 566 570 574 4 4 4 [65]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block184 : Covers states183 states184 :=
  Covers.ofReplay (code := steps184) (by rfl)

private def steps185 : List Step := [window [(647,656)],op0,op1,quadratics [[406668099714444797751443333,811456377852553723031182894]],op0,op1,op6,op2,op4,op35,op2,op38,window [(578,584)],op10,window [(562,568)],op3,op12,window [(541,546)],op0,op1,quadratics [[462002488598212703138892504,921452477391270488474917115]],op3,op21,window [(522,527)],op0,op1,op2,window [(514,519)],op4,op20,op2,op3,op2,window [(485,489)],op0,op37,window [(480,484)],.prime .p [3,7,17,3],.prime .p [5,3,13,7,3,5],.skip .q [5,3,13,7,3,5],op2,op3,op2,window [(849,865)],op0,op1,op0,op1,op0,op1,op36,window [(821,836)],op0,op1,quadratics [[403271690424653218977708080,805073374874665491307203503]],op0,op1,op0,op1,op6,op0,op1,op6,op5,window [(740,752)],op0,op1,op22,window [(712,723)],op0,op1,op3,op2,window [(664,673)],op0,op1,op6,op4,window [(650,659)],op0,op1,op0,op1,op6,op30,window [(631,639)],op0,op1,quadratics [[392415778783277790139978851,782971767287626024166855956]],op8,op15,window [(592,599)],op2,op4,op35,op2,op38,window [(533,538)],op10,window [(520,525)],op0,op1,op6,op3,op12,window [(502,506)],op3,op21,window [(486,490)],op0,op1,op6,op2,window [(478,482)],op4,op20,op2,op48,op44,op48,op70,op36,window [(697,707)],op5,window [(638,646)],op22,window [(617,624)],op3,op2,window [(581,587)],op4,window [(570,576)],op0,op1,op30,window [(555,561)],op9,op8,op15,window [(525,530)],op2,op4,op35,op2,op38,window [(478,482)],op10,window [(467,471)],op0,op1,quadratics [[472614636376661140512576285,942206151526909342702351505]],op3,op12,window [(452,456)],op3,op21,window [(439,442)],op0,op1,quadratics [[524924114683269645386400915,1046277317135654694366452888]],.prime .p [11,3,17,5,3,7],.skip .q [11,3,17,5,3,7],op5,window [(622,630)],op23,op22,window [(602,609)],op3,op2,window [(567,573)],op0,op1,op0,op1,op6,op4,window [(557,563)],op9,op30,window [(543,548)],op0,op1,op8,op15,window [(514,518)],op2,op4,op35,op2,op38,window [(469,473)],op10]
def states185 : List Cell := [cell 635 819 822 4 4 4 [65],cell 635 838 842 4 4 4 [65],cell 662 666 670 4 4 4 [65]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block185 : Covers states184 states185 :=
  Covers.ofReplay (code := steps185) (by rfl)

private def steps186 : List Step := [window [(458,462)],op3,op12,window [(444,447)],op3,op21,window [(435,435)],op108,op130,op22,window [(557,563)],op9,op3,op2,window [(528,533)],op4,window [(519,523)],op0,op1,op6,op30,window [(506,511)],op0,op1,op6,op8,op15,window [(481,485)],op2,op4,op35,op2,op38,window [(441,444)],op10,window [(432,435)],op0,op1,op6,op3,.prime .p [3,11,7,3],.skip .q [3,11,7,3],op3,op2,window [(513,518)],op4,window [(505,509)],op0,op1,op6,op30,window [(493,497)],op8,op15,window [(469,473)],op2,op4,op35,op2,op38,window [(431,434)],op0,op1,op6,op10,window [(422,425)],op44,op48,op70,op4,window [(480,484)],op30,window [(470,473)],op8,op15,window [(448,451)],op2,op4,op35,op2,op38,window [(413,416)],op84,op95,op30,window [(462,466)],op0,op1,quadratics [[446143440599884407335694014,889408536532489789037605557]],op8,op15,window [(441,444)],op2,op4,op35,op2,op38,window [(408,410)],op0,op1,op6,op1,op6,.prime .p [19,3,5],.skip .q [19,3,5],op8,op15,window [(432,435)],op0,op1,op2,op4,op35,op2,op222,.prime .p [3,13],.skip .q [3,13],op2,op4,op35,op48,op84]
def states186 : List Cell := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block186 : Covers states185 states186 :=
  Covers.ofReplay (code := steps186) (by rfl)

theorem through : Covers states0 states186 :=
  (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block1 block2) block3) (Covers.trans (Covers.trans block4 block5) block6)) (Covers.trans (Covers.trans (Covers.trans block7 block8) block9) (Covers.trans (Covers.trans block10 block11) block12))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block13 block14) block15) (Covers.trans (Covers.trans block16 block17) block18)) (Covers.trans (Covers.trans (Covers.trans block19 block20) block21) (Covers.trans (Covers.trans block22 block23) block24)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block25 block26) block27) (Covers.trans (Covers.trans block28 block29) block30)) (Covers.trans (Covers.trans (Covers.trans block31 block32) block33) (Covers.trans (Covers.trans block34 block35) block36))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block37 block38) block39) (Covers.trans (Covers.trans block40 block41) block42)) (Covers.trans (Covers.trans (Covers.trans block43 block44) block45) (Covers.trans block46 block47))))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block48 block49) block50) (Covers.trans (Covers.trans block51 block52) block53)) (Covers.trans (Covers.trans (Covers.trans block54 block55) block56) (Covers.trans (Covers.trans block57 block58) block59))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block60 block61) block62) (Covers.trans (Covers.trans block63 block64) block65)) (Covers.trans (Covers.trans (Covers.trans block66 block67) block68) (Covers.trans block69 block70)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block71 block72) block73) (Covers.trans (Covers.trans block74 block75) block76)) (Covers.trans (Covers.trans (Covers.trans block77 block78) block79) (Covers.trans (Covers.trans block80 block81) block82))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block83 block84) block85) (Covers.trans (Covers.trans block86 block87) block88)) (Covers.trans (Covers.trans (Covers.trans block89 block90) block91) (Covers.trans block92 block93)))))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block94 block95) block96) (Covers.trans (Covers.trans block97 block98) block99)) (Covers.trans (Covers.trans (Covers.trans block100 block101) block102) (Covers.trans (Covers.trans block103 block104) block105))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block106 block107) block108) (Covers.trans (Covers.trans block109 block110) block111)) (Covers.trans (Covers.trans (Covers.trans block112 block113) block114) (Covers.trans (Covers.trans block115 block116) block117)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block118 block119) block120) (Covers.trans (Covers.trans block121 block122) block123)) (Covers.trans (Covers.trans (Covers.trans block124 block125) block126) (Covers.trans (Covers.trans block127 block128) block129))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block130 block131) block132) (Covers.trans (Covers.trans block133 block134) block135)) (Covers.trans (Covers.trans (Covers.trans block136 block137) block138) (Covers.trans block139 block140))))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block141 block142) block143) (Covers.trans (Covers.trans block144 block145) block146)) (Covers.trans (Covers.trans (Covers.trans block147 block148) block149) (Covers.trans (Covers.trans block150 block151) block152))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block153 block154) block155) (Covers.trans (Covers.trans block156 block157) block158)) (Covers.trans (Covers.trans (Covers.trans block159 block160) block161) (Covers.trans block162 block163)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block164 block165) block166) (Covers.trans (Covers.trans block167 block168) block169)) (Covers.trans (Covers.trans (Covers.trans block170 block171) block172) (Covers.trans (Covers.trans block173 block174) block175))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block176 block177) block178) (Covers.trans (Covers.trans block179 block180) block181)) (Covers.trans (Covers.trans (Covers.trans block182 block183) block184) (Covers.trans block185 block186)))))))

theorem no_valid (x : Point) (v : x.Valid) : False :=
  Covers.excludes through v

end A224H2LiteralCertificate

theorem A224H2Link.fullH2 :
    ∀ p q r e f g k : Nat, p.Prime → q.Prime → r.Prime →
      3 ≤ p → p < q → q < r → p < 389 → 0 < e → 0 < f → 1 < g →
      ¬(f=1 ∧ g=1 ∨ e=1 ∧ g=1 ∨ e=1 ∧ f=1) → (2<e ∨ 2<f ∨ 2<g) →
      25 < k → k < 214 → ¬IsSquare k →
      let d := 8*(p+1)*(q+1)*(r+1)
      let s := (p*p^e+(if Even e then p+2 else 2*p+1)) *
        (q*q^f+(if Even f then q+2 else 2*q+1)) * (r*r^g+(if Even g then r+2 else 2*r+1))
      d^2*((p^e*q^f*r^g)^2-1) ≠ k*s*(s-d) :=
  A224H2Link.H2_of_noValid A224H2LiteralCertificate.no_valid

#print axioms A224H2Link.fullH2
