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

#print axioms A224H2Link.exists_valid
#print axioms A224H2Cover.Covers.excludes
