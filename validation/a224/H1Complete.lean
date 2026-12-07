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

private theorem correction_limits {p e : Nat} (hp : 1 ≤ p) :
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

private theorem scaled_correction {p e f : Nat} (hp : 1 ≤ p) (hef : e ≤ f) :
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

namespace A224H1Checkpoints

open A224H1Cover

def Witness (cells : List Cell) (x : Point) : Prop := ∃ s ∈ cells, s.Contains x

def Covers (before after : List Cell) : Prop :=
  ∀ {x : Point}, x.Valid → Witness before x → Witness after x

theorem Covers.trans {first middle last : List Cell} (h₁ : Covers first middle)
    (h₂ : Covers middle last) : Covers first last := fun v w => h₂ v (h₁ v w)

theorem Covers.ofReplay {code : List Step} {before after : List Cell}
    (h : replay code before = some after) : Covers before after :=
  fun v w => replay_preserves h v w

theorem Covers.excludes {before : List Cell} {x : Point} (h : Covers before [])
    (v : x.Valid) (w : Witness before x) : False := by
  obtain ⟨s, hs, _⟩ := h v w
  exact List.not_mem_nil hs

theorem Covers.excludesRoot {x : Point} (h : Covers [root] []) (v : x.Valid) : False :=
  h.excludes v ⟨root, List.mem_cons_self, root_contains v⟩

def tailRoot (lower : Nat) : Cell :=
  { root with box := root.box.set ⟨lower, false⟩ .p }

theorem tailRoot_contains {lower : Nat} {x : Point} (v : x.Valid) (h : lower ≤ x.p) :
    (tailRoot lower).Contains x := by
  obtain ⟨hb, hk⟩ := root_contains v
  exact ⟨hb.set (i := .p) ⟨h, fun impossible => by cases impossible⟩, hk⟩

theorem Covers.smallest_lt {lower : Nat} {x : Point} (h : Covers [tailRoot lower] [])
    (v : x.Valid) : x.p < lower := by
  apply Nat.lt_of_not_ge
  intro hp
  exact Covers.excludes h v ⟨tailRoot lower, List.mem_cons_self, tailRoot_contains v hp⟩

end A224H1Checkpoints

namespace A224H1Link

open A224H1Cover A224BoxBounds A224CofactorCertificate A224LastPrimeWindow

/-- The equality negated in H1 of the three-prime reduction. -/
def Cleared (p q r e f k : Nat) : Prop :=
  let d := 8*(p+1)*(q+1)*(r+1)
  let s := (p*p^e+(if Even e then p+2 else 2*p+1)) *
    (q*q^f+(if Even f then q+2 else 2*q+1)) *
    (r*r+(if Even (1 : Nat) then r+2 else 2*r+1))
  d^2*((p^e*q^f*r)^2-1) = k*s*(s-d)

private theorem correction_even (p e : Nat) :
    correction p e = if Even e then p+2 else 2*p+1 := by
  by_cases h : Even e
  · simp [correction, Nat.even_iff.mp h, h]
  · have hm : e%2 ≠ 0 := fun hz => h (Nat.even_iff.mpr hz)
    simp only [correction, if_neg h, if_neg hm]

private theorem integral_count {p : Nat} (hp : p%2 = 1) (e : Nat) :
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

private theorem count_at_least_two {p e a : Nat} (hp : 3 ≤ p) (he : 2 ≤ e)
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

private theorem residue_of_divisor {n A k p : Nat} (hp : p.Prime) (hodd : p%2 = 1)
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

private theorem prime_has_no_proper_divisor {p : Nat} (hp : p.Prime) :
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

namespace A224H1LiteralCertificate

open A224BoxBounds A224H1Cover A224H1Checkpoints

private def interval (n : Nat) : Range := ⟨n/2,n%2 == 1⟩
private def cell (p q r e f : Nat) (ks : List Nat) : Cell :=
  ⟨⟨interval p,interval q,interval r,interval e,interval f⟩,ks⟩

private abbrev instruction0 : Step := .splitPrime .q [3]
private abbrev instruction1 : Step := .splitPrime .q []
private abbrev instruction2 : Step := .splitPrime .q [5,3]
private abbrev instruction3 : Step := .splitPrime .q [3,5]
private abbrev instruction4 : Step := .splitPrime .q [7,3]
private abbrev instruction5 : Step := .splitPrime .q [3,7]
private abbrev instruction6 : Step := .splitPrime .q [11,3]
private abbrev instruction7 : Step := .splitPrime .q [3,7,5,3]
private abbrev instruction8 : Step := .splitPrime .q [7,3,5]
private abbrev instruction9 : Step := .splitPrime .q [3,5,7,3]
private abbrev instruction10 : Step := .splitPrime .q [13,3]
private abbrev instruction11 : Step := .splitPrime .q [3,5,13,3]
private abbrev instruction12 : Step := .splitPrime .q [3,13]
private abbrev instruction13 : Step := .splitPrime .q [5,3,7]
private abbrev instruction14 : Step := .splitPrime .q [3,5,11,3]
private abbrev instruction15 : Step := .splitPrime .q [11,3,5]
private abbrev instruction16 : Step := .splitPrime .q [3,11]
private abbrev instruction17 : Step := .splitPrime .q [3,11,7,3]
private abbrev instruction18 : Step := .splitPrime .q [3,19]
private abbrev instruction19 : Step := .splitPrime .q [3,7,17,3]
private abbrev instruction20 : Step := .splitPrime .q [3,5,7,3,13]
private abbrev instruction21 : Step := .splitPrime .q [5,3,13,7,3,5]
private abbrev instruction22 : Step := .splitPrime .q [3,7,5,3,11]
private abbrev instruction23 : Step := .splitPrime .q [5,3,7,11,3,5]
private abbrev instruction24 : Step := .splitPrime .q [3,17]
private abbrev instruction25 : Step := .splitPrime .q [11,3,17,5,3,7]
private abbrev instruction26 : Step := .splitPrime .q [19,3,5]
private abbrev instruction27 : Step := .splitPrime .q [3,11,5,3]
private abbrev instruction28 : Step := .splitPrime .q [23,3]
private abbrev instruction29 : Step := .splitPrime .q [7,3,11,5,3]
private abbrev instruction30 : Step := .splitPrime .q [13,3,5]
private abbrev instruction31 : Step := .splitPrime .q [17,3,5]
private abbrev instruction32 : Step := .splitPrime .q [13,3,11]
private abbrev instruction33 : Step := .splitPrime .q [19,3]
private abbrev instruction34 : Step := .splitPrime .q [3,23,5,3]
private abbrev instruction35 : Step := .splitPrime .q [29,3]
private abbrev instruction36 : Step := .splitPrime .q [5,3,11]
private abbrev instruction37 : Step := .splitPrime .p []
private abbrev instruction38 : Step := .splitPrime .q [17,3,7]
private abbrev instruction39 : Step := .splitPrime .q [3,19,7,3]
private abbrev instruction40 : Step := .splitPrime .q [3,7,11,3]
private abbrev instruction41 : Step := .splitPrime .q [7,3,5,11,3]
private abbrev instruction42 : Step := .splitPrime .q [3,17,23,3,13,5,3,7]
private abbrev instruction43 : Step := .splitPrime .q [5,3,13]
private abbrev instruction44 : Step := .splitPrime .p [3]
private abbrev instruction45 : Step := .splitPrime .q [3,5,17,3]
private abbrev instruction46 : Step := .splitPrime .q [3,13,5,3]
private abbrev instruction47 : Step := .splitPrime .q [7,3,13]
private abbrev instruction48 : Step := .splitPrime .q [3,7,13,3]
private abbrev instruction49 : Step := .splitPrime .q [3,7,5,3,17]
private abbrev instruction50 : Step := .splitPrime .q [3,5,23,3,11]
private abbrev instruction51 : Step := .splitPrime .q [19,3,7]
private abbrev instruction52 : Step := .splitPrime .q [3,5,19,3]
private abbrev instruction53 : Step := .splitPrime .q [5,3,19,11,3,5]
private abbrev instruction54 : Step := .splitPrime .q [17,3,11,5,3]
private abbrev instruction55 : Step := .splitPrime .q [29,3,5,7,3,23]
private abbrev instruction56 : Step := .splitPrime .q [5,3,11,13,3,5]
private abbrev instruction57 : Step := .splitPrime .q [11,3,7]
private abbrev instruction58 : Step := .splitPrime .q [37,3]
private abbrev instruction59 : Step := .splitPrime .q [3,31]
private abbrev instruction60 : Step := .splitPrime .q [7,3,19,5,3,29,17,3,5]
private abbrev instruction61 : Step := .splitPrime .q [5,3,7,31,3,5]
private abbrev instruction62 : Step := .splitPrime .q [5,3,23]
private abbrev instruction63 : Step := .splitPrime .q [3,7,17,3,19]
private abbrev instruction64 : Step := .splitPrime .q [3,29,5,3,13,23,3,5]
private abbrev instruction65 : Step := .splitPrime .q [3,11,5,3,17,7,3,5,31,3]
private abbrev instruction66 : Step := .splitPrime .q [3,13,19,3]
private abbrev instruction67 : Step := .splitPrime .q [3,5,17,3,7]
private abbrev instruction68 : Step := .splitPrime .q [3,17,11,3,29]
private abbrev instruction69 : Step := .splitPrime .q [13,3,5,7,3,31,19,3]
private abbrev instruction70 : Step := .splitPrime .q [7,3,13,5,3]
private abbrev instruction71 : Step := .splitPrime .q [3,11,31,3,7,13,3,17,5,3,19,7,3,5,23,3]
private abbrev instruction72 : Step := .splitPrime .q [3,5,19,3,13,7,3,11]
private abbrev instruction73 : Step := .splitPrime .q [17,3,5,13,3,7]
private abbrev instruction74 : Step := .splitPrime .q [3,7,5,3,13]
private abbrev instruction75 : Step := .splitPrime .q [19,3,5,11,3]
private abbrev instruction76 : Step := .splitPrime .q [17,3,37,7,3]
private abbrev instruction77 : Step := .splitPrime .q [3,5,29,3,23]
private abbrev instruction78 : Step := .splitPrime .q [11,3,19]
private abbrev instruction79 : Step := .splitPrime .q [5,3,7,37,3,5]
private abbrev instruction80 : Step := .splitPrime .q [3,7,23,3]
private abbrev instruction81 : Step := .splitPrime .q [11,3,31,5,3,17,13,3,5]
private abbrev instruction82 : Step := .splitPrime .q [3,7,5,3,23,41,3,5,7,3,19]
private abbrev instruction83 : Step := .splitPrime .q [3,11,5,3,7]
private abbrev instruction84 : Step := .splitPrime .q [3,43,7,3]
private abbrev instruction85 : Step := .splitPrime .q [29,3,5,17,3]
private abbrev instruction86 : Step := .splitPrime .q [3,41,5,3,29,7,3,5]
private abbrev instruction87 : Step := .splitPrime .q [3,5,11,3,7,19,3]
private abbrev instruction88 : Step := .splitPrime .q [43,3,17,5,3,11]
private abbrev instruction89 : Step := .splitPrime .q [5,3,19,17,3,5,41,3]
private abbrev instruction90 : Step := .splitPrime .q [3,13,7,3,29,5,3]
private abbrev instruction91 : Step := .splitPrime .q [3,5,19,3,37,13,3,7,11,3]
private def cell0 : Cell := cell 274 266 270 4 4 [65]
private def cell1 : Cell := cell 46 42 46 4 4 [59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77]
private def cell2 : Cell := cell 14 14 18 4 4 [52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120]
private def cell3 : Cell := cell 278 278 282 4 4 [65]
private def cell4 : Cell := cell 26 26 30 4 4 [57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88]
private def cell5 : Cell := cell 146 146 150 4 4 [63,65,66,67]
private def cell6 : Cell := cell 10 10 14 4 4 [50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163]
private def cell7 : Cell := cell 158 150 154 4 4 [63,65,66,67]
private def cell8 : Cell := cell 314 306 310 4 4 [65]
private def cell9 : Cell := cell 11 5686 5690 12 4 [92]
private def cell10 : Cell := cell 22 18 22 4 4 [54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,103]
private def cell11 : Cell := cell 326 318 322 4 4 [65]
private def cell12 : Cell := cell 86 86 90 4 4 [62,63,65,66,67,68,69,70]
private def cell13 : Cell := cell 134 126 130 4 4 [63,65,66,67,68]
private def cell14 : Cell := cell 334 330 334 4 4 [65]
private def cell15 : Cell := cell 358 350 354 4 4 [65]
private def cell16 : Cell := cell 23 2554 2558 8 4 [76]
private def cell17 : Cell := cell 62 62 66 4 4 [61,62,63,65,66,67,68,69,70,71,72]
private def cell18 : Cell := cell 346 338 342 4 4 [65]
private def cell19 : Cell := cell 362 362 366 4 4 [65]
private def cell20 : Cell := cell 7 422 426 12 4 [112]
private def cell21 : Cell := cell 34 30 34 4 4 [58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84]
private def cell22 : Cell := cell 38 38 42 4 4 [59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79]
private def cell23 : Cell := cell 74 66 70 4 4 [61,62,63,65,66,67,68,69,70,71,72]
private def cell24 : Cell := cell 94 90 94 4 4 [62,63,65,66,67,68,69,70]
private def cell25 : Cell := cell 122 122 126 4 4 [63,65,66,67,68]
private def cell26 : Cell := cell 178 170 174 4 4 [63,65,66,67]
private def cell27 : Cell := cell 194 182 186 4 4 [63,65,66]
private def cell28 : Cell := cell 202 198 202 4 4 [63,65,66]
private def cell29 : Cell := cell 398 398 402 4 4 [65]

def states0 : List Cell := [root]

private def steps1 : List Step := [instruction37,instruction1,.split .e,.split .f,.reject,.split .f,.cofactors [(112,10048562)],.restrictLastPruned [(112,.interval 49 54)],.split .f,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(112,.interval 9 18)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(112,.interval 7 8)],.split .e,.split .f,.reject,.split .f,.reject,.split .f,.cofactors [(157,512436688234)],.split .f,.cofactors [(157,12803305252680)],.restrictLastPruned [(157,.interval 1047 1078)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.split .e,.cofactors [(157,66319903295)],.split .e,.cofactors [(157,596180352364)],.restrictLastPruned [(157,.interval 258 275)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(157,.interval 47 104)],.split .e,.reject,.split .e,.reject,.split .f,.reject,.split .e,.reject,.split .f,.reject,.split .e,.split .f,.reject,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(85,.interval 9 11),(94,.interval 17 29)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e]
def states1 : List Cell := [cell 7 15 18 7 4 [148],cell 7 15 18 8 4 [148],cell 7 22 18 4 4 [67,76,85,94,103,112,130,139,148],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block1 : Covers states0 states1 :=
  Covers.ofReplay (code := steps1) (by rfl)

private def steps2 : List Step := [.reject,.split .f,.reject,.split .e,.reject,.split .e,.reject,.split .f,.reject,.split .e,.reject,.split .e,.split .f,.cofactors [(148,220484041998346)],.split .f,.cofactors [(148,10799323299683859)],.restrictLastPruned [(148,.interval 1018 1028)],.split .f,.split .e,.cofactors [(148,1982746576433794)],.restrictLastPruned [(148,.interval 661 716)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.restrictLastPruned [(148,.interval 557 599)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(148,.interval 488 554)],.split .f,.reject,.split .e,.reject,.split .e,.reject,.split .e,.split .f,.reject,.split .f,.reject,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .e,instruction1,.split .f,.reject,.restrictLastPruned [(94,.interval 79 90)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(85,.interval 37 40)],.split .f,.reject,.reject,instruction2,.restrictLastPruned [(85,.interval 54 60)],.split .f,.reject,.reject,instruction1,.reject,instruction3,.reject,instruction0,.split .f,.reject,.restrictLastPruned [(85,.interval 390 395)],.reject,instruction1,.split .e,.reject,.split .e,.split .f,.reject,.split .f,.reject,.split .f,.reject,.split .f,.reject,.split .f,.reject,.split .f,.cofactors [(130,19932302101765414607)],.split .f]
def states2 : List Cell := [cell 7 23 26 9 17 [130],cell 7 23 26 9 18 [130],cell 7 23 26 10 4 [130],cell 7 26 26 6 4 [85,94,103,112,130],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block2 : Covers states1 states2 :=
  Covers.ofReplay (code := steps2) (by rfl)

private def steps3 : List Step := [.cofactors [(130,2411808316750275291027)],.split .f,.cofactors [(130,291828805063738219871168)],.split .f,.cofactors [(130,35311285383967160479361191)],.restrictLastPruned [(130,.interval 2159505 2159538)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(130,6907404055)],.restrictLastPruned [(130,.interval 94 119)],.split .e,.reject,.reject,.restrictLastPruned [(130,.interval 49 107)],.split .e,.reject,.split .e,.reject,.split .f,.reject,.split .e,.reject,.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.split .e,.reject,.restrictLastPruned [(112,.interval 19 24)],instruction0,.reject,.split .e,instruction2,.restrictLastPruned [(103,.interval 106 135)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction5,.reject,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(112,.interval 39 74)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(112,.interval 43 90)],.split .e,.reject,.split .e]
def states3 : List Cell := [cell 7 83 87 11 4 [112],cell 7 83 87 12 4 [112],cell 7 83 95 8 4 [112],cell 7 83 99 8 4 [112],cell 7 83 119 8 4 [112],cell 7 83 135 8 4 [112],cell 7 83 159 8 4 [112],cell 7 83 163 8 4 [112],cell 7 83 167 8 4 [112],cell 7 83 179 8 4 [112],cell 7 86 86 8 4 [112],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block3 : Covers states2 states3 :=
  Covers.ofReplay (code := steps3) (by rfl)

private def steps4 : List Step := [.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(112,.interval 45 100)],.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction4,.restrictLastPruned [(112,.interval 49 123)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(112,.interval 232 248)],.split .f,.reject,.reject,.restrictLastPruned [(112,.interval 61 66)],instruction3,.reject,instruction0,.split .e,.restrictLastPruned [(112,.interval 431 477)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(112,.interval 69 76)],instruction1,.reject,instruction5,.reject,instruction0,.split .e,.split .f,.reject,.split .f]
def states4 : List Cell := [cell 7 159 162 9 7 [112],cell 7 159 162 9 8 [112],cell 7 159 162 10 4 [112],cell 7 166 162 8 4 [112],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block4 : Covers states3 states4 :=
  Covers.ofReplay (code := steps4) (by rfl)

private def steps5 : List Step := [.cofactors [(112,12758131878339342)],.restrictLastPruned [(112,.interval 11674 11677)],.split .f,.reject,.reject,.restrictLastPruned [(112,.interval 81 92)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.split .e,.reject,.restrictLastPruned [(112,.interval 85 98)],.split .e,.reject,.reject,instruction8,.split .e,.reject,.restrictLastPruned [(112,.interval 91 106)],.split .e,.reject,.reject,.split .e,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(112,.interval 103 123)],.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(112,.interval 111 135)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction23,.reject,instruction0,.restrictLastPruned [(112,.interval 129 163)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction4,.restrictLastPruned [(112,.interval 133 170)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction27,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(112,.interval 153 204)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction5,.reject,instruction0,.restrictLastPruned [(112,.interval 165 226)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction10,.restrictLastPruned [(112,.interval 169 234)],.split .e,.reject,.reject,.split .e,.reject]
def states5 : List Cell := [cell 7 335 387 12 4 [112],cell 7 335 411 10 4 [112],cell 7 335 423 10 4 [112],cell 7 335 455 10 4 [112],cell 7 346 338 10 4 [112],cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block5 : Covers states4 states5 :=
  Covers.ofReplay (code := steps5) (by rfl)

private def steps6 : List Step := [.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.restrictLastPruned [(112,.interval 175 246)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(112,.interval 287 288)],.reject,instruction1,.reject,instruction22,.reject,.split .e,instruction20,.restrictLastPruned [(112,.interval 328 330)],instruction0,.reject,instruction1,.restrictLastPruned [(112,.interval 369 370)],instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.restrictLastPruned [(112,.interval 436 438)],instruction4,.restrictLastPruned [(112,.interval 454 456)],instruction2,.reject,instruction1,.restrictLastPruned [(112,.interval 493 495)],instruction3,.reject,instruction0,.restrictLastPruned [(112,.interval 520 523)],.split .f,.reject,.reject,instruction1,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(112,.interval 580 583)],instruction0,.reject,instruction1,.restrictLastPruned [(112,.interval 654 658)],instruction0,.reject,instruction25,.reject,instruction3,.restrictLastPruned [(112,.interval 749 754)],.split .f,.reject,.reject,instruction17,.restrictLastPruned [(112,.interval 781 785)],instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(112,.interval 872 877)],.split .f,.reject,.reject,instruction26,.reject,instruction5,.reject,instruction12,.restrictLastPruned [(112,.interval 1005 1011)],.split .f,.reject,.reject,instruction0,.restrictLastPruned [(112,.interval 1049 1056)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.restrictLastPruned [(112,.interval 1081 1088)],.split .f,.reject,.reject,instruction31,.reject,instruction0]
def states6 : List Cell := [cell 7 795 798 11 4 [112],cell 7 802 798 11 4 [112],cell20,cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block6 : Covers states5 states6 :=
  Covers.ofReplay (code := steps6) (by rfl)

private def steps7 : List Step := [.reject,instruction32,.reject,instruction7,.reject,instruction1,.restrictLastPruned [(112,.interval 1425 1436)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction9,.restrictLastPruned [(112,.interval 1449 1460)],.split .f,.reject,.reject,instruction1,.reject,instruction18,.reject,instruction0,.reject,instruction2,.reject,instruction15,.reject,instruction0,.restrictLastPruned [(112,.interval 1986 2004)],.split .f,.reject,.reject,instruction1,.restrictLastPruned [(112,.interval 2063 2083)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.restrictLastPruned [(112,.interval 2104 2124)],instruction29,.restrictLastPruned [(112,.interval 2189 2210)],instruction30,.restrictLastPruned [(112,.interval 2480 2506)],.split .f,.reject,.reject,instruction0,.restrictLastPruned [(112,.interval 2709 2740)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction38,.reject,instruction0,.restrictLastPruned [(112,.interval 3127 3166)],instruction2,.restrictLastPruned [(112,.interval 3291 3333)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction41,.restrictLastPruned [(112,.interval 3565 3614)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.restrictLastPruned [(112,.interval 4249 4316)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction42,.reject,instruction3,.split .f,.cofactors [(112,40459601780112910)],.restrictLastPruned [(112,.interval 6078 6078)],instruction39,.split .f,.cofactors [(112,42285415882881878)],.restrictLastPruned [(112,.interval 6931 6931)],instruction10,.reject,instruction2,.split .f,.cofactors [(112,47456676837024125)],.restrictLastPruned [(112,.interval 10821 10821)],instruction1,.reject,instruction3,.split .f,.cofactors [(112,50213318969827511)]]
def states7 : List Cell := [cell 7 1143 1146 11 6 [112],cell 7 1154 1146 11 4 [112],cell20,cell6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block7 : Covers states6 states7 :=
  Covers.ofReplay (code := steps7) (by rfl)

private def steps8 : List Step := [.restrictLastPruned [(112,.interval 14799 14800)],instruction40,.reject,instruction33,.split .f,.cofactors [(112,56085103459715977)],.restrictLastPruned [(112,.interval 50201 50225)],.split .f,.reject,.reject,instruction2,.split .f,.reject,.split .f,.cofactors [(112,20541375452470646932092)],.restrictLastPruned [(112,.interval 368714 368714)],.reject,.reject,instruction37,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(87,.interval 9 9),(92,.interval 13 13),(102,.interval 35 44)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(92,.interval 9 10),(102,.interval 12 24)],.split .f,.reject,.split .e,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(87,.interval 16 16),(97,.interval 144 186)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.split .f,.cofactors [(97,1767904440)],.restrictLastPruned [(97,.interval 23 23),(104,.interval 110 131)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(97,.interval 16 19),(104,.interval 38 67)],.split .f,.split .e,.reject,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 49 72)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.split .f,.cofactors [(92,3392734268),(97,3483708430)],.restrictLastPruned [(92,.interval 17 17),(97,.interval 32 32),(102,.interval 168 199)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(97,.interval 21 24),(102,.interval 43 69)]]
def states8 : List Cell := [cell 11 27 95 8 4 [102],cell 11 27 119 8 4 [102],cell 11 27 127 8 4 [102],cell 11 27 131 8 4 [102],cell 11 34 30 4 4 [77,79,82,87,92,97,102,104],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block8 : Covers states7 states8 :=
  Covers.ofReplay (code := steps8) (by rfl)

private def steps9 : List Step := [.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(87,.interval 32 31),(92,.interval 283 320)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(92,.interval 19 26)],instruction0,.restrictLastPruned [(87,.interval 21 43)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.reject,instruction1,.split .e,.reject,.restrictLastPruned [(92,.interval 31 61)],.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.split .e,.reject,.restrictLastPruned [(92,.interval 33 70)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject]
def states9 : List Cell := [cell 11 262 258 5 4 [82],cell 11 74 78 6 4 [79,82,87,92,97],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block9 : Covers states8 states9 :=
  Covers.ofReplay (code := steps9) (by rfl)

private def steps10 : List Step := [instruction4,.reject,instruction1,.reject,instruction27,.reject,instruction1,.reject,instruction3,.reject,instruction5,.reject,instruction0,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction22,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 99 106)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(92,.interval 40 40)],.split .f,.split .e,.reject,.split .e,.cofactors [(97,3659677044243327)],.split .e,.cofactors [(97,91486322198326996)],.restrictLastPruned [(97,.interval 3266 3303)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(97,200380814573200566)],.restrictLastPruned [(97,.interval 2687 2690)],.split .e,.restrictLastPruned [(97,.interval 1014 1056)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(97,.interval 929 991)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction4,.split .e,.restrictLastPruned [(92,.interval 223 249)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject]
def states10 : List Cell := [cell 11 95 483 7 6 [92],cell 11 95 98 8 4 [92],cell 11 106 98 6 4 [87,92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block10 : Covers states9 states10 :=
  Covers.ofReplay (code := steps10) (by rfl)

private def steps11 : List Step := [.reject,.restrictLastPruned [(92,.interval 49 51)],instruction2,.split .e,.split .f,.cofactors [(92,984577372880)],.restrictLastPruned [(92,.interval 473 475)],.restrictLastPruned [(92,.interval 55 58)],instruction1,.reject,instruction3,.reject,instruction0,.split .e,.reject,.restrictLastPruned [(92,.interval 69 75)],.split .e,.reject,.reject,instruction1,.split .e,.reject,.restrictLastPruned [(92,.interval 73 80)],.split .e,.split .f,.reject,.reject,.reject,instruction5,.reject,instruction0,.split .e,.reject,.restrictLastPruned [(92,.interval 81 90)],instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction1,.split .e,.reject,.restrictLastPruned [(92,.interval 103 118)],instruction0,.reject,instruction1,.reject,instruction0,.reject,.split .e,.reject,instruction23,.reject,instruction0,.reject,instruction4,.restrictLastPruned [(92,.interval 133 161)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction27,.restrictLastPruned [(92,.interval 141 173)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.reject,instruction5,.restrictLastPruned [(92,.interval 159 201)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction10,.reject,instruction2,.restrictLastPruned [(92,.interval 175 228)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction14,.restrictLastPruned [(92,.interval 183 242)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject]
def states11 : List Cell := [cell 11 363 459 8 4 [92],cell 11 363 483 8 4 [92],cell 11 382 366 8 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block11 : Covers states10 states11 :=
  Covers.ofReplay (code := steps11) (by rfl)

private def steps12 : List Step := [.split .e,.reject,.reject,.split .e,.split .f,.reject,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(92,.interval 199 272)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction22,.reject,instruction20,.split .e,.restrictLastPruned [(92,.interval 298 299)],.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 322 323)],.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 335 336)],.reject,instruction2,.reject,instruction1,.reject,instruction11,.split .e,.restrictLastPruned [(92,.interval 361 362)],.reject,instruction6,.split .e,.restrictLastPruned [(92,.interval 384 385)],.reject,instruction4,.split .e,.restrictLastPruned [(92,.interval 398 399)],.reject,instruction2,.split .e,.restrictLastPruned [(92,.interval 412 414)],.reject,instruction1,.reject,instruction3,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 447 449)],.split .f,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 458 460)],.reject,instruction19,.reject,instruction21,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 531 533)],.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 543 545)],.reject,instruction0,.reject,instruction25,.reject,instruction3,.reject,instruction17,.split .e,.restrictLastPruned [(92,.interval 627 630)],.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 663 665)],.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 670 673)],.reject,instruction2,.split .e,.restrictLastPruned [(92,.interval 685 688)],.reject,instruction26,.split .e,.restrictLastPruned [(92,.interval 708 711)]]
def states12 : List Cell := [cell 11 719 1419 9 4 [92],cell 11 719 722 10 4 [92],cell 11 734 722 8 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block12 : Covers states11 states12 :=
  Covers.ofReplay (code := steps12) (by rfl)

private def steps13 : List Step := [.split .f,.reject,.reject,.reject,instruction5,.reject,instruction12,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 790 793)],.reject,instruction2,.reject,instruction31,.split .e,.restrictLastPruned [(92,.interval 834 838)],.reject,instruction0,.reject,instruction32,.reject,instruction7,.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 985 990)],.reject,instruction9,.split .e,.restrictLastPruned [(92,.interval 996 1001)],.split .f,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 1054 1059)],.reject,instruction18,.reject,instruction0,.reject,instruction2,.reject,instruction15,.split .e,.restrictLastPruned [(92,.interval 1168 1174)],.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 1224 1230)],.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 1253 1259)],.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 1268 1274)],.reject,instruction29,.split .e,.restrictLastPruned [(92,.interval 1298 1305)],.reject,instruction30,.split .e,.restrictLastPruned [(92,.interval 1395 1403)],.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 1465 1473)],.split .f,.reject,.reject,.reject,instruction38,.split .e,.restrictLastPruned [(92,.interval 1502 1510)],.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(92,.interval 1620 1629)],.split .f,.reject,.reject,.reject,instruction41,.reject,instruction1,.reject,instruction42,.reject,instruction3,.split .e,.restrictLastPruned [(92,.interval 2092 2106)],.reject,instruction39,.split .e,.restrictLastPruned [(92,.interval 2184 2199)],.reject,instruction10,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 2582 2602)],.split .f,.reject,.reject,.split .f,.reject,.reject,.reject,instruction3,.reject]
def states13 : List Cell := [cell 11 1154 1146 8 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block13 : Covers states12 states13 :=
  Covers.ofReplay (code := steps13) (by rfl)

private def steps14 : List Step := [instruction40,.split .e,.restrictLastPruned [(92,.interval 2755 2778)],.split .f,.reject,.reject,.reject,instruction33,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(92,.interval 3340 3371)],.split .f,.reject,.reject,.reject,instruction3,.reject,instruction12,.reject,instruction0,.reject,instruction1,.reject,instruction49,.split .e,.restrictLastPruned [(92,.interval 4073 4116)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.reject,instruction9,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(92,.interval 5396 5467)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.reject,instruction6,.split .e,.restrictLastPruned [(92,.interval 5691 5769)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.reject,instruction2,.reject,instruction1,.reject,instruction50,.split .e,.split .f,.cofactors [(92,596478413722065929)],.restrictLastPruned [(92,.interval 6991 6991)],.split .f,.reject,.reject,.reject,instruction0,.reject,instruction4,.reject,instruction43,.reject,instruction45,.reject,instruction51,.reject,instruction34,.split .e,.split .f,.cofactors [(92,789619965617161736)],.restrictLastPruned [(92,.interval 24535 24537)],.reject,instruction8,.split .e,.split .f,.cofactors [(92,835136039172523625)],.restrictLastPruned [(92,.interval 47238 47249)],.reject,instruction24,.reject,instruction16,.reject,instruction0,.split .e,.reject,.reject,instruction13]
def states14 : List Cell := [cell 11 1487 1490 8 4 [92],cell 11 1502 1490 8 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block14 : Covers states13 states14 :=
  Covers.ofReplay (code := steps14) (by rfl)

private def steps15 : List Step := [.split .e,.reject,.reject,instruction3,.reject,instruction0,.split .e,.reject,.reject,instruction47,.reject,instruction0,.split .e,.reject,.reject,instruction53,.split .e,.reject,.reject,instruction48,.reject,instruction54,.split .e,.reject,.reject,instruction1,.reject,instruction52,.split .e,.reject,.reject,instruction1,.split .e,.reject,.reject,instruction0,.split .e,.reject,.reject,instruction1,.reject,instruction7,.reject,instruction55,.reject,instruction0,.split .e,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction56,.split .e,.reject,.reject,instruction0,.split .e,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction60,.reject,.split .e,.reject,instruction0,.reject,instruction57,.reject,instruction46,.reject,instruction8,.reject,instruction0,.reject,instruction28,.reject,instruction10,.reject,instruction61,.reject,instruction0,.reject,instruction4,.reject,instruction6,.reject,instruction62,.reject,instruction3,.reject,instruction63,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction1,.reject,instruction24,.reject,instruction7,.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,instruction16,.reject,instruction64,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4]
def states15 : List Cell := [cell 11 2195 2198 10 4 [92],cell 11 2206 2198 10 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block15 : Covers states14 states15 :=
  Covers.ofReplay (code := steps15) (by rfl)

private def steps16 : List Step := [.reject,instruction2,.reject,instruction15,.reject,instruction18,.reject,instruction5,.reject,instruction65,.reject,instruction1,.reject,instruction66,.reject,instruction13,.reject,instruction14,.reject,instruction4,.reject,instruction35,.reject,instruction36,.reject,instruction67,.reject,instruction0,.reject,instruction28,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction68,.reject,instruction7,.reject,instruction69,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction70,.reject,instruction1,.reject,instruction3,.reject,instruction71,.reject,instruction35,.reject,instruction58,.reject,instruction13,.reject,instruction72,.reject,instruction34,.reject,instruction73,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction59,.reject,instruction74,.reject,instruction9,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction75,.reject,instruction76,.reject,instruction36,.reject,instruction77,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction78]
def states16 : List Cell := [cell 11 3143 3146 10 4 [92],cell 11 3158 3146 10 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block16 : Covers states15 states16 :=
  Covers.ofReplay (code := steps16) (by rfl)

private def steps17 : List Step := [.reject,instruction0,.reject,instruction79,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction80,.reject,instruction81,.reject,instruction16,.reject,instruction0,.reject,instruction1,.reject,instruction82,.reject,instruction0,.reject,instruction1,.reject,instruction46,.reject,instruction85,.reject,instruction1,.reject,instruction17,.reject,.splitPrime .q [5,3,37],.reject,instruction3,.reject,instruction24,.reject,instruction5,.reject,instruction86,.reject,instruction12,.reject,instruction0,.reject,instruction1,.reject,instruction83,.reject,instruction11,.reject,.splitPrime .q [7,3,23,17,3],.reject,.splitPrime .q [5,3,31],.reject,instruction87,.reject,instruction88,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction7,.reject,.splitPrime .q [31,3,5,7,3],.reject,instruction6,.reject,instruction28,.reject,instruction89,.reject,instruction1,.reject,instruction90,.reject,instruction1,.reject,instruction91,.reject,instruction2,.reject,instruction8,.reject,instruction16,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction13,.reject,instruction3,.reject,instruction84,.reject,instruction1,.reject,.splitPrime .q [3,19,5,3],.reject,.splitPrime .q [13,3,5,23,3,7],.reject,.splitPrime .q [3,11,29,3],.reject,instruction2,.reject,.splitPrime .q [19,3,5,31,3]]
def states17 : List Cell := [cell 11 4139 4142 10 4 [92],cell 11 4162 4142 10 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block17 : Covers states16 states17 :=
  Covers.ofReplay (code := steps17) (by rfl)

private def steps18 : List Step := [.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction7,.reject,.splitPrime .q [11,3,5,7,3],.reject,instruction1,.reject,.splitPrime .q [3,29,13,3,11,5,3],.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction39,.reject,.splitPrime .q [5,3,17],.reject,.splitPrime .q [3,5,11,3,13,41,3,7],.reject,.splitPrime .q [3,37,5,3,11,7,3,5,13,3,31],.reject,instruction0,.reject,.splitPrime .q [47,3],.reject,instruction13,.reject,.splitPrime .q [3,5,17,3,23,7,3],.reject,instruction1,.reject,instruction0,.reject,instruction43,.reject,.splitPrime .q [3,5,37,3,7,31,3],.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [5,3,43],.reject,instruction3,.reject,.splitPrime .q [3,29],.reject,instruction0,.reject,.splitPrime .q [11,3,7,5,3],.reject,instruction1,.reject,.splitPrime .q [3,5,7,3,11,23,3,13,17,3],.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction10,.reject,.splitPrime .q [7,3,17,5,3,23],.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,.splitPrime .q [7,3,5,29,3],.reject,instruction33,.reject,.splitPrime .q [41,3],.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,.splitPrime .q [31,3,11,5,3],.reject,.splitPrime .q [23,3,5],.reject,instruction5,.reject,instruction0,.reject,.splitPrime .q [37,3,13,5,3,19,47,3,5,11,3,41],.reject,.splitPrime .q [3,23,13,3,7,5,3,11],.reject,instruction9,.reject,.splitPrime .q [17,3,43],.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,.splitPrime .q [3,13,11,3,17,7,3,31,5,3],.reject,.splitPrime .q [29,3,5,13,3]]
def states18 : List Cell := [cell 11 5159 5162 10 4 [92],cell 11 5182 5162 10 4 [92],cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block18 : Covers states17 states18 :=
  Covers.ofReplay (code := steps18) (by rfl)

private def steps19 : List Step := [.reject,instruction1,.reject,.splitPrime .q [3,7,23,3,19,5,3],.reject,instruction8,.reject,instruction0,.reject,.splitPrime .q [43,3,37,11,3],.reject,.splitPrime .q [5,3,7,19,3,5],.reject,instruction17,.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [5,3,17],.reject,instruction3,.reject,instruction5,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,.splitPrime .q [37,3,5],.reject,instruction0,.reject,instruction1,.reject,instruction16,.reject,instruction7,.reject,instruction1,.reject,instruction9,.reject,.splitPrime .q [13,3,41],.reject,instruction0,.reject,.splitPrime .q [5,3,31,11,3,5],.reject,.splitPrime .q [3,17,47,3],.reject,instruction29,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,.splitPrime .q [3,7,53,3,29,5,3],.reject,.splitPrime .q [7,3,5,11,3,19],.reject,instruction0,.reject,.splitPrime .q [17,3],.reject,.split .e,instruction13,.reject,instruction3,.reject,instruction0,.reject,.splitPrime .q [7,3,47,19,3,13,5,3],.reject,.splitPrime .q [43,3,5],.reject,instruction40,.reject,instruction10,.reject,instruction2,.reject,.splitPrime .q [41,3,5],.reject,.splitPrime .q [3,23,37,3],.reject,.splitPrime .q [29,3,7,5,3],.reject,.splitPrime .q [17,3,5,7,3,13],.reject,instruction0,.reject,instruction6,.reject,instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,13,3,11,19,3,29,7,3,41,5,3],.reject,instruction1,.reject,.splitPrime .q [3,5,31,3],.reject,.splitPrime .q [23,3,7],.reject,instruction0,.reject,instruction21,.reject,instruction0,.reject,.splitPrime .q [17,3,11],.reject,.splitPrime .q [3,43,5,3,7],.reject,instruction3,.reject,.splitPrime .q [3,37,7,3,17],.reject]
def states19 : List Cell := [cell 11 6158 6138 11 4 [92],cell9,cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block19 : Covers states18 states19 :=
  Covers.ofReplay (code := steps19) (by rfl)

private def steps20 : List Step := [instruction0,.reject,instruction2,.reject,.splitPrime .q [11,3,5,19,3,7,29,3,13],.reject,instruction27,.reject,instruction1,.reject,.splitPrime .q [3,5,53,3,31,13,3],.reject,.splitPrime .q [43,3,7,5,3,47,23,3,5,7,3,29],.reject,instruction0,.reject,instruction1,.reject,.splitPrime .q [3,19,5,3,11],.reject,instruction3,.reject,instruction0,.reject,.splitPrime .q [31,3,23,7,3],.reject,instruction2,.reject,instruction30,.reject,instruction0,.reject,instruction57,.reject,.splitPrime .q [3,53,5,3,41,7,3,5,17,3],.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,.splitPrime .q [3,13,5,3,7],.reject,.splitPrime .q [3,5,29,3,17,7,3,19,11,3,37,5,3],.reject,instruction1,.reject,instruction3,.reject,instruction5,.reject,instruction59,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,47,3,13],.reject,instruction0,.reject,.splitPrime .q [17,3,7,5,3],.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,.splitPrime .q [3,11,31,3,17,5,3],.reject,instruction1,.reject,.splitPrime .q [3,5,43,3,19,41,3],.reject,instruction4,.reject,.splitPrime .q [5,3,13,11,3,5,23,3,47],.reject,.splitPrime .q [3,7,19,3,11,5,3],.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,.splitPrime .q [3,23,5,3,7,59,3,5,11,3],.reject,instruction47,.reject,.splitPrime .q [3,31,5,3,11],.reject,instruction3,.reject,instruction48,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,.splitPrime .q [3,53,11,3],.reject,instruction1,.reject,.splitPrime .q [3,7,5,3,43],.reject,instruction9,.reject,instruction1,.reject,.splitPrime .q [3,17,37,3],.reject,.splitPrime .q [5,3,59,13,3,5],.reject]
def states20 : List Cell := [cell 11 7214 7190 11 4 [92],cell9,cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block20 : Covers states19 states20 :=
  Covers.ofReplay (code := steps20) (by rfl)

private def steps21 : List Step := [.splitPrime .q [3,23],.reject,instruction0,.reject,instruction4,.reject,.splitPrime .q [5,3,19],.reject,instruction3,.reject,instruction16,.reject,.splitPrime .q [3,7,41,3,13,5,3],.reject,.splitPrime .q [7,3,5,19,3],.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [13,3,29,5,3,7],.reject,instruction3,.reject,instruction0,.reject,.splitPrime .q [7,3,11],.reject,.splitPrime .q [3,47,5,3],.reject,.splitPrime .q [61,3,5],.reject,instruction5,.reject,.splitPrime .q [3,37],.reject,.splitPrime .q [3,19,5,3,23,11,3,5,13,3],.reject,.splitPrime .q [53,3],.reject,instruction1,.reject,instruction7,.reject,.splitPrime .q [19,3,5,7,3,17],.reject,instruction0,.reject,instruction35,.reject,.splitPrime .q [5,3,13,37,3,5,11,3],.reject,instruction1,.reject,instruction84,.reject,.splitPrime .q [5,3,11,23,3,5],.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,.splitPrime .q [5,3,53,7,3,5],.reject,instruction0,.reject,.splitPrime .q [11,3,13],.reject,.splitPrime .q [3,17,5,3,7,47,3,5],.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,31,3,7],.reject,instruction0,.reject,.splitPrime .q [11,3,59,5,3,37,17,3,5],.reject,.splitPrime .q [3,11,29,3,41,23,3,7,5,3],.reject,.splitPrime .q [13,3,5,7,3],.reject,instruction1,.reject,instruction0,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,.splitPrime .q [3,29,37,3,11,7,3,13,5,3],.reject,instruction1,.reject,instruction3,.reject,.splitPrime .q [3,31,17,3,7,13,3],.reject,instruction2,.reject,.splitPrime .q [7,3,5,61,3],.reject,instruction1,.reject,instruction24,.reject,instruction83,.reject,.splitPrime .q [3,5,23,3,13,7,3],.reject,instruction1,.reject]
def states21 : List Cell := [cell 11 8258 8258 11 4 [92],cell9,cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block21 : Covers states20 states21 :=
  Covers.ofReplay (code := steps21) (by rfl)

private def steps22 : List Step := [instruction0,.reject,instruction2,.reject,.splitPrime .q [41,3,5,11,3,7],.reject,instruction0,.reject,instruction1,.reject,.splitPrime .q [3,23,5,3,11,43,3,5],.reject,.splitPrime .q [3,37,47,3,53,59,3,7,5,3,13],.reject,instruction9,.reject,instruction6,.reject,instruction1,.reject,.splitPrime .q [3,41,5,3],.reject,instruction1,.reject,instruction52,.reject,instruction1,.reject,.splitPrime .q [3,31,7,3],.reject,instruction2,.reject,instruction1,.reject,instruction45,.reject,instruction1,.reject,instruction40,.reject,instruction2,.reject,instruction8,.reject,.splitPrime .q [3,11,13,3,59,31,3,19,5,3,7,29,3,5],.reject,.splitPrime .q [3,61,7,3],.reject,instruction1,.reject,.splitPrime .q [3,43,5,3],.reject,instruction26,.reject,instruction5,.reject,.splitPrime .q [3,11,17,3],.reject,.splitPrime .q [5,3,29,13,3,5,41,3],.reject,instruction28,.reject,.splitPrime .q [53,3,7,5,3],.reject,.splitPrime .q [11,3,5,7,3],.reject,instruction1,.reject,.splitPrime .q [3,19,43,3,11,5,3,23],.reject,instruction3,.reject,instruction0,.reject,.splitPrime .q [61,3],.reject,instruction4,.reject,.splitPrime .q [5,3,41,17,3,5,11,3],.reject,instruction1,.reject,.splitPrime .q [3,7,67,3],.reject,.splitPrime .q [5,3,11,7,3,5],.reject,instruction12,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [5,3,7,23,3,5,13,3,19,7,3],.reject,instruction1,.reject,.splitPrime .q [3,29,5,3,47],.reject,instruction3,.reject,.splitPrime .q [3,7,17,3,23,19,3],.reject,instruction43,.reject,instruction3,.reject,.splitPrime .q [3,43],.reject,.splitPrime .q [3,17,11,3,7,5,3,31],.reject,.splitPrime .q [3,5,7,3,11,41,3],.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,.splitPrime .q [3,59],.reject,.splitPrime .q [3,13,7,3],.reject]
def states22 : List Cell := [cell 11 9346 9330 11 4 [92],cell9,cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block22 : Covers states21 states22 :=
  Covers.ofReplay (code := steps22) (by rfl)

private def steps23 : List Step := [instruction2,.reject,.splitPrime .q [31,3,5,43,3],.reject,.splitPrime .q [13,3,7,37,3],.reject,.splitPrime .q [5,3,17,7,3,5,53,3],.reject,instruction1,.reject,.splitPrime .q [3,29],.reject,instruction0,.reject,.splitPrime .q [5,3,7,11,3,5,47,3],.reject,.splitPrime .q [7,3,67],.reject,.splitPrime .q [3,11,5,3,19,13,3,5,17,3,7],.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,11,3,17],.reject,instruction0,.reject,.splitPrime .q [61,3,7,5,3,11],.reject,.splitPrime .q [3,5,7,3,47,29,3,37,13,3,23,5,3,43],.reject,.splitPrime .q [3,5,31,3],.reject,instruction6,.reject,.splitPrime .q [7,3,19,5,3],.reject,.splitPrime .q [67,3,5,59,3,13],.reject,instruction5,.reject,.splitPrime .q [3,17,5,3],.reject,.splitPrime .q [7,3,5,13,3],.reject,instruction1,.reject,instruction0,.reject,instruction6,.reject,instruction13,.reject,instruction3,.reject,instruction17,.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [5,3,13,17,3,5],.reject,instruction5,.reject,instruction18,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,29,3],.reject,instruction1,.reject,.splitPrime .q [3,11,47,3,7,5,3],.reject,.splitPrime .q [71,3,5,7,3],.reject,.splitPrime .q [31,3,13],.reject,.splitPrime .q [3,61,5,3,37,11,3,5],.reject,instruction0,.reject,instruction10,.reject,instruction29,.reject,instruction1,.reject,instruction3,.reject,instruction18,.reject,instruction5,.reject,.splitPrime .q [3,47,5,3,23,7,3,5,11,3,53,37,3],.reject,instruction33,.reject,.splitPrime .q [5,3,7,13,3,5],.reject,instruction0,.reject,.splitPrime .q [7,3,31],.reject,.splitPrime .q [3,71,5,3],.reject,.splitPrime .q [29,3,5],.reject,.splitPrime .q [3,7,11,3,41],.reject,.splitPrime .q [3,13,5,3,17,23,3,5],.reject,instruction0,.reject,instruction1,.reject]
def states23 : List Cell := [cell 11 10466 10466 11 4 [92],cell9,cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block23 : Covers states22 states23 :=
  Covers.ofReplay (code := steps23) (by rfl)

private def steps24 : List Step := [instruction0,.reject,.splitPrime .q [13,3,7,5,3,29,59,3,5,7,3],.reject,.splitPrime .q [19,3,23,11,3],.reject,instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,17,3,11,67,3],.reject,instruction4,.reject,instruction2,.reject,.splitPrime .q [47,3,5,13,3,17],.reject,.splitPrime .q [3,7,73,3],.reject,.splitPrime .q [5,3,19,7,3,5],.reject,instruction0,.reject,.splitPrime .q [53,3,11,23,3,31,5,3,7,41,3,5,19,3],.reject,instruction4,.reject,.splitPrime .q [17,3],.reject,instruction2,.reject,instruction15,.reject,instruction5,.reject,instruction0,.reject,instruction1,.reject,.splitPrime .q [3,11,5,3,61],.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction12,.reject,.splitPrime .q [3,7,5,3,53,43,3,5,7,3],.reject,instruction10,.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [5,3,11,17,3,5,23,3],.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [7,3,37,5,3],.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,.splitPrime .q [11,3,7,29,3,23,5,3,31,7,3,5],.reject,.splitPrime .q [3,67],.reject,instruction18,.reject,instruction0,.reject,instruction13,.reject,.splitPrime .q [3,5,37,3],.reject,.splitPrime .q [7,3,29,11,3,13,5,3,71,31,3,5,41,3,7],.reject,.splitPrime .q [3,17,13,3,43,5,3],.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction7,.reject,.splitPrime .q [53,3,5,7,3,13],.reject,instruction16,.reject,instruction0,.reject,.splitPrime .q [5,3,41],.reject,instruction11,.reject,instruction35,.reject,.splitPrime .q [7,3,59,5,3,17,11,3,5],.reject,instruction0,.reject,instruction1,.reject,instruction5,.reject,.splitPrime .q [3,11,5,3,13,7,3,5,73,3,29,23,3,53],.reject,instruction0,.reject,instruction13,.reject]
def states24 : List Cell := [cell 11 11582 11570 11 4 [92],cell9,cell2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block24 : Covers states23 states24 :=
  Covers.ofReplay (code := steps24) (by rfl)

private def steps25 : List Step := [instruction14,.reject,instruction4,.reject,instruction58,.reject,instruction36,.reject,instruction3,.reject,.splitPrime .q [3,7,19,3,13],.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction6,.reject,instruction1,.reject,instruction7,.reject,instruction1,.reject,.splitPrime .q [3,5,7,3,43,71,3],.reject,.splitPrime .q [17,3],.reject,.splitPrime .q [5,3,19,23,3,5,61,3,31],.reject,instruction0,.reject,.splitPrime .q [7,3,17,5,3],.reject,.splitPrime .q [13,3,5,19,3,11],.reject,.splitPrime .q [3,7,59,3,67,5,3,47,7,3,5,43,3],.reject,.splitPrime .q [31,3],.reject,.splitPrime .q [53,3,13,5,3,7,17,3,5],.reject,instruction0,.reject,.splitPrime .q [7,3,11,13,3,19,5,3],.reject,.splitPrime .q [37,3,5],.reject,instruction5,.reject,instruction0,.reject,instruction28,.reject,.splitPrime .q [5,3,73,11,3,5],.reject,.reject,.reject,instruction44,.skip .q [3],instruction1,.split .e,.split .f,.reject,.split .f,.cofactors [(87,32705841983),(94,33996142009)],.restrictLastPruned [(87,.interval 24 23),(94,.interval 410 424)],.split .f,.reject,.reject,.restrictLastPruned [(87,.interval 15 19),(94,.interval 35 80)],.split .f,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.split .f,.reject,.split .f,.reject,.split .f,.cofactors [(92,15664655978641)],.restrictLastPruned [(92,.interval 3498 3567)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(92,26527868744),(94,26814664851)]]
def states25 : List Cell := [cell 15 27 30 8 5 [92,94],cell 15 27 30 6 6 [92,94],cell 15 34 30 4 4 [71,73,78,80,85,87,92,94],cell10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block25 : Covers states24 states25 :=
  Covers.ofReplay (code := steps25) (by rfl)

private def steps26 : List Step := [.restrictLastPruned [(92,.interval 52 52),(94,.interval 116 123)],.restrictLastPruned [(92,.interval 38 52),(94,.interval 65 120)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(87,.interval 89 134)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.split .f,.cofactors [(87,76504697230)],.restrictLastPruned [(87,.interval 32 32),(92,.interval 332 385)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(87,.interval 30 30),(92,.interval 186 206)],.split .e,.reject,.reject,.restrictLastPruned [(87,.interval 27 27),(92,.interval 108 120)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(85,.interval 59 59),(87,.interval 185 195)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(85,.interval 23 29),(87,.interval 32 44)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2]
def states26 : List Cell := [cell 15 47 50 4 4 [78,80,85,87],cell 15 58 50 4 4 [78,80,85,87],cell10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block26 : Covers states25 states26 :=
  Covers.ofReplay (code := steps26) (by rfl)

private def steps27 : List Step := [.split .e,.restrictLastPruned [(80,.interval 26 26),(85,.interval 120 159)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(85,.interval 29 38)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(80,.interval 33 36)],instruction0,.split .e,.restrictLastPruned [(80,.interval 44 45)],.restrictLastPruned [(85,.interval 55 87)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.reject,.split .e,.reject,.split .f,.restrictLastPruned [(87,.interval 286 337)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(87,.interval 243 281)],.split .e,.reject,.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(80,.interval 52 53)],.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.cofactors [(87,157369069987980)],.restrictLastPruned [(87,.interval 409 431)],.split .e,.reject,.reject,.restrictLastPruned [(87,.interval 332 408)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .e,.split .f,.reject,.reject]
def states27 : List Cell := [cell 15 87 695 12 6 [87],cell 15 87 699 8 6 [87],cell 15 87 719 8 6 [87],cell 15 87 723 8 6 [87],cell 15 87 735 8 6 [87],cell 15 87 747 8 6 [87],cell 15 87 759 8 6 [87],cell 15 87 795 8 6 [87],cell 15 94 90 4 4 [78,80,85,87],cell10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block27 : Covers states26 states27 :=
  Covers.ofReplay (code := steps27) (by rfl)

private def steps28 : List Step := [.reject,.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction4,.restrictLastPruned [(80,.interval 49 59)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(80,.interval 55 69)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(80,.interval 78 79)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(85,.interval 449 517)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(85,.interval 118 130)],.split .e,.reject,.reject,instruction3,.restrictLastPruned [(80,.interval 63 82)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(80,.interval 73 101)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction5,.split .e,.reject,.split .e,.reject,.restrictLastPruned [(85,.interval 190 220)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,instruction0,.restrictLastPruned [(80,.interval 116 117)]]
def states28 : List Cell := [cell 15 166 162 5 4 [78,80],cell 15 158 162 6 4 [78,80,85],cell10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block28 : Covers states27 states28 :=
  Covers.ofReplay (code := steps28) (by rfl)

private def steps29 : List Step := [instruction2,.restrictLastPruned [(80,.interval 124 126)],.split .f,.reject,.reject,instruction8,.reject,instruction0,.restrictLastPruned [(80,.interval 158 160)],instruction1,.restrictLastPruned [(80,.interval 169 171)],instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.restrictLastPruned [(80,.interval 205 208)],instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction27,.reject,instruction1,.restrictLastPruned [(80,.interval 364 369)],.split .f,.reject,.reject,instruction3,.restrictLastPruned [(80,.interval 376 381)],.split .f,.reject,.reject,instruction5,.reject,instruction0,.restrictLastPruned [(80,.interval 460 467)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction10,.reject,instruction2,.restrictLastPruned [(80,.interval 549 558)],instruction1,.restrictLastPruned [(80,.interval 614 625)],.split .f,.reject,.reject,instruction14,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(80,.interval 815 833)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction22,.reject,instruction20,.restrictLastPruned [(80,.interval 1271 1307)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .f,.reject,.restrictLastPruned [(80,.interval 2403 2403)],instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction8,.split .e,.reject,.split .e,.restrictLastPruned [(85,.interval 438 463)],.split .f,.reject,.reject,.restrictLastPruned [(85,.interval 355 389)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject]
def states29 : List Cell := [cell 15 179 735 12 6 [85],cell 15 179 751 10 4 [85],cell 15 179 755 10 4 [85],cell 15 179 779 10 4 [85],cell 15 194 182 6 4 [85],cell10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block29 : Covers states28 states29 :=
  Covers.ofReplay (code := steps29) (by rfl)

private def steps30 : List Step := [.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(85,.interval 731 793)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(85,.interval 525 599)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(85,4794953109896329)],.restrictLastPruned [(85,.interval 1037 1038)],.split .e,.restrictLastPruned [(85,.interval 729 785)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(85,.interval 667 719)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(85,6043214853979295)],.restrictLastPruned [(85,.interval 2413 2422)],.split .f,.reject,.reject,.split .e,.split .f,.cofactors [(85,295996821104315027)],.restrictLastPruned [(85,.interval 1216 1218)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(85,.interval 1162 1176)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(85,.interval 1053 1066)],instruction0,.reject,instruction23,.split .e]
def states30 : List Cell := [cell 15 227 230 7 4 [85],cell 15 227 230 8 4 [85],cell 15 254 230 6 4 [85],cell10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block30 : Covers states29 states30 :=
  Covers.ofReplay (code := steps30) (by rfl)

private def steps31 : List Step := [.reject,.split .e,.reject,.split .e,.split .f,.cofactors [(85,368362365414270233)],.restrictLastPruned [(85,.interval 3026 3038)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(85,.interval 2644 2721)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(85,.interval 2184 2243)],.split .e,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.reject,instruction37,instruction0,.restrictLastPruned [(76,.interval 15 16)],instruction1,.split .e,.restrictLastPruned [(75,.interval 19 19),(76,.interval 21 21),(82,.interval 95 149)],.split .f,.reject,.reject,.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(82,.interval 49 66)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.restrictLastPruned [(75,.interval 21 21)],instruction2,.split .e,.restrictLastPruned [(75,.interval 25 25)],.split .f,.split .e,.cofactors [(82,3957972509876)],.restrictLastPruned [(82,.interval 278 283)],.restrictLastPruned [(82,.interval 177 254)],.split .e,.reject,.reject]
def states31 : List Cell := [cell 23 47 395 6 6 [82],cell 23 47 399 6 6 [82],cell 23 47 423 6 6 [82],cell 23 47 447 6 6 [82],cell 23 47 455 6 6 [82],cell 23 47 459 6 6 [82],cell 23 47 467 6 6 [82],cell 23 47 479 6 6 [82],cell 23 47 487 6 6 [82],cell 23 47 503 6 6 [82],cell 23 58 50 4 4 [71,72,75,76,82],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block31 : Covers states30 states31 :=
  Covers.ofReplay (code := steps31) (by rfl)

private def steps32 : List Step := [.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(76,.interval 31 41)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.restrictLastPruned [(76,.interval 33 44)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(75,.interval 39 41),(76,.interval 39 57)],.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(75,.interval 43 46)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(75,.interval 45 48),(76,.interval 45 72)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction4,.restrictLastPruned [(75,.interval 49 53)],.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(75,.interval 55 60),(76,.interval 55 102)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(75,.interval 61 68)],instruction3,.reject,instruction0,.reject]
def states32 : List Cell := [cell 23 142 138 4 4 [75,76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block32 : Covers states31 states32 :=
  Covers.ofReplay (code := steps32) (by rfl)

private def steps33 : List Step := [instruction1,.split .e,.restrictLastPruned [(76,.interval 187 193)],.restrictLastPruned [(76,.interval 73 74)],.split .e,.reject,.reject,instruction5,.split .e,.restrictLastPruned [(75,.interval 86 87),(76,.interval 201 208)],.restrictLastPruned [(76,.interval 75 76)],instruction0,.split .e,.restrictLastPruned [(75,.interval 95 95),(76,.interval 253 263)],.restrictLastPruned [(76,.interval 81 83)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(76,.interval 299 312)],.restrictLastPruned [(76,.interval 85 87)],instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(75,.interval 131 130),(76,.interval 972 973)],.restrictLastPruned [(76,.interval 105 109)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(75,.interval 140 139),(76,.interval 2004 2009)],.restrictLastPruned [(76,.interval 111 116)],instruction23,.restrictLastPruned [(75,.interval 115 148)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.reject,.restrictLastPruned [(76,.interval 129 136)],.split .e,.reject,.reject,instruction4,.split .e,.reject,.restrictLastPruned [(76,.interval 133 141)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(75,.interval 190 191)],.restrictLastPruned [(76,.interval 139 147)],.split .e,.reject,.reject,instruction27,.split .e,.reject,.restrictLastPruned [(76,.interval 141 150)],instruction1,.restrictLastPruned [(75,.interval 151 215)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(75,.interval 218 219)],.restrictLastPruned [(76,.interval 153 164)],.split .e,.split .f,.reject,.reject,.reject,instruction5,.restrictLastPruned [(75,.interval 159 232)],.split .e,.reject,.reject,.split .e,.reject,.reject]
def states33 : List Cell := [cell 23 315 399 4 4 [75],cell 23 315 447 4 4 [75],cell 23 315 451 4 4 [75],cell 23 315 455 4 4 [75],cell 23 315 459 4 4 [75],cell 23 326 318 4 4 [75,76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block33 : Covers states32 states33 :=
  Covers.ofReplay (code := steps33) (by rfl)

private def steps34 : List Step := [.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.reject,.restrictLastPruned [(76,.interval 165 178)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction10,.split .e,.reject,.restrictLastPruned [(76,.interval 169 182)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(75,.interval 266 268)],.restrictLastPruned [(76,.interval 175 190)],.split .e,.reject,.reject,instruction1,.reject,instruction14,.split .e,.reject,.restrictLastPruned [(76,.interval 183 199)],instruction1,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(75,.interval 328 329)],.reject,instruction22,.split .e,.restrictLastPruned [(75,.interval 333 335)],.reject,.split .e,instruction20,.reject,instruction0,.restrictLastPruned [(75,.interval 406 408)],instruction1,.restrictLastPruned [(75,.interval 419 422)],instruction0,.restrictLastPruned [(75,.interval 426 429)],instruction2,.reject,instruction1,.restrictLastPruned [(75,.interval 462 465)],.split .f,.reject,.reject,instruction11,.reject,instruction6,.reject,instruction4,.restrictLastPruned [(75,.interval 534 537)],instruction2,.reject,instruction1,.restrictLastPruned [(75,.interval 588 592)],instruction3,.restrictLastPruned [(75,.interval 598 602)],.split .f,.reject,.reject,instruction0,.restrictLastPruned [(75,.interval 628 632)],instruction1,.restrictLastPruned [(75,.interval 649 653)],.split .f,.reject,.reject,instruction19,.reject,instruction21,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(75,.interval 848 855)],.split .f,.reject,.reject,instruction25,.restrictLastPruned [(75,.interval 878 885)],instruction3,.reject,instruction17,.reject,instruction1,.restrictLastPruned [(75,.interval 1154 1164)],instruction0,.reject,instruction2,.restrictLastPruned [(75,.interval 1222 1234)],.split .f,.reject,.reject,.split .f,.reject]
def states34 : List Cell := [cell 23 707 2463 5 6 [75],cell 23 718 710 5 4 [75],cell 23 422 426 6 4 [75,76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block34 : Covers states33 states34 :=
  Covers.ofReplay (code := steps34) (by rfl)

private def steps35 : List Step := [.reject,instruction26,.reject,instruction5,.restrictLastPruned [(75,.interval 1408 1422)],instruction12,.restrictLastPruned [(75,.interval 1500 1516)],instruction0,.restrictLastPruned [(75,.interval 1602 1619)],.split .f,.reject,.reject,instruction2,.restrictLastPruned [(75,.interval 1676 1694)],.split .f,.reject,.reject,instruction31,.restrictLastPruned [(75,.interval 1797 1817)],instruction0,.reject,instruction32,.restrictLastPruned [(75,.interval 2084 2111)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction7,.restrictLastPruned [(75,.interval 2319 2351)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,instruction18,.reject,instruction0,.reject,instruction2,.split .f,.reject,.restrictLastPruned [(75,.interval 4099 4099)],instruction15,.split .f,.reject,.restrictLastPruned [(75,.interval 4676 4676)],instruction0,.reject,instruction1,.split .f,.reject,.restrictLastPruned [(75,.interval 6410 6410)],instruction0,.split .f,.reject,.restrictLastPruned [(75,.interval 6819 6819)],instruction29,.split .f,.reject,.restrictLastPruned [(75,.interval 7800 7801)],instruction30,.split .f,.reject,.restrictLastPruned [(75,.interval 13393 13395)],instruction0,.reject,instruction38,.split .f,.reject,.restrictLastPruned [(75,.interval 42109 42138)],.split .f,.reject,.reject,.reject,instruction20,.reject,instruction0,.restrictLastPruned [(76,.interval 225 251)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(76,.interval 235 264)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction11,.reject,instruction6,.restrictLastPruned [(76,.interval 253 287)],.split .e,.reject,.reject,.split .e,.reject,.reject]
def states35 : List Cell := [cell 23 514 506 6 4 [76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block35 : Covers states34 states35 :=
  Covers.ofReplay (code := steps35) (by rfl)

private def steps36 : List Step := [instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(76,.interval 271 310)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.restrictLastPruned [(76,.interval 285 329)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction21,.restrictLastPruned [(76,.interval 295 342)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(76,.interval 315 370)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction25,.restrictLastPruned [(76,.interval 319 375)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject,instruction17,.reject,instruction1,.restrictLastPruned [(76,.interval 349 418)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(76,.interval 355 427)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction26,.reject,instruction5,.reject,instruction12,.split .e,.restrictLastPruned [(76,.interval 456 456)],.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(76,.interval 471 471)]]
def states36 : List Cell := [cell 23 767 770 8 4 [76],cell 23 778 770 6 4 [76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block36 : Covers states35 states36 :=
  Covers.ofReplay (code := steps36) (by rfl)

private def steps37 : List Step := [.reject,instruction31,.reject,instruction0,.reject,instruction32,.reject,instruction7,.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 526 527)],.reject,instruction9,.split .e,.restrictLastPruned [(76,.interval 529 530)],.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 545 546)],.reject,instruction18,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 558 559)],.reject,instruction2,.split .e,.restrictLastPruned [(76,.interval 565 565)],.reject,instruction15,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 587 588)],.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction29,.split .e,.restrictLastPruned [(76,.interval 604 605)],.reject,instruction30,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 638 639)],.reject,instruction38,.split .e,.restrictLastPruned [(76,.interval 645 645)],.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 659 659)],.reject,instruction2,.reject,instruction41,.split .e,.restrictLastPruned [(76,.interval 676 677)],.split .f,.reject,.reject,.reject,instruction1,.reject,instruction42,.reject,instruction3,.reject,instruction39,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction3,.split .e,.restrictLastPruned [(76,.interval 790 791)],.reject,instruction40,.split .e,.restrictLastPruned [(76,.interval 801 802)],.reject,instruction33,.split .e,.restrictLastPruned [(76,.interval 821 822)],.reject,instruction2,.split .e,.restrictLastPruned [(76,.interval 832 833)],.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 844 845)],.reject,instruction3,.reject,instruction12,.split .e,.restrictLastPruned [(76,.interval 860 861)],.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 880 881)],.split .f,.reject,.reject,.reject,instruction49,.split .e,.restrictLastPruned [(76,.interval 884 885)],.reject,instruction9,.reject,instruction1,.reject]
def states37 : List Cell := [cell 23 1286 1286 6 4 [76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block37 : Covers states36 states37 :=
  Covers.ofReplay (code := steps37) (by rfl)

private def steps38 : List Step := [instruction0,.split .e,.restrictLastPruned [(76,.interval 934 935)],.reject,instruction6,.reject,instruction2,.reject,instruction1,.reject,instruction50,.split .e,.restrictLastPruned [(76,.interval 973 974)],.reject,instruction0,.reject,instruction4,.split .e,.restrictLastPruned [(76,.interval 1007 1009)],.reject,instruction43,.reject,instruction45,.split .e,.restrictLastPruned [(76,.interval 1039 1040)],.split .f,.reject,.reject,.reject,instruction51,.reject,instruction34,.reject,instruction8,.reject,instruction24,.reject,instruction16,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 1151 1152)],.reject,instruction13,.split .e,.restrictLastPruned [(76,.interval 1161 1162)],.reject,instruction3,.split .e,.restrictLastPruned [(76,.interval 1180 1182)],.split .f,.reject,.reject,.reject,instruction0,.reject,instruction47,.split .e,.restrictLastPruned [(76,.interval 1205 1207)],.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 1225 1227)],.reject,instruction53,.split .e,.restrictLastPruned [(76,.interval 1236 1237)],.split .f,.reject,.reject,.reject,instruction48,.reject,instruction54,.split .e,.restrictLastPruned [(76,.interval 1298 1300)],.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 1330 1332)],.reject,instruction52,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction7,.split .e,.restrictLastPruned [(76,.interval 1385 1387)],.reject,instruction55,.split .e,.restrictLastPruned [(76,.interval 1413 1415)],.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 1471 1472)],.split .f,.reject,.reject,.reject,instruction56,.split .e,.restrictLastPruned [(76,.interval 1482 1484)],.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 1524 1526)],.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 1536 1538)],.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 1542 1544)],.reject,instruction60]
def states38 : List Cell := [cell 23 1775 1778 6 4 [76],cell 23 1814 1778 6 4 [76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block38 : Covers states37 states38 :=
  Covers.ofReplay (code := steps38) (by rfl)

private def steps39 : List Step := [.split .e,.restrictLastPruned [(76,.interval 1554 1557)],.reject,instruction0,.reject,instruction57,.split .e,.restrictLastPruned [(76,.interval 1630 1632)],.reject,instruction46,.reject,instruction8,.split .e,.restrictLastPruned [(76,.interval 1688 1690)],.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 1715 1717)],.reject,instruction28,.split .e,.restrictLastPruned [(76,.interval 1728 1730)],.reject,instruction10,.split .e,.restrictLastPruned [(76,.interval 1748 1751)],.reject,instruction61,.reject,instruction0,.reject,instruction4,.reject,instruction6,.reject,instruction62,.split .e,.restrictLastPruned [(76,.interval 1875 1878)],.split .f,.reject,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(76,.interval 1904 1907)],.split .f,.reject,.reject,.reject,instruction63,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.split .e,.restrictLastPruned [(76,.interval 2018 2021)],.reject,instruction1,.reject,instruction24,.split .e,.restrictLastPruned [(76,.interval 2066 2069)],.reject,instruction7,.split .e,.restrictLastPruned [(76,.interval 2090 2093)],.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 2130 2134)],.reject,instruction9,.split .e,.restrictLastPruned [(76,.interval 2139 2142)],.split .f,.reject,.reject,.reject,instruction1,.reject,instruction16,.split .e,.restrictLastPruned [(76,.interval 2189 2192)],.reject,instruction64,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 2320 2323)],.reject,instruction4,.reject,instruction2,.reject,instruction15,.reject,instruction18,.split .e,.restrictLastPruned [(76,.interval 2431 2434)],.reject,instruction5,.reject,instruction65,.reject,instruction1,.reject,instruction66,.reject,instruction13,.split .e,.restrictLastPruned [(76,.interval 2659 2664)],.split .f,.reject,.reject,.reject,instruction14,.reject,instruction4,.split .e,.restrictLastPruned [(76,.interval 2755 2760)]]
def states39 : List Cell := [cell 23 2363 2366 8 4 [76],cell 23 2374 2366 6 4 [76],cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block39 : Covers states38 states39 :=
  Covers.ofReplay (code := steps39) (by rfl)

private def steps40 : List Step := [.reject,instruction35,.split .e,.restrictLastPruned [(76,.interval 2788 2793)],.split .f,.reject,.reject,.reject,instruction36,.reject,instruction67,.split .e,.restrictLastPruned [(76,.interval 2867 2871)],.reject,instruction0,.reject,instruction28,.split .e,.restrictLastPruned [(76,.interval 2959 2964)],.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 3031 3036)],.reject,instruction3,.split .e,.restrictLastPruned [(76,.interval 3044 3049)],.split .f,.reject,.reject,.reject,instruction68,.split .e,.restrictLastPruned [(76,.interval 3080 3086)],.split .f,.reject,.reject,.reject,instruction7,.reject,instruction69,.split .e,.restrictLastPruned [(76,.interval 3220 3226)],.split .f,.reject,.reject,.reject,.split .e,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(76,.interval 3424 3430)],instruction3,.reject,instruction0,.restrictLastPruned [(76,.interval 3481 3487)],instruction1,.reject,instruction0,.reject,instruction70,.reject,instruction1,.restrictLastPruned [(76,.interval 3644 3651)],instruction3,.reject,instruction71,.reject,instruction35,.reject,instruction58,.restrictLastPruned [(76,.interval 4035 4043)],instruction13,.reject,instruction72,.restrictLastPruned [(76,.interval 4160 4168)],instruction34,.restrictLastPruned [(76,.interval 4327 4336)],.split .f,.reject,.reject,instruction73,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction15,.restrictLastPruned [(76,.interval 4734 4744)],instruction0,.restrictLastPruned [(76,.interval 4822 4832)],instruction1,.restrictLastPruned [(76,.interval 4866 4877)],.split .f,.reject,.reject,instruction59,.reject,instruction74,.reject,instruction9,.restrictLastPruned [(76,.interval 5099 5110)],.split .f,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(76,.interval 5246 5257)],instruction1,.reject,instruction0,.restrictLastPruned [(76,.interval 5322 5333)],.split .f,.reject,.reject,instruction2,.reject]
def states40 : List Cell := [cell 23 2998 2990 7 4 [76],cell16,cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block40 : Covers states39 states40 :=
  Covers.ofReplay (code := steps40) (by rfl)

private def steps41 : List Step := [instruction75,.restrictLastPruned [(76,.interval 5451 5464)],instruction76,.restrictLastPruned [(76,.interval 5613 5626)],.split .f,.reject,.reject,instruction36,.reject,instruction77,.restrictLastPruned [(76,.interval 5900 5913)],.split .f,.reject,.reject,instruction5,.reject,instruction0,.restrictLastPruned [(76,.interval 6176 6191)],instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction78,.reject,instruction0,.reject,instruction79,.reject,instruction0,.reject,instruction4,.restrictLastPruned [(76,.interval 7094 7113)],.split .f,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(76,.interval 7461 7482)],.split .f,.reject,.reject,instruction3,.reject,instruction80,.reject,instruction81,.restrictLastPruned [(76,.interval 7859 7881)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction16,.restrictLastPruned [(76,.interval 8342 8367)],instruction0,.restrictLastPruned [(76,.interval 8497 8522)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction82,.reject,instruction0,.restrictLastPruned [(76,.interval 9342 9372)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.restrictLastPruned [(76,.interval 9465 9495)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction46,.reject,instruction85,.restrictLastPruned [(76,.interval 9851 9883)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.restrictLastPruned [(76,.interval 10263 10298)],.split .f,.reject,.reject,instruction17,.reject,.splitPrime .q [5,3,37],.reject,instruction3,.restrictLastPruned [(76,.interval 11017 11056)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject]
def states41 : List Cell := [cell 23 3483 22095 7 6 [76],cell 23 3494 3486 7 4 [76],cell16,cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block41 : Covers states40 states41 :=
  Covers.ofReplay (code := steps41) (by rfl)

private def steps42 : List Step := [.reject,instruction24,.reject,instruction5,.restrictLastPruned [(76,.interval 11516 11558)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction86,.reject,instruction12,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(76,.interval 13159 13213)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction83,.restrictLastPruned [(76,.interval 13269 13323)],.split .f,.reject,.reject,instruction11,.reject,.splitPrime .q [7,3,23,17,3],.restrictLastPruned [(76,.interval 14582 14646)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [5,3,31],.restrictLastPruned [(76,.interval 15397 15468)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction87,.reject,instruction88,.reject,instruction3,.split .f,.cofactors [(76,169984127977975296451)],.restrictLastPruned [(76,.interval 18604 18603)],instruction0,.split .f,.cofactors [(76,172187214204220142860)],.restrictLastPruned [(76,.interval 19221 19220)],instruction1,.reject,instruction0,.split .f,.cofactors [(76,174411646253556252389)],.restrictLastPruned [(76,.interval 19877 19876)],instruction1,.split .f,.cofactors [(76,175906527595838457746)],.restrictLastPruned [(76,.interval 20336 20335)],instruction7,.reject,.splitPrime .q [31,3,5,7,3],.reject,instruction6,.reject,instruction28,.split .f,.cofactors [(76,187426619236782239390)],.restrictLastPruned [(76,.interval 24512 24511)],instruction89,.reject,instruction1,.reject,instruction90,.split .f,.cofactors [(76,197860441533320161227)],.restrictLastPruned [(76,.interval 29632 29632)],instruction1,.reject,instruction91,.split .f,.cofactors [(76,205334868776228224573)],.restrictLastPruned [(76,.interval 34511 34510)],instruction2,.reject,instruction8,.reject,instruction16,.split .f,.cofactors [(76,220916992767724268017)],.restrictLastPruned [(76,.interval 50775 50774)],instruction0,.split .f,.cofactors [(76,223597789685924649701)],.restrictLastPruned [(76,.interval 55004 55004)],instruction1,.split .f,.cofactors [(76,225398492264655746924)],.restrictLastPruned [(76,.interval 58221 58221)],instruction0,.reject,instruction13]
def states42 : List Cell := [cell 23 4007 4010 7 4 [76],cell 23 4022 4010 7 4 [76],cell16,cell4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block42 : Covers states41 states42 :=
  Covers.ofReplay (code := steps42) (by rfl)

private def steps43 : List Step := [.reject,instruction3,.split .f,.cofactors [(76,231786715418193901425)],.restrictLastPruned [(76,.interval 73037 73038)],instruction84,.reject,instruction1,.reject,.splitPrime .q [3,19,5,3],.split .f,.cofactors [(76,240198538188791362421)],.restrictLastPruned [(76,.interval 107731 107732)],.splitPrime .q [13,3,5,23,3,7],.reject,.splitPrime .q [3,11,29,3],.reject,instruction2,.reject,.reject,.reject,instruction44,.skip .q [3],instruction1,.restrictLastPruned [(76,.interval 22 28),(79,.interval 38 64)],.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(79,.interval 50 96)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.split .e,.reject,.split .f,.split .e,.cofactors [(80,10783220795138)],.restrictLastPruned [(80,.interval 329 332)],.split .e,.reject,.reject,.restrictLastPruned [(80,.interval 196 250)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(76,.interval 65 70)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(76,26773919074795),(79,27297237345101)],.restrictLastPruned [(76,.interval 48 47),(79,.interval 686 705)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(76,.interval 47 46),(79,.interval 561 588)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(76,.interval 45 45),(79,.interval 367 383)],.split .f,.reject,.split .e,.reject]
def states43 : List Cell := [cell 27 59 735 10 8 [79],cell 27 59 751 8 6 [79],cell 27 62 62 4 4 [71,76,79],cell21]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block43 : Covers states42 states43 :=
  Covers.ofReplay (code := steps43) (by rfl)

private def steps44 : List Step := [.split .e,.split .f,.reject,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(76,.interval 76 82)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(76,.interval 53 55)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(76,.interval 53 52)],.split .f,.split .e,.cofactors [(76,5678033855228301798),(79,5789015697204380811)],.restrictLastPruned [(76,.interval 50 49),(79,.interval 1976 1997)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(76,.interval 50 49),(79,.interval 1873 1876)],.split .f,.reject,.reject,.restrictLastPruned [(76,.interval 50 49),(79,.interval 1741 1761)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(76,.interval 67 136)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(76,.interval 229 262)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(76,.interval 90 103)],.split .e,.split .f,.reject,.reject,.reject,instruction4,.reject,instruction2,.split .e,.split .f,.reject,.split .f,.cofactors [(76,5064000374417856)],.restrictLastPruned [(76,.interval 14147 14172)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(76,.interval 145 179)],.split .e,.reject,.split .f,.reject,.reject]
def states44 : List Cell := [cell 27 107 327 6 4 [76],cell 27 107 335 6 4 [76],cell 27 107 347 6 4 [76],cell 27 118 110 4 4 [71,76],cell21]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block44 : Covers states43 states44 :=
  Covers.ofReplay (code := steps44) (by rfl)

private def steps45 : List Step := [.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(76,980257642926804)],.restrictLastPruned [(76,.interval 817 820)],.restrictLastPruned [(76,.interval 461 519)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction5,.split .e,.reject,.split .e,.split .f,.cofactors [(76,1095869225249735)],.restrictLastPruned [(76,.interval 1185 1192)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(76,.interval 627 642)],.restrictLastPruned [(76,.interval 559 573)],.split .e,.reject,.reject,instruction0,.split .e,.reject,.split .e,.reject,.split .f,.split .e,.cofactors [(76,254040686744176778)],.restrictLastPruned [(76,.interval 1674 1689)],.split .e,.restrictLastPruned [(76,.interval 1387 1393)],.restrictLastPruned [(76,.interval 1313 1329)],.split .e,.reject,.split .f,.reject,.reject,instruction2,.split .e,.reject,.split .e,.reject,.split .f,.split .e,.reject,.split .e,.cofactors [(76,52340009394732771643)],.split .e,.cofactors [(76,8845414237023193483579)],.split .e,.cofactors [(76,1494874698367900075096356)],.restrictLastPruned [(76,.interval 96255 96267)],.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(76,2133316855511615881314)],.restrictLastPruned [(76,.interval 8429 8430)],.split .f,.reject,.reject,.split .e,.split .f,.cofactors [(76,360518000693921209659196)],.restrictLastPruned [(76,.interval 6517 6517)],.split .f,.restrictLastPruned [(76,.interval 6430 6439)],.restrictLastPruned [(76,.interval 6288 6297)],.reject,instruction37,instruction0,.split .e,.restrictLastPruned [(75,.interval 40 44)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f]
def states45 : List Cell := [cell 35 39 42 6 5 [75,79],cell 35 39 42 6 6 [75,79],cell 35 46 42 4 4 [65,70,75,76,78,79],cell22]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block45 : Covers states44 states45 :=
  Covers.ofReplay (code := steps45) (by rfl)

private def steps46 : List Step := [.split .e,.cofactors [(75,24527150082278)],.split .e,.cofactors [(75,7085488720046004),(79,7271980822994551)],.split .e,.cofactors [(75,2047682092083676669),(79,2101577674253240475)],.restrictLastPruned [(75,.interval 38 37),(79,.interval 8902 8905)],.split .e,.restrictLastPruned [(75,.interval 35 34),(79,.interval 364 407)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(75,.interval 34 34),(79,.interval 316 349)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.restrictLastPruned [(75,.interval 49 68)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(76,.interval 784 838)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(76,.interval 259 289)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(76,.interval 195 215)],instruction3,.split .e,.reject,.split .f,.split .e,.cofactors [(76,178072803002645)],.restrictLastPruned [(76,.interval 533 536)],.restrictLastPruned [(76,.interval 335 400)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.split .f,.reject,.split .f,.cofactors [(75,1713265855823409)],.restrictLastPruned [(75,.interval 1505 1506)],.restrictLastPruned [(75,.interval 221 299)],.split .f,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject]
def states46 : List Cell := [cell 35 75 479 8 6 [75],cell 35 75 487 6 4 [75],cell 35 75 515 6 4 [75],cell 35 75 539 6 4 [75],cell 35 75 543 6 4 [75],cell 35 75 555 6 4 [75],cell 35 75 563 6 4 [75],cell 35 82 78 4 4 [70,75],cell22]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block46 : Covers states45 states46 :=
  Covers.ofReplay (code := steps46) (by rfl)

private def steps47 : List Step := [.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.split .e,.reject,.split .f,.split .e,.cofactors [(75,545158979962341)],.restrictLastPruned [(75,.interval 752 759)],.split .e,.restrictLastPruned [(75,.interval 652 663)],.split .f,.reject,.reject,.restrictLastPruned [(75,.interval 512 522)],instruction0,.split .e,.reject,.split .f,.split .e,.reject,.split .e,.cofactors [(75,190739023823531823)],.restrictLastPruned [(75,.interval 3577 3594)],.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(75,1220169293057545739)],.restrictLastPruned [(75,.interval 2345 2346)],.restrictLastPruned [(75,.interval 1183 1239)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,.reject,instruction44,.skip .q [3],instruction2,.split .e,.restrictLastPruned [(75,.interval 87 105)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(75,.interval 80 81)]]
def states47 : List Cell := [cell 39 47 163 6 5 [75],cell 39 47 50 6 6 [75,77],cell 39 58 50 4 4 [66,68,69,71,75,77],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block47 : Covers states46 states47 :=
  Covers.ofReplay (code := steps47) (by rfl)

private def steps48 : List Step := [.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(75,54936667717233316),(77,55664337405592738)],.restrictLastPruned [(75,.interval 70 69),(77,.interval 915 918)],.split .f,.restrictLastPruned [(75,.interval 70 69),(77,.interval 817 822)],.restrictLastPruned [(75,.interval 69 68),(77,.interval 719 724)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.restrictLastPruned [(71,.interval 31 34)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction3,.restrictLastPruned [(71,.interval 33 36)],instruction0,.restrictLastPruned [(71,.interval 39 44)],.split .e,.reject,.reject,instruction1,.restrictLastPruned [(71,.interval 43 49)],instruction0,.reject,instruction4,.reject,instruction2,.restrictLastPruned [(71,.interval 55 67)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(71,.interval 64 80)],.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction5,.restrictLastPruned [(71,.interval 77 102)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(71,.interval 88 121)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction8,.restrictLastPruned [(71,.interval 95 134)],.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(71,.interval 104 153)],.split .e,.reject,.split .e,.split .f,.reject]
def states48 : List Cell := [cell 39 195 215 7 6 [71],cell 39 195 215 8 4 [71],cell 39 195 227 4 4 [71],cell 39 195 263 4 4 [71],cell 39 195 267 4 4 [71],cell 39 195 275 4 4 [71],cell 39 195 279 4 4 [71],cell 39 195 291 4 4 [71],cell 39 195 303 4 4 [71],cell 39 202 198 4 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block48 : Covers states47 states48 :=
  Covers.ofReplay (code := steps48) (by rfl)

private def steps49 : List Step := [.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(71,.interval 110 168)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(71,.interval 115 179)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction23,.restrictLastPruned [(71,.interval 122 196)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction4,.split .e,.restrictLastPruned [(71,.interval 254 257)],.restrictLastPruned [(71,.interval 143 150)],.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(71,.interval 277 280)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 150 157)]]
def states49 : List Cell := [cell 39 275 303 6 4 [71],cell 39 275 315 6 4 [71],cell 39 278 278 4 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block49 : Covers states48 states49 :=
  Covers.ofReplay (code := steps49) (by rfl)

private def steps50 : List Step := [.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction27,.split .e,.restrictLastPruned [(71,.interval 285 289)],.restrictLastPruned [(71,.interval 152 160)],.split .e,.reject,.reject,instruction1,.reject,instruction3,.split .e,.restrictLastPruned [(71,.interval 340 345)],.restrictLastPruned [(71,.interval 167 176)],.split .e,.reject,.split .f,.reject,.reject,instruction5,.split .e,.restrictLastPruned [(71,.interval 372 377)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 174 184)],instruction0,.reject,instruction10,.split .e,.restrictLastPruned [(71,.interval 433 439)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 186 198)],.split .e,.split .f,.reject,.reject,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(71,.interval 714 726)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 224 241)],.split .e,.reject,.reject,instruction22,.split .e,.restrictLastPruned [(71,.interval 740 754)],.restrictLastPruned [(71,.interval 227 244)],.split .e,.reject,.reject,instruction20,.reject,instruction0,.split .e,.restrictLastPruned [(71,.interval 1231 1262)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 258 281)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(71,.interval 1948 2017)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject]
def states50 : List Cell := [cell 39 479 4007 5 6 [71],cell 39 479 482 6 4 [71],cell 39 482 482 4 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block50 : Covers states49 states50 :=
  Covers.ofReplay (code := steps50) (by rfl)

private def steps51 : List Step := [.reject,.restrictLastPruned [(71,.interval 280 306)],.split .e,.reject,.split .f,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(71,.interval 7520 7525)],.restrictLastPruned [(71,.interval 313 347)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.reject,instruction0,.split .e,.reject,.restrictLastPruned [(71,.interval 333 371)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.reject,.restrictLastPruned [(71,.interval 339 378)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction19,.reject,instruction21,.split .e,.reject,.restrictLastPruned [(71,.interval 357 400)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction25,.reject,instruction3,.split .e,.reject,.restrictLastPruned [(71,.interval 415 474)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction17,.split .e,.reject,.restrictLastPruned [(71,.interval 424 487)],.split .e,.reject,.reject,.split .e,.reject,.reject]
def states51 : List Cell := [cell 39 675 887 6 4 [71],cell 39 675 903 6 4 [71],cell 39 675 975 6 4 [71],cell 39 694 678 4 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block51 : Covers states50 states51 :=
  Covers.ofReplay (code := steps51) (by rfl)

private def steps52 : List Step := [.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.split .e,.reject,.restrictLastPruned [(71,.interval 440 508)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction2,.split .e,.reject,.restrictLastPruned [(71,.interval 450 521)],.split .e,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction26,.split .e,.reject,.restrictLastPruned [(71,.interval 459 534)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction5,.reject,instruction12,.reject,instruction0,.reject,instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 587 588)],.restrictLastPruned [(71,.interval 499 502)],instruction31,.reject,instruction0,.reject,instruction32,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 630 632)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 530 534)],.split .e,.split .f,.reject,.reject,.reject,instruction7,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 676 678)],.restrictLastPruned [(71,.interval 562 566)],.split .e,.reject,.split .f,.reject,.reject,instruction9,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 708 709)],.restrictLastPruned [(71,.interval 584 588)],instruction18,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 713 715)],.restrictLastPruned [(71,.interval 588 591)],instruction0,.reject,instruction2,.split .e]
def states52 : List Cell := [cell 39 887 890 5 4 [71],cell 39 887 890 6 4 [71],cell 39 898 890 4 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block52 : Covers states51 states52 :=
  Covers.ofReplay (code := steps52) (by rfl)

private def steps53 : List Step := [.reject,.split .e,.restrictLastPruned [(71,.interval 740 742)],.restrictLastPruned [(71,.interval 606 610)],instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction29,.reject,instruction30,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 872 874)],.restrictLastPruned [(71,.interval 691 697)],instruction38,.reject,instruction0,.reject,instruction2,.reject,instruction41,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 945 947)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 737 742)],instruction1,.reject,instruction42,.reject,instruction3,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1061 1064)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 805 812)],.split .e,.reject,.reject,instruction39,.reject,instruction10,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1124 1127)],.restrictLastPruned [(71,.interval 841 849)],instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1149 1152)],.restrictLastPruned [(71,.interval 855 863)],instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1174 1178)],.restrictLastPruned [(71,.interval 869 877)],.split .e,.split .f,.reject,.reject,.reject,instruction3,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1183 1186)],.restrictLastPruned [(71,.interval 874 882)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1309 1313)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 941 950)],.split .e,.reject,.reject,instruction3,.reject,instruction12,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1378 1382)],.restrictLastPruned [(71,.interval 976 985)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.split .e,.reject]
def states53 : List Cell := [cell 39 1235 1238 6 4 [71],cell 39 1238 1238 4 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block53 : Covers states52 states53 :=
  Covers.ofReplay (code := steps53) (by rfl)

private def steps54 : List Step := [.split .e,.restrictLastPruned [(71,.interval 1398 1403)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 986 996)],.split .e,.reject,.reject,instruction49,.reject,instruction9,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1472 1477)],.restrictLastPruned [(71,.interval 1022 1033)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 1539 1544)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1054 1065)],.split .e,.split .f,.reject,.reject,.reject,instruction6,.reject,.split .e,.reject,instruction2,.split .e,.restrictLastPruned [(71,.interval 1598 1603)],.restrictLastPruned [(71,.interval 1081 1093)],instruction1,.split .e,.restrictLastPruned [(71,.interval 1634 1639)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1097 1110)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,instruction50,.split .e,.restrictLastPruned [(71,.interval 1646 1652)],.restrictLastPruned [(71,.interval 1103 1115)],instruction0,.split .e,.restrictLastPruned [(71,.interval 1723 1728)],.restrictLastPruned [(71,.interval 1137 1150)],instruction4,.reject,instruction43,.split .e,.restrictLastPruned [(71,.interval 1790 1796)],.restrictLastPruned [(71,.interval 1166 1179)],.split .e,.reject,.reject,instruction45,.reject,instruction51,.split .e,.restrictLastPruned [(71,.interval 1919 1925)],.restrictLastPruned [(71,.interval 1219 1234)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction34,.reject,instruction8,.split .e,.restrictLastPruned [(71,.interval 2060 2067)],.restrictLastPruned [(71,.interval 1274 1290)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction24,.split .e,.restrictLastPruned [(71,.interval 2127 2134)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1300 1316)],.split .e,.reject,.split .f,.reject,.reject]
def states54 : List Cell := [cell 39 1455 2627 8 4 [71],cell 39 1466 1458 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block54 : Covers states53 states54 :=
  Covers.ofReplay (code := steps54) (by rfl)

private def steps55 : List Step := [.split .e,.reject,.reject,instruction16,.split .e,.restrictLastPruned [(71,.interval 2179 2187)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1319 1336)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction13,.reject,instruction3,.reject,instruction0,.split .e,.restrictLastPruned [(71,.interval 2405 2414)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1399 1418)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,instruction47,.reject,instruction0,.split .e,.restrictLastPruned [(71,.interval 2530 2540)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1440 1460)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction53,.reject,instruction48,.reject,instruction54,.split .e,.restrictLastPruned [(71,.interval 2860 2872)],.restrictLastPruned [(71,.interval 1541 1565)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(71,.interval 3021 3034)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1587 1611)],instruction52,.reject,instruction1,.split .e,.restrictLastPruned [(71,.interval 3195 3209)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1633 1660)],.split .e,.reject,.split .f,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction7,.split .e,.restrictLastPruned [(71,.interval 3320 3335)],.split .f,.reject,.reject,.split .f,.reject,.reject]
def states55 : List Cell := [cell 39 1659 6663 7 4 [71],cell 39 1659 1662 8 4 [71],cell 39 1678 1662 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block55 : Covers states54 states55 :=
  Covers.ofReplay (code := steps55) (by rfl)

private def steps56 : List Step := [.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1665 1692)],instruction55,.split .e,.restrictLastPruned [(71,.interval 3486 3502)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1706 1735)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(71,.interval 3741 3759)],.restrictLastPruned [(71,.interval 1765 1795)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction56,.reject,instruction0,.split .e,.restrictLastPruned [(71,.interval 4250 4273)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1871 1905)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(71,.interval 4346 4369)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1889 1924)],.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(71,.interval 4395 4419)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 1898 1933)],.split .e,.reject,.reject,instruction60,.reject,instruction0,.reject,instruction57,.reject,instruction46,.split .e,.restrictLastPruned [(71,.interval 5458 5492)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 2073 2114)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction8,.reject,instruction0,.split .e,.restrictLastPruned [(71,.interval 6160 6202)],.split .f,.reject,.reject,.split .f]
def states56 : List Cell := [cell 39 1875 12395 7 5 [71],cell 39 1875 12395 7 6 [71],cell 39 1875 1878 8 4 [71],cell 39 1882 1878 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block56 : Covers states55 states56 :=
  Covers.ofReplay (code := steps56) (by rfl)

private def steps57 : List Step := [.reject,.reject,.restrictLastPruned [(71,.interval 2167 2212)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction28,.reject,instruction10,.split .e,.restrictLastPruned [(71,.interval 6619 6667)],.restrictLastPruned [(71,.interval 2221 2268)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction61,.split .e,.restrictLastPruned [(71,.interval 6923 6975)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 2254 2303)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction4,.split .e,.restrictLastPruned [(71,.interval 7999 8066)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 2357 2410)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction6,.split .e,.restrictLastPruned [(71,.interval 8425 8499)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 2393 2448)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction62,.reject,instruction3,.split .e,.split .f,.cofactors [(71,362962181471987105963)],.restrictLastPruned [(71,.interval 9592 9591)],.restrictLastPruned [(71,.interval 2478 2537)],.split .e,.reject,.reject,.split .e,.reject,.reject]
def states57 : List Cell := [cell 39 1983 5063 8 4 [71],cell 39 1994 1986 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block57 : Covers states56 states57 :=
  Covers.ofReplay (code := steps57) (by rfl)

private def steps58 : List Step := [.split .e,.reject,.reject,instruction63,.split .e,.split .f,.cofactors [(71,371834789898310773603)],.restrictLastPruned [(71,.interval 10185 10184)],.restrictLastPruned [(71,.interval 2516 2577)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.split .f,.cofactors [(71,390067006943259811974)],.restrictLastPruned [(71,.interval 11591 11591)],.restrictLastPruned [(71,.interval 2594 2658)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction1,.split .e,.split .f,.cofactors [(71,405765856743765822758)],.restrictLastPruned [(71,.interval 13063 13062)],.restrictLastPruned [(71,.interval 2661 2729)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction11,.split .e,.split .f,.cofactors [(71,408961631921945186485)],.restrictLastPruned [(71,.interval 13399 13398)],.restrictLastPruned [(71,.interval 2675 2743)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.split .f,.cofactors [(71,425224590501170527994)],.restrictLastPruned [(71,.interval 15351 15350)],.restrictLastPruned [(71,.interval 2745 2816)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e]
def states58 : List Cell := [cell 39 2063 5595 9 4 [71],cell 39 2063 5595 10 4 [71],cell 39 2063 5603 8 4 [71],cell 39 2066 2066 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block58 : Covers states57 states58 :=
  Covers.ofReplay (code := steps58) (by rfl)

private def steps59 : List Step := [.reject,.reject,.split .e,.reject,.reject,instruction24,.split .e,.split .f,.cofactors [(71,428534518086734028202)],.restrictLastPruned [(71,.interval 15806 15805)],.restrictLastPruned [(71,.interval 2759 2831)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction7,.reject,instruction1,.split .e,.split .f,.cofactors [(71,455714524310221031278)],.restrictLastPruned [(71,.interval 20612 20611)],.restrictLastPruned [(71,.interval 2876 2955)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction9,.reject,instruction1,.reject,instruction16,.split .e,.split .f,.cofactors [(71,480539854814595079614)],.restrictLastPruned [(71,.interval 27799 27799)],.split .e,.restrictLastPruned [(71,.interval 3061 3068)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 2983 2998)],instruction64,.split .e,.split .f,.cofactors [(71,491484088328242712705)],.restrictLastPruned [(71,.interval 32576 32576)],.split .e,.restrictLastPruned [(71,.interval 3111 3119)],.restrictLastPruned [(71,.interval 3031 3046)],instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.split .e,.split .f,.cofactors [(71,545048931285471025948)],.restrictLastPruned [(71,.interval 146134 146165)],.split .e,.restrictLastPruned [(71,.interval 3360 3369)],.restrictLastPruned [(71,.interval 3267 3284)],.split .f,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction15,.reject,instruction18,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 3555 3564)],.restrictLastPruned [(71,.interval 3451 3470)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject]
def states59 : List Cell := [cell 39 2235 6935 11 6 [71],cell 39 2235 6935 12 4 [71],cell 39 2235 6939 10 4 [71],cell 39 2246 2238 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block59 : Covers states58 states59 :=
  Covers.ofReplay (code := steps59) (by rfl)

private def steps60 : List Step := [.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction5,.reject,instruction65,.reject,instruction1,.reject,instruction66,.reject,instruction13,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 4067 4078)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 3931 3955)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction14,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 4166 4178)],.restrictLastPruned [(71,.interval 4024 4048)],.split .e,.reject,.split .f,.reject,.reject,instruction4,.reject,instruction35,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 4376 4389)],.restrictLastPruned [(71,.interval 4219 4246)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction36,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 4459 4472)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 4296 4324)],.split .e,.reject,.split .f,.reject,.reject,instruction67,.reject,instruction0,.reject,instruction28,.reject,instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 4908 4923)],.restrictLastPruned [(71,.interval 4712 4744)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 5039 5055)],.split .f,.reject,.reject,.split .f,.reject]
def states60 : List Cell := [cell 39 2463 10103 9 6 [71],cell 39 2463 2466 10 4 [71],cell 39 2474 2466 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block60 : Covers states59 states60 :=
  Covers.ofReplay (code := steps60) (by rfl)

private def steps61 : List Step := [.reject,.restrictLastPruned [(71,.interval 4833 4867)],instruction68,.reject,instruction7,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 5355 5373)],.restrictLastPruned [(71,.interval 5122 5160)],.split .e,.split .f,.reject,.reject,.reject,instruction69,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 5544 5562)],.restrictLastPruned [(71,.interval 5295 5335)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 5953 5974)],.restrictLastPruned [(71,.interval 5667 5713)],.split .e,.reject,.split .f,.reject,.reject,instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 6041 6062)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 5747 5793)],.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 6222 6245)],.restrictLastPruned [(71,.interval 5910 5960)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 6364 6387)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 6038 6090)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject]
def states61 : List Cell := [cell 39 2595 12179 11 6 [71],cell 39 2595 12179 12 4 [71],cell 39 2602 2598 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block61 : Covers states60 states61 :=
  Covers.ofReplay (code := steps61) (by rfl)

private def steps62 : List Step := [.reject,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 6462 6485)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 6126 6179)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction70,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 6931 6958)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 6546 6606)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction71,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 7158 7186)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 6748 6811)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction35,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 8271 8307)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(71,.interval 7779 7811)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 7729 7762)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction58,.reject,instruction13,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 8735 8775)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(71,.interval 8188 8222)],.restrictLastPruned [(71,.interval 8132 8168)],.split .f,.reject,.reject,instruction72]
def states62 : List Cell := [cell 39 2763 2766 6 4 [71],cell 39 2798 2766 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block62 : Covers states61 states62 :=
  Covers.ofReplay (code := steps62) (by rfl)

private def steps63 : List Step := [.reject,instruction34,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 9905 9955)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(71,.interval 9207 9250)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 9138 9181)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction73,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 11247 11309)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(71,.interval 10356 10408)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 10268 10322)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 11502 11566)],.split .e,.restrictLastPruned [(71,.interval 10571 10626)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 10480 10536)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 11633 11699)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(71,.interval 10682 10737)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 10588 10645)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.reject]
def states63 : List Cell := [cell 39 2878 2870 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block63 : Covers states62 states63 :=
  Covers.ofReplay (code := steps63) (by rfl)

private def steps64 : List Step := [instruction15,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(71,.interval 12943 13022)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(71,.interval 11776 11842)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 11663 11730)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(71,602221037762533373896504)],.restrictLastPruned [(71,.interval 13270 13269)],.split .e,.restrictLastPruned [(71,.interval 12047 12115)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 11927 11998)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction59,.split .e,.reject,.split .e,.split .f,.cofactors [(71,605548791157448750687955)],.restrictLastPruned [(71,.interval 13439 13438)],.split .e,.restrictLastPruned [(71,.interval 12186 12256)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 12064 12136)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction74,.split .e,.reject,.split .e,.split .f,.cofactors [(71,615614837361518244359030)],.restrictLastPruned [(71,.interval 13970 13969)],.split .e,.restrictLastPruned [(71,.interval 12621 12695)],.split .f,.reject]
def states64 : List Cell := [cell 39 2919 25275 11 6 [71],cell 39 2919 25319 11 4 [71],cell 39 2919 25343 11 4 [71],cell 39 2919 25347 11 4 [71],cell 39 2919 2922 12 4 [71],cell 39 2942 2922 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block64 : Covers states63 states64 :=
  Covers.ofReplay (code := steps64) (by rfl)

private def steps65 : List Step := [.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 12490 12567)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction9,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(71,653600773925321211617205)],.restrictLastPruned [(71,.interval 16284 16284)],.split .e,.split .f,.cofactors [(71,235948073892503054040399169)],.restrictLastPruned [(71,.interval 14480 14479)],.split .f,.restrictLastPruned [(71,.interval 14402 14406)],.restrictLastPruned [(71,.interval 14308 14312)],instruction0,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(71,664258894863300490343902)],.restrictLastPruned [(71,.interval 17040 17039)],.split .e,.split .f,.cofactors [(71,239795626109292911942043325)],.restrictLastPruned [(71,.interval 15074 15074)],.split .f,.restrictLastPruned [(71,.interval 14989 14994)],.restrictLastPruned [(71,.interval 14888 14893)],instruction0,.reject,instruction2,.split .e,.reject,.split .e,.split .f,.cofactors [(71,675046837158082281989908)],.restrictLastPruned [(71,.interval 17862 17861)],.split .e,.split .f,.cofactors [(71,243690043477271845860040632)],.restrictLastPruned [(71,.interval 15714 15713)],.split .f,.restrictLastPruned [(71,.interval 15621 15626)],.restrictLastPruned [(71,.interval 15512 15517)],instruction75,.split .e,.reject,.split .e,.split .f,.cofactors [(71,685965650747674430200767)],.restrictLastPruned [(71,.interval 18760 18759)],.split .e,.split .f,.cofactors [(71,247631705021160352966940920)],.restrictLastPruned [(71,.interval 16405 16404)],.split .f,.restrictLastPruned [(71,.interval 16302 16308)],.restrictLastPruned [(71,.interval 16185 16190)],instruction76,.split .e,.reject,.split .e,.split .f,.cofactors [(71,708200112706560127307587)],.restrictLastPruned [(71,.interval 20829 20828)],.split .e,.split .f,.cofactors [(71,255658284368198932907142289)],.restrictLastPruned [(71,.interval 17965 17964)],.split .f,.restrictLastPruned [(71,.interval 17840 17847)],.restrictLastPruned [(71,.interval 17702 17708)],instruction36,.split .e,.reject,.split .e,.split .f,.cofactors [(71,730970764816976156462179)],.restrictLastPruned [(71,.interval 23365 23364)],.split .e,.split .f,.cofactors [(71,263878426878776059021016188)],.restrictLastPruned [(71,.interval 19821 19820)],.split .f,.restrictLastPruned [(71,.interval 19666 19674)],.restrictLastPruned [(71,.interval 19500 19509)],instruction77,.reject,instruction5]
def states65 : List Cell := [cell 39 3087 3090 6 4 [71],cell 39 3098 3090 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block65 : Covers states64 states65 :=
  Covers.ofReplay (code := steps65) (by rfl)

private def steps66 : List Step := [.split .e,.reject,.split .e,.split .f,.cofactors [(71,770136642900588992141959)],.restrictLastPruned [(71,.interval 29159 29158)],.split .e,.split .f,.cofactors [(71,278017200675766810482971192)],.restrictLastPruned [(71,.interval 23840 23839)],.split .f,.restrictLastPruned [(71,.interval 23610 23622)],.restrictLastPruned [(71,.interval 23378 23390)],instruction0,.reject,instruction2,.split .e,.reject,.split .e,.split .f,.cofactors [(71,790299514272420695459981)],.restrictLastPruned [(71,.interval 33196 33195)],.split .e,.split .f,.cofactors [(71,285295941543404633380159991)],.restrictLastPruned [(71,.interval 26472 26471)],.split .f,.restrictLastPruned [(71,.interval 26185 26200)],.restrictLastPruned [(71,.interval 25903 25918)],.split .e,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction8,.split .e,.reject,.split .e,.split .f,.cofactors [(71,802585717703061891792450)],.restrictLastPruned [(71,.interval 36169 36169)],.split .e,.split .f,.cofactors [(71,289731227042653945524002017)],.restrictLastPruned [(71,.interval 28329 28328)],.split .f,.restrictLastPruned [(71,.interval 27998 28015)],.split .e,.reject,.reject,.restrictLastPruned [(71,.interval 27679 27696)],.split .e,.reject,.reject,instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(71,819189489713523022931140)],.restrictLastPruned [(71,.interval 41026 41025)],.split .e,.split .f,.cofactors [(71,295725142872435417075306170)],.restrictLastPruned [(71,.interval 31224 31223)],.split .f,.restrictLastPruned [(71,.interval 30818 30840)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(71,.interval 30436 30457)],.split .e,.reject,.reject,instruction78,.reject,instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(71,844576528869287831451824)],.restrictLastPruned [(71,.interval 51208 51208)],.split .e,.split .f,.cofactors [(71,304889793878913705102960987)],.restrictLastPruned [(71,.interval 36791 36791)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(71,.interval 36222 36252)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(71,.interval 35702 35732)],instruction79,.split .e,.reject,.split .e,.split .f,.cofactors [(71,853168556423187636349845)],.restrictLastPruned [(71,.interval 55776 55776)],.split .e,.split .f,.cofactors [(71,307991492091391209404706578)],.restrictLastPruned [(71,.interval 39091 39091)],.split .f,.restrictLastPruned [(71,.interval 38446 38480)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject]
def states66 : List Cell := [cell 39 3167 3170 12 6 [71],cell 39 3194 3170 6 4 [71],cell1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block66 : Covers states65 states66 :=
  Covers.ofReplay (code := steps66) (by rfl)

private def steps67 : List Step := [.restrictLastPruned [(71,.interval 37864 37898)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction0,.reject,instruction2,.split .e,.reject,.split .e,.split .f,.cofactors [(71,919716005072918267544306)],.restrictLastPruned [(71,.interval 161624 161635)],.split .e,.split .f,.cofactors [(71,332014937224326611248456596)],.restrictLastPruned [(71,.interval 72258 72260)],.split .f,.split .e,.cofactors [(71,119857295794841765595576618281)],.restrictLastPruned [(71,.interval 70011 70021)],.split .e,.restrictLastPruned [(71,.interval 68284 68285)],.restrictLastPruned [(71,.interval 68174 68186)],instruction1,.reject,instruction3,.split .e,.reject,.split .e,.split .f,.cofactors [(71,938101132788358252884413)],.restrictLastPruned [(71,.interval 319546 319593)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.split .f,.cofactors [(71,338651917542814127134826191)],.restrictLastPruned [(71,.interval 92751 92754)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(71,122253243759917140278631860927)],.restrictLastPruned [(71,.interval 89052 89069)],.split .e,.restrictLastPruned [(71,.interval 86304 86306)],.restrictLastPruned [(71,.interval 86129 86149)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction80,.reject,instruction81,.split .e,.reject,.split .e,.reject,.split .e,.split .f,.cofactors [(71,352223891564845547210140922)],.restrictLastPruned [(71,.interval 210278 210297)],.split .f,.split .e,.cofactors [(71,127152722435417004601822498447)],.split .e,.cofactors [(71,45902131826201089015619912136550)],.restrictLastPruned [(71,.interval 191903 191904)],.split .e,.restrictLastPruned [(71,.interval 179821 179834)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(71,.interval 179138 179152)],.restrictLastPruned [(71,.interval 179064 179080)],.reject,.splitPrime .p [5,3],.skip .q [5,3],instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.reject,instruction2,.reject,.reject,instruction37,instruction3,.restrictLastPruned [(70,.interval 48 53),(71,.interval 73 87)],.split .e,.reject,.split .f]
def states67 : List Cell := [cell 59 63 99 6 5 [70],cell 59 63 99 6 6 [70],cell 59 63 107 4 4 [70],cell 59 63 147 4 4 [71],cell 59 63 167 4 4 [71],cell 59 74 66 4 4 [67,70,71,72],cell17]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block67 : Covers states66 states67 :=
  Covers.ofReplay (code := steps67) (by rfl)

private def steps68 : List Step := [.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.split .f,.reject,.split .f,.cofactors [(71,14411041964710150),(72,14512173324499262)],.restrictLastPruned [(71,.interval 135 134),(72,.interval 2451 2453)],.split .f,.split .e,.cofactors [(71,8848901358327438),(72,8910999673577565)],.restrictLastPruned [(71,.interval 127 126),(72,.interval 1101 1101)],.restrictLastPruned [(71,.interval 115 116),(72,.interval 596 642)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(71,.interval 164 237)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction4,.restrictLastPruned [(70,.interval 99 118)],.split .e,.reject,.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(70,.interval 153 162)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(70,37273137497545709),(71,37538430080324219)],.restrictLastPruned [(70,.interval 135 134),(71,.interval 3068 3081)],.split .e,.restrictLastPruned [(70,.interval 130 129),(71,.interval 1634 1670)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(70,.interval 128 128),(71,.interval 1438 1469)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(70,.interval 187 262)],.split .e,.reject,.split .f,.reject,.split .e]
def states68 : List Cell := [cell 59 123 379 7 6 [70],cell 59 123 379 8 6 [70],cell 59 123 383 4 4 [70],cell 59 123 387 4 4 [70],cell 59 123 399 4 4 [70],cell 59 123 423 4 4 [70],cell 59 123 451 4 4 [70],cell 59 123 483 4 4 [70],cell 59 123 487 4 4 [70],cell 59 123 491 4 4 [70],cell 59 134 126 4 4 [67,70],cell17]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block68 : Covers states67 states68 :=
  Covers.ofReplay (code := steps68) (by rfl)

private def steps69 : List Step := [.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(70,.interval 379 414)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(70,.interval 256 277)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(70,.interval 552 621)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(70,.interval 324 357)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .f,.split .e]
def states69 : List Cell := [cell 59 143 699 7 5 [70],cell 59 143 699 8 5 [70],cell 59 143 699 6 6 [70],cell 59 146 146 4 4 [67,70],cell17]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block69 : Covers states68 states69 :=
  Covers.ofReplay (code := steps69) (by rfl)

private def steps70 : List Step := [.reject,.reject,.reject,instruction5,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(70,.interval 2475 2500)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(70,.interval 662 700)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(70,.interval 597 629)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction8,.split .e,.reject,.split .f,.split .e,.cofactors [(70,298547575176889620)],.restrictLastPruned [(70,.interval 7158 7236)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(70,2364496922248497658805)],.restrictLastPruned [(70,.interval 5395 5394)],.restrictLastPruned [(70,.interval 3721 3781)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.reject,.reject,.splitPrime .p [3,5],.skip .q [3,5],instruction0,.restrictLastPruned [(71,.interval 153 214)],.split .e,.reject,.split .f,.reject,.reject,.split .e]
def states70 : List Cell := [cell 63 75 335 5 4 [71],cell 63 75 335 6 4 [71],cell 63 75 395 4 4 [71],cell 63 75 399 4 4 [71],cell 63 82 78 4 4 [65,67,70,71],cell23]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block70 : Covers states69 states70 :=
  Covers.ofReplay (code := steps70) (by rfl)

private def steps71 : List Step := [.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(71,.interval 352 355)],.split .f,.reject,.reject,.restrictLastPruned [(71,.interval 253 306)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.reject,instruction4,.restrictLastPruned [(70,.interval 125 155)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(70,.interval 177 239)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.split .e,.restrictLastPruned [(70,.interval 477 549)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject]
def states71 : List Cell := [cell 63 123 1019 5 6 [70],cell 63 123 1043 5 4 [70],cell 63 123 1047 5 4 [70],cell 63 123 1051 5 4 [70],cell 63 123 1079 5 4 [70],cell 63 123 126 6 4 [70],cell 63 134 126 4 4 [67,70],cell23]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block71 : Covers states70 states71 :=
  Covers.ofReplay (code := steps71) (by rfl)

private def steps72 : List Step := [.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(70,.interval 312 349)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(70,.interval 1537 1552)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(70,.interval 654 684)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(70,.interval 569 593)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.split .e,.reject,.split .f,.split .e,.cofactors [(70,180305232056509180)],.restrictLastPruned [(70,.interval 1379 1381)],.split .e,.restrictLastPruned [(70,.interval 1162 1169)],.split .f,.reject,.reject,.restrictLastPruned [(70,.interval 1077 1084)],instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,.reject,instruction44,.skip .q [3],instruction1,.reject,instruction0]
def states72 : List Cell := [cell 75 87 90 4 4 [67],cell 75 94 90 4 4 [67],cell 82 78 82 4 4 [61,62,63,65,66,67,68,69,70,71]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block72 : Covers states71 states72 :=
  Covers.ofReplay (code := steps72) (by rfl)

private def steps73 : List Step := [.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction27,.reject,instruction1,.reject,instruction3,.reject,instruction5,.reject,instruction0,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction22,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,instruction21,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction25,.reject,instruction3,.reject,.reject,instruction37,instruction0,.restrictLastPruned [(69,.interval 106 120)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction4,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(69,.interval 375 421)]]
def states73 : List Cell := [cell 83 119 751 5 4 [69],cell 83 119 759 5 4 [69],cell 83 119 767 5 4 [69],cell 83 119 779 5 4 [69],cell 83 119 795 5 4 [69],cell 83 119 811 5 4 [69],cell 83 119 839 5 4 [69],cell 83 119 843 5 4 [69],cell 83 119 122 6 4 [69],cell 83 122 122 4 4 [66,67,69],cell12]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block73 : Covers states72 states73 :=
  Covers.ofReplay (code := steps73) (by rfl)

private def steps74 : List Step := [.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(69,.interval 304 336)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.reject,instruction0,.reject,instruction1,.split .e,.reject,.split .f,.split .e,.cofactors [(69,965434513427068157)],.restrictLastPruned [(69,.interval 3729 3734)],.split .e,.restrictLastPruned [(69,.interval 2259 2287)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(69,.interval 2118 2145)],.split .f,.reject,.reject,instruction5,.split .e,.reject,.split .f,.reject,.split .e,.split .f,.cofactors [(69,5750499331506435930754)],.restrictLastPruned [(69,.interval 16098 16106)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(69,.interval 11585 11634)],.split .e,.reject,.reject,.restrictLastPruned [(69,.interval 10930 10978)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction27,.reject,instruction1,.reject,instruction3]
def states74 : List Cell := [cell 83 303 306 4 4 [67],cell 83 314 306 4 4 [67],cell12]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block74 : Covers states73 states74 :=
  Covers.ofReplay (code := steps74) (by rfl)

private def steps75 : List Step := [.reject,instruction5,.reject,instruction0,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction22,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,instruction21,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction25,.reject,instruction3,.reject,instruction17,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction26,.reject,instruction5,.reject,instruction12,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.reject,instruction7,.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,instruction18,.reject,instruction0,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction29,.reject,instruction30,.reject,instruction0,.reject,instruction38,.reject,instruction0,.reject,instruction2,.reject,instruction41,.reject,instruction1,.reject,instruction42,.reject,instruction3]
def states75 : List Cell := [cell 83 1083 1086 4 4 [67],cell 83 1094 1086 4 4 [67],cell12]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block75 : Covers states74 states75 :=
  Covers.ofReplay (code := steps75) (by rfl)

private def steps76 : List Step := [.reject,instruction39,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction12,.reject,instruction0,.reject,instruction1,.reject,instruction49,.reject,instruction9,.reject,instruction1,.reject,instruction0,.reject,instruction6,.reject,instruction2,.reject,instruction1,.reject,instruction50,.reject,instruction0,.reject,instruction4,.reject,instruction43,.reject,instruction45,.reject,instruction51,.reject,instruction34,.reject,instruction8,.reject,instruction24,.reject,instruction16,.reject,instruction0,.reject,instruction13,.reject,instruction3,.reject,instruction0,.reject,instruction47,.reject,instruction0,.reject,instruction53,.reject,instruction48,.reject,instruction54,.reject,instruction1,.reject,instruction52,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction7,.reject,instruction55,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction56,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction60,.reject,instruction0,.reject,instruction57,.reject,instruction46,.reject,instruction8,.reject,instruction0,.reject,instruction28,.reject,instruction10,.reject,instruction61,.reject,instruction0,.reject,instruction4]
def states76 : List Cell := [cell 83 1943 1946 4 4 [67],cell 83 1954 1946 4 4 [67],cell12]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block76 : Covers states75 states76 :=
  Covers.ofReplay (code := steps76) (by rfl)

private def steps77 : List Step := [.reject,instruction6,.reject,instruction62,.reject,instruction3,.reject,instruction63,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction1,.reject,instruction24,.reject,instruction7,.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,instruction16,.reject,instruction64,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.reject,instruction2,.reject,instruction15,.reject,instruction18,.reject,instruction5,.reject,instruction65,.reject,instruction1,.reject,instruction66,.reject,instruction13,.reject,instruction14,.reject,instruction4,.reject,instruction35,.reject,instruction36,.reject,instruction67,.reject,instruction0,.reject,instruction28,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction68,.reject,instruction7,.reject,instruction69,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction70,.reject,instruction1,.reject,instruction3,.reject,instruction71,.reject,instruction35,.reject,instruction58,.reject,instruction13,.reject,instruction72,.reject,instruction34,.reject,instruction73,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction15]
def states77 : List Cell := [cell 83 2879 2882 4 4 [67],cell 83 2894 2882 4 4 [67],cell12]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block77 : Covers states76 states77 :=
  Covers.ofReplay (code := steps77) (by rfl)

private def steps78 : List Step := [.reject,instruction0,.reject,instruction1,.reject,instruction59,.reject,instruction74,.reject,instruction9,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction75,.reject,instruction76,.reject,instruction36,.reject,instruction77,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction78,.reject,instruction0,.reject,instruction79,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction80,.reject,instruction81,.reject,instruction16,.reject,instruction0,.reject,instruction1,.reject,instruction82,.reject,instruction0,.reject,instruction1,.reject,instruction46,.reject,instruction85,.reject,instruction1,.reject,instruction17,.reject,.splitPrime .q [5,3,37],.reject,instruction3,.reject,instruction24,.reject,instruction5,.reject,.reject,instruction44,.skip .q [3],instruction4,.restrictLastPruned [(68,.interval 73 78)],instruction2,.restrictLastPruned [(68,.interval 88 95)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(68,.interval 112 111),(69,.interval 618 620)],.split .f,.reject,.reject,.restrictLastPruned [(68,.interval 105 108),(69,.interval 458 536)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .f,.reject,.reject,.split .f]
def states78 : List Cell := [cell 87 119 1015 6 5 [69],cell 87 119 1015 6 6 [69],cell 87 119 1019 6 4 [69],cell 87 119 1043 6 4 [69],cell 87 119 1047 6 4 [69],cell 87 119 1059 6 4 [69],cell 87 122 122 4 4 [65,68,69],cell24]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block78 : Covers states77 states78 :=
  Covers.ofReplay (code := steps78) (by rfl)

private def steps79 : List Step := [.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(68,.interval 133 148)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(68,.interval 215 253)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction8,.restrictLastPruned [(68,.interval 260 316)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(68,.interval 509 536)],.split .f,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(68,.interval 395 415)],.split .f,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(68,.interval 564 595)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(68,.interval 428 450)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.split .e,.reject,.split .f,.split .e]
def states79 : List Cell := [cell 87 255 258 7 5 [68],cell 87 255 258 8 5 [68],cell 87 255 258 6 6 [68],cell 87 262 258 4 4 [68],cell24]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block79 : Covers states78 states79 :=
  Covers.ofReplay (code := steps79) (by rfl)

private def steps80 : List Step := [.cofactors [(68,13150068155049234296)],.restrictLastPruned [(68,.interval 2186 2187)],.split .e,.restrictLastPruned [(68,.interval 2020 2023)],.restrictLastPruned [(68,.interval 1922 1925)],instruction4,.reject,.reject,.splitPrime .p [7,3],.skip .q [7,3],instruction2,.restrictLastPruned [(68,.interval 106 115)],instruction1,.restrictLastPruned [(68,.interval 132 147)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(68,.interval 180 205)],.split .e,.reject,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(68,.interval 445 476)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(68,.interval 368 391)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction8,.split .e,.restrictLastPruned [(68,.interval 693 760)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(68,.interval 522 565)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.reject,instruction1,.split .e,.split .f,.reject,.split .f,.cofactors [(68,41434081866991457575)],.restrictLastPruned [(68,.interval 8227 8227)],.split .f,.split .e,.cofactors [(68,8969263636272707985)],.restrictLastPruned [(68,.interval 2027 2027)],.split .e,.reject,.reject,.restrictLastPruned [(68,.interval 1685 1747)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject]
def states80 : List Cell := [cell 95 203 3495 6 6 [68],cell 95 206 206 4 4 [66,68],cell 106 98 102 4 4 [62,63,65,66,67,68,69]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block80 : Covers states79 states80 :=
  Covers.ofReplay (code := steps80) (by rfl)

private def steps81 : List Step := [.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.reject,.split .f,.split .e,.cofactors [(68,9702891865821171527)],.restrictLastPruned [(68,.interval 3258 3259)],.split .e,.restrictLastPruned [(68,.interval 2607 2619)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(68,.interval 2481 2493)],instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction27,.reject,instruction1,.reject,instruction3,.reject,instruction5,.reject,instruction0,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,.reject,.splitPrime .p [5,3],.skip .q [5,3],instruction1,.restrictLastPruned [(68,.interval 193 220)],instruction3,.reject,instruction0,.restrictLastPruned [(68,.interval 313 384)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.split .e,.reject,.split .f,.split .e,.cofactors [(68,8413436147990720452)],.restrictLastPruned [(68,.interval 4822 4824)],.split .e,.restrictLastPruned [(68,.interval 2920 2949)],.split .f,.reject,.reject,.restrictLastPruned [(68,.interval 2809 2837)],.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0]
def states81 : List Cell := [cell 107 255 258 4 4 [66],cell 107 262 258 4 4 [66],cell 118 110 114 4 4 [62,63,65,66,67,68]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block81 : Covers states80 states81 :=
  Covers.ofReplay (code := steps81) (by rfl)

private def steps82 : List Step := [.reject,instruction4,.reject,instruction1,.reject,instruction27,.reject,instruction1,.reject,instruction3,.reject,instruction5,.reject,instruction0,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction22,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,instruction21,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction25,.reject,instruction3,.reject,instruction17,.reject,.reject,instruction37,instruction3,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(68,.interval 987 993)],.split .f,.restrictLastPruned [(68,.interval 925 933)],.restrictLastPruned [(68,.interval 763 772)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction27,.reject,instruction1,.reject,instruction3,.reject,instruction5,.reject]
def states82 : List Cell := [cell 119 326 318 4 4 [66],cell25]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block82 : Covers states81 states82 :=
  Covers.ofReplay (code := steps82) (by rfl)

private def steps83 : List Step := [instruction0,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction22,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,instruction21,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction25,.reject,instruction3,.reject,instruction17,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction26,.reject,instruction5,.reject,instruction12,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.reject,instruction7,.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,instruction18,.reject,instruction0,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction29,.reject,instruction30,.reject,instruction0,.reject,instruction38,.reject,instruction0,.reject,instruction2,.reject,instruction41,.reject,instruction1,.reject,instruction42,.reject,instruction3,.reject,instruction39,.reject]
def states83 : List Cell := [cell 119 1114 1098 4 4 [66],cell25]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block83 : Covers states82 states83 :=
  Covers.ofReplay (code := steps83) (by rfl)

private def steps84 : List Step := [instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction12,.reject,instruction0,.reject,instruction1,.reject,instruction49,.reject,instruction9,.reject,instruction1,.reject,instruction0,.reject,instruction6,.reject,instruction2,.reject,instruction1,.reject,instruction50,.reject,instruction0,.reject,instruction4,.reject,instruction43,.reject,instruction45,.reject,instruction51,.reject,instruction34,.reject,instruction8,.reject,instruction24,.reject,instruction16,.reject,instruction0,.reject,instruction13,.reject,instruction3,.reject,instruction0,.reject,instruction47,.reject,instruction0,.reject,instruction53,.reject,instruction48,.reject,instruction54,.reject,instruction1,.reject,instruction52,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction7,.reject,instruction55,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction56,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,.reject,.splitPrime .p [3,5],.skip .q [3,5],instruction0,.reject,instruction1,.restrictLastPruned [(67,.interval 136 145)],.split .e,.reject,.split .f,.reject,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.restrictLastPruned [(67,.interval 277 309)],.split .e,.reject]
def states84 : List Cell := [cell 123 195 555 6 4 [67],cell 123 202 198 4 4 [66,67],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block84 : Covers states83 states84 :=
  Covers.ofReplay (code := steps84) (by rfl)

private def steps85 : List Step := [.split .f,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(67,.interval 312 352)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(67,.interval 376 435)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction23,.reject,instruction0,.split .e,.restrictLastPruned [(67,.interval 1085 1164)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(67,.interval 834 886)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction4,.reject,instruction1,.reject,instruction27,.split .e,.split .f,.reject,.restrictLastPruned [(67,.interval 4053 4064)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(67,.interval 2120 2159)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(67,.interval 1908 1942)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.reject,.split .f,.reject,.split .e,.split .f,.cofactors [(67,4509945547201725714441087)],.restrictLastPruned [(67,.interval 27888 27889)],.split .f]
def states85 : List Cell := [cell 123 299 302 8 7 [67],cell 123 299 302 8 8 [67],cell 123 302 302 4 4 [66,67],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block85 : Covers states84 states85 :=
  Covers.ofReplay (code := steps85) (by rfl)

private def steps86 : List Step := [.restrictLastPruned [(67,.interval 22658 22695)],.restrictLastPruned [(67,.interval 22351 22388)],.split .e,.reject,.reject,instruction3,.reject,instruction5,.reject,instruction0,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction22,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,instruction21,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction25,.reject,instruction3,.reject,instruction17,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction26,.reject,instruction5,.reject,instruction12,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.reject,instruction7,.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,instruction18,.reject,instruction0,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction29,.reject,instruction30,.reject,instruction0,.reject,instruction38,.reject,instruction0,.reject,instruction2,.reject,instruction41]
def states86 : List Cell := [cell 123 1019 1022 4 4 [66],cell 123 1042 1022 4 4 [66],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block86 : Covers states85 states86 :=
  Covers.ofReplay (code := steps86) (by rfl)

private def steps87 : List Step := [.reject,instruction1,.reject,instruction42,.reject,instruction3,.reject,instruction39,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction12,.reject,instruction0,.reject,instruction1,.reject,instruction49,.reject,instruction9,.reject,instruction1,.reject,instruction0,.reject,instruction6,.reject,instruction2,.reject,instruction1,.reject,instruction50,.reject,instruction0,.reject,instruction4,.reject,instruction43,.reject,instruction45,.reject,instruction51,.reject,instruction34,.reject,instruction8,.reject,instruction24,.reject,instruction16,.reject,instruction0,.reject,instruction13,.reject,instruction3,.reject,instruction0,.reject,instruction47,.reject,instruction0,.reject,instruction53,.reject,instruction48,.reject,instruction54,.reject,instruction1,.reject,instruction52,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction7,.reject,instruction55,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction56,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction60,.reject,instruction0,.reject,instruction57,.reject,instruction46,.reject,instruction8,.reject,instruction0,.reject,instruction28,.reject,instruction10]
def states87 : List Cell := [cell 123 1895 1898 4 4 [66],cell 123 1906 1898 4 4 [66],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block87 : Covers states86 states87 :=
  Covers.ofReplay (code := steps87) (by rfl)

private def steps88 : List Step := [.reject,instruction61,.reject,instruction0,.reject,instruction4,.reject,instruction6,.reject,instruction62,.reject,instruction3,.reject,instruction63,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction1,.reject,instruction24,.reject,instruction7,.reject,instruction1,.reject,instruction9,.reject,instruction1,.reject,instruction16,.reject,instruction64,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.reject,instruction2,.reject,instruction15,.reject,instruction18,.reject,instruction5,.reject,instruction65,.reject,instruction1,.reject,instruction66,.reject,instruction13,.reject,instruction14,.reject,instruction4,.reject,instruction35,.reject,instruction36,.reject,instruction67,.reject,instruction0,.reject,instruction28,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction68,.reject,instruction7,.reject,instruction69,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction70,.reject,instruction1,.reject,instruction3,.reject,instruction71,.reject,instruction35,.reject,instruction58,.reject,instruction13,.reject,instruction72,.reject,instruction34,.reject,instruction73,.reject,instruction0,.reject,instruction1]
def states88 : List Cell := [cell 123 2855 2858 4 4 [66],cell 123 2858 2858 4 4 [66],cell13]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block88 : Covers states87 states88 :=
  Covers.ofReplay (code := steps88) (by rfl)

private def steps89 : List Step := [.reject,instruction0,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction59,.reject,instruction74,.reject,instruction9,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction75,.reject,instruction76,.reject,instruction36,.reject,instruction77,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,instruction8,.reject,instruction0,.reject,instruction78,.reject,instruction0,.reject,instruction79,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction80,.reject,instruction81,.reject,instruction16,.reject,instruction0,.reject,instruction1,.reject,instruction82,.reject,.reject,instruction44,.reject,instruction37,instruction5,.restrictLastPruned [(66,.interval 82 84)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(66,.interval 95 97)],.split .e,.split .f,.reject,.reject,.reject,instruction8,.restrictLastPruned [(66,.interval 102 105)],instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 116 115),(67,.interval 882 883)],.restrictLastPruned [(66,.interval 113 113),(67,.interval 747 816)],.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 121 120),(67,.interval 1370 1373)],.split .f,.reject]
def states89 : List Cell := [cell 143 203 2747 5 8 [67],cell 143 203 206 6 4 [66,67],cell 143 206 206 4 4 [65,66,67],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block89 : Covers states88 states89 :=
  Covers.ofReplay (code := steps89) (by rfl)

private def steps90 : List Step := [.reject,.split .f,.restrictLastPruned [(66,.interval 120 119),(67,.interval 1199 1206)],.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 118 117),(67,.interval 1071 1079)],instruction0,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(67,.interval 5558 5608)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(67,.interval 3391 3456)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(67,.interval 2605 2654)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.restrictLastPruned [(66,.interval 170 177)],.split .e,.reject,.reject,instruction27,.reject,instruction1,.restrictLastPruned [(66,.interval 189 197)],.split .e,.reject,.reject,instruction3,.reject,instruction5,.restrictLastPruned [(66,.interval 202 212)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction10,.restrictLastPruned [(66,.interval 219 230)],.split .e,.reject,.reject,instruction2,.restrictLastPruned [(66,.interval 229 241)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction14,.reject,instruction1,.restrictLastPruned [(66,.interval 262 277)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction22,.restrictLastPruned [(66,.interval 277 295)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e]
def states90 : List Cell := [cell 143 399 567 5 4 [66],cell 143 399 567 6 4 [66],cell 143 399 587 4 4 [66],cell 143 422 402 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block90 : Covers states89 states90 :=
  Covers.ofReplay (code := steps90) (by rfl)

private def steps91 : List Step := [.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction20,.restrictLastPruned [(66,.interval 300 321)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(66,.interval 325 350)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(66,.interval 347 375)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 360 391)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction11,.restrictLastPruned [(66,.interval 365 396)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,instruction6,.reject,instruction4,.reject,instruction2,.restrictLastPruned [(66,.interval 417 458)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 433 477)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject]
def states91 : List Cell := [cell 143 554 546 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block91 : Covers states90 states91 :=
  Covers.ofReplay (code := steps91) (by rfl)

private def steps92 : List Step := [instruction0,.restrictLastPruned [(66,.interval 454 502)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 465 515)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction19,.restrictLastPruned [(66,.interval 470 522)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction21,.restrictLastPruned [(66,.interval 498 557)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(66,.interval 540 610)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 552 625)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction25,.reject,instruction3,.split .e,.restrictLastPruned [(66,.interval 708 711)],.restrictLastPruned [(66,.interval 618 623)],.split .f]
def states92 : List Cell := [cell 143 663 1239 6 5 [66],cell 143 663 1239 6 6 [66],cell 143 674 666 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block92 : Covers states91 states92 :=
  Covers.ofReplay (code := steps92) (by rfl)

private def steps93 : List Step := [.reject,.split .e,.reject,.reject,instruction17,.split .e,.restrictLastPruned [(66,.interval 736 739)],.restrictLastPruned [(66,.interval 640 645)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(66,.interval 785 789)],.restrictLastPruned [(66,.interval 677 682)],instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(66,.interval 816 821)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 700 705)],.split .f,.reject,.split .e,.reject,.reject,instruction26,.reject,instruction5,.split .e,.restrictLastPruned [(66,.interval 895 900)],.restrictLastPruned [(66,.interval 757 763)],instruction12,.reject,instruction0,.reject,instruction2,.reject,instruction31,.split .e,.restrictLastPruned [(66,.interval 1037 1044)],.restrictLastPruned [(66,.interval 856 864)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 1096 1103)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 896 905)],instruction32,.split .e,.restrictLastPruned [(66,.interval 1127 1134)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 917 926)],.split .f,.reject,.split .e,.reject,.reject,instruction7,.split .e,.restrictLastPruned [(66,.interval 1193 1200)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 959 969)],.split .f,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(66,.interval 1282 1290)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1016 1027)],.split .f,.reject,.split .e,.reject,.reject,instruction9,.split .e,.restrictLastPruned [(66,.interval 1300 1309)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1028 1039)],instruction1,.reject,instruction18,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 1489 1499)],.split .f,.reject,.reject]
def states93 : List Cell := [cell 143 879 2987 5 4 [66],cell 143 879 882 6 4 [66],cell 143 886 882 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block93 : Covers states92 states93 :=
  Covers.ofReplay (code := steps93) (by rfl)

private def steps94 : List Step := [.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1142 1155)],instruction2,.split .e,.restrictLastPruned [(66,.interval 1535 1547)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1169 1183)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction15,.split .e,.restrictLastPruned [(66,.interval 1610 1622)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1212 1227)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 1717 1731)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1272 1288)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 1805 1820)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1319 1337)],.split .e,.reject,.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction29,.split .e,.restrictLastPruned [(66,.interval 1867 1883)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1352 1370)],.split .e,.reject,.reject,instruction30,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 2233 2254)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1534 1557)],.split .e,.reject,.split .f,.reject,.reject,.split .e]
def states94 : List Cell := [cell 143 975 3087 7 4 [66],cell 143 975 3087 8 4 [66],cell 143 982 978 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block94 : Covers states93 states94 :=
  Covers.ofReplay (code := steps94) (by rfl)

private def steps95 : List Step := [.reject,.split .f,.reject,.reject,instruction38,.split .e,.restrictLastPruned [(66,.interval 2320 2341)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1575 1598)],instruction0,.split .e,.restrictLastPruned [(66,.interval 2510 2534)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1660 1686)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,instruction2,.reject,instruction41,.split .e,.restrictLastPruned [(66,.interval 2784 2813)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1776 1805)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction42,.reject,instruction3,.reject,instruction39,.split .e,.restrictLastPruned [(66,.interval 4485 4553)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 2342 2392)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,instruction10,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction40,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 7808 7808)],.restrictLastPruned [(66,.interval 3012 3091)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f]
def states95 : List Cell := [cell 143 1155 6135 7 5 [66],cell 143 1155 6135 7 6 [66],cell 143 1155 6135 8 4 [66],cell 143 1155 6139 6 4 [66],cell 143 1155 6159 6 4 [66],cell 143 1155 6167 6 4 [66],cell 143 1174 1158 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block95 : Covers states94 states95 :=
  Covers.ofReplay (code := steps95) (by rfl)

private def steps96 : List Step := [.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction33,.reject,instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 12286 12287)],.split .e,.restrictLastPruned [(66,.interval 3575 3611)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 3505 3540)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 15497 15498)],.split .e,.restrictLastPruned [(66,.interval 3805 3844)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 3725 3764)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 16954 16956)],.split .e,.restrictLastPruned [(66,.interval 3887 3928)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 3803 3844)],.split .f,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction12,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 23495 23499)],.split .e,.restrictLastPruned [(66,.interval 4152 4198)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 4057 4102)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.split .e,.split .f]
def states96 : List Cell := [cell 143 1227 1230 5 5 [66],cell 143 1227 1230 5 6 [66],cell 143 1227 1230 6 4 [66],cell 143 1234 1230 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block96 : Covers states95 states96 :=
  Covers.ofReplay (code := steps96) (by rfl)

private def steps97 : List Step := [.reject,.restrictLastPruned [(66,.interval 37787 37798)],.split .e,.restrictLastPruned [(66,.interval 4449 4501)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 4340 4391)],.split .f,.reject,.reject,instruction1,.reject,instruction49,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 93655 93728)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(66,.interval 4785 4845)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 4659 4717)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction9,.split .e,.reject,.split .e,.restrictLastPruned [(66,.interval 5608 5687)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 5436 5512)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(66,172984239293872399633298)],.restrictLastPruned [(66,.interval 6509 6508)],.split .f,.restrictLastPruned [(66,.interval 6377 6377)],.restrictLastPruned [(66,.interval 6279 6280)],instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(66,175154140129010096489110)],.restrictLastPruned [(66,.interval 6721 6720)],.split .f,.restrictLastPruned [(66,.interval 6579 6580)],.restrictLastPruned [(66,.interval 6476 6477)],instruction6,.reject,instruction2,.reject,instruction1,.reject,instruction50,.split .e,.reject,.split .e,.split .f,.cofactors [(66,195614327655406610173128)],.restrictLastPruned [(66,.interval 9390 9389)],.split .f,.restrictLastPruned [(66,.interval 9105 9107)],.restrictLastPruned [(66,.interval 8918 8921)],instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(66,210216471703503588266464)],.restrictLastPruned [(66,.interval 12568 12568)],.split .f,.restrictLastPruned [(66,.interval 12051 12056)],.restrictLastPruned [(66,.interval 11738 11743)],.split .e]
def states97 : List Cell := [cell 143 1347 23487 9 6 [66],cell 143 1347 23487 10 6 [66],cell 143 1354 1350 4 4 [66],cell5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block97 : Covers states96 states97 :=
  Covers.ofReplay (code := steps97) (by rfl)

private def steps98 : List Step := [.reject,.reject,instruction4,.reject,instruction43,.split .e,.reject,.split .e,.split .f,.cofactors [(66,222996838868971075283769)],.restrictLastPruned [(66,.interval 17288 17289)],.split .f,.restrictLastPruned [(66,.interval 16308 16317)],.restrictLastPruned [(66,.interval 15755 15766)],.split .e,.reject,.reject,instruction45,.reject,instruction51,.split .e,.reject,.split .e,.split .f,.cofactors [(66,247459550828074090811919)],.restrictLastPruned [(66,.interval 49255 49269)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(66,.interval 41861 41931)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 38566 38634)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction34,.reject,.reject,.splitPrime .p [3,7],.skip .q [3,7],instruction0,.reject,instruction2,.restrictLastPruned [(66,.interval 98 100)],.split .e,.reject,.split .f,.reject,.reject,instruction8,.restrictLastPruned [(66,.interval 106 109)],instruction0,.restrictLastPruned [(66,.interval 118 121)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 124 128)],instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.restrictLastPruned [(66,.interval 182 190)],instruction27,.reject,instruction1,.restrictLastPruned [(66,.interval 204 213)],.split .e,.reject,.reject,instruction3,.reject,instruction5,.restrictLastPruned [(66,.interval 219 230)],.split .e,.reject,.reject,instruction0,.reject,instruction10,.restrictLastPruned [(66,.interval 239 251)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.restrictLastPruned [(66,.interval 251 265)],.split .e]
def states98 : List Cell := [cell 147 347 527 5 4 [66],cell 147 347 527 6 4 [66],cell 147 358 350 4 4 [65,66],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block98 : Covers states97 states98 :=
  Covers.ofReplay (code := steps98) (by rfl)

private def steps99 : List Step := [.reject,.reject,instruction1,.reject,instruction14,.reject,instruction1,.restrictLastPruned [(66,.interval 291 309)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction22,.restrictLastPruned [(66,.interval 309 331)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction20,.restrictLastPruned [(66,.interval 339 365)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(66,.interval 371 402)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(66,.interval 400 435)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 418 457)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction11,.restrictLastPruned [(66,.interval 424 464)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject]
def states99 : List Cell := [cell 147 483 927 6 4 [66],cell 147 502 486 4 4 [66],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block99 : Covers states98 states99 :=
  Covers.ofReplay (code := steps99) (by rfl)

private def steps100 : List Step := [.reject,instruction6,.reject,instruction4,.reject,instruction2,.restrictLastPruned [(66,.interval 496 552)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 518 579)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(66,.interval 548 617)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 564 637)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction19,.restrictLastPruned [(66,.interval 572 648)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction21,.split .e,.restrictLastPruned [(66,.interval 697 702)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 615 620)],.split .f,.split .e,.reject,.reject,.reject]
def states100 : List Cell := [cell 147 614 590 4 4 [66],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block100 : Covers states99 states100 :=
  Covers.ofReplay (code := steps100) (by rfl)

private def steps101 : List Step := [instruction0,.split .e,.restrictLastPruned [(66,.interval 782 787)],.restrictLastPruned [(66,.interval 679 686)],.split .f,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(66,.interval 808 814)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 699 706)],.split .f,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction25,.reject,instruction3,.split .e,.restrictLastPruned [(66,.interval 958 966)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 809 817)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction17,.split .e,.restrictLastPruned [(66,.interval 1010 1018)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 845 855)],instruction1,.split .e,.restrictLastPruned [(66,.interval 1105 1115)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 911 922)],.split .f,.split .e,.reject,.reject,.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(66,.interval 1168 1178)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 954 965)],.split .f,.split .e,.reject,.reject,.reject,instruction26,.reject,instruction5,.split .e,.restrictLastPruned [(66,.interval 1337 1349)],.restrictLastPruned [(66,.interval 1063 1076)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,instruction12,.reject,instruction0,.reject,instruction2,.reject,instruction31,.split .e,.restrictLastPruned [(66,.interval 1682 1700)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1270 1289)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 1842 1863)],.restrictLastPruned [(66,.interval 1360 1380)],.split .f,.reject,.split .e,.reject,.reject,instruction32,.split .e,.restrictLastPruned [(66,.interval 1932 1954)],.split .f]
def states101 : List Cell := [cell 147 803 3867 5 5 [66],cell 147 803 3867 5 6 [66],cell 147 803 3903 5 4 [66],cell 147 803 806 6 4 [66],cell 147 818 806 4 4 [66],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block101 : Covers states100 states101 :=
  Covers.ofReplay (code := steps101) (by rfl)

private def steps102 : List Step := [.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1407 1429)],.split .f,.split .e,.reject,.reject,.reject,instruction7,.split .e,.restrictLastPruned [(66,.interval 2132 2159)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1511 1536)],.split .f,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(66,.interval 2434 2467)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1657 1686)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,instruction9,.split .e,.restrictLastPruned [(66,.interval 2503 2538)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1688 1719)],.split .f,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction18,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 3307 3364)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 2020 2062)],.split .f,.reject,.split .e,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(66,.interval 3548 3613)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 2107 2153)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction15,.split .e,.restrictLastPruned [(66,.interval 3972 4052)],.split .f,.reject,.reject]
def states102 : List Cell := [cell 147 899 8003 5 4 [66],cell 147 899 8007 5 4 [66],cell 147 899 8015 5 4 [66],cell 147 899 8039 5 4 [66],cell 147 899 8043 5 4 [66],cell 147 899 8103 5 4 [66],cell 147 899 902 6 4 [66],cell 147 914 902 4 4 [66],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block102 : Covers states101 states102 :=
  Covers.ofReplay (code := steps102) (by rfl)

private def steps103 : List Step := [.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 2250 2301)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 4698 4698)],.restrictLastPruned [(66,.interval 2465 2527)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 5419 5418)],.restrictLastPruned [(66,.interval 2650 2720)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction29,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 6021 6021)],.restrictLastPruned [(66,.interval 2787 2864)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject]
def states103 : List Cell := [cell 147 935 5675 6 4 [66],cell 147 958 938 4 4 [66],cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block103 : Covers states102 states103 :=
  Covers.ofReplay (code := steps103) (by rfl)

private def steps104 : List Step := [.split .e,.split .f,.reject,.reject,.reject,instruction30,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 12766 12768)],.split .e,.restrictLastPruned [(66,.interval 3760 3820)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 3689 3747)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction38,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 16224 16228)],.split .e,.restrictLastPruned [(66,.interval 4012 4079)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 3931 3996)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 34423 34441)],.split .e,.split .f,.cofactors [(66,75047631736056958604062)],.restrictLastPruned [(66,.interval 4616 4615)],.split .f,.restrictLastPruned [(66,.interval 4592 4591)],.restrictLastPruned [(66,.interval 4508 4508)],instruction2,.reject,instruction41,.split .e,.reject,.split .e,.split .f,.cofactors [(66,81249918756206335968614)],.restrictLastPruned [(66,.interval 5638 5638)],.split .f,.restrictLastPruned [(66,.interval 5597 5597)],.restrictLastPruned [(66,.interval 5478 5479)],.split .e,.reject,.reject,instruction1,.reject,instruction42,.reject,instruction3,.reject,instruction39,.split .e,.reject,.split .e,.split .f,.cofactors [(66,108382720229631762897955)],.restrictLastPruned [(66,.interval 24313 24319)],.split .f,.restrictLastPruned [(66,.interval 23281 23300)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 21595 21616)],.split .e,.reject,.split .f,.reject,.reject,instruction10,.reject,.reject]
def states104 : List Cell := [cell7]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block104 : Covers states103 states104 :=
  Covers.ofReplay (code := steps104) (by rfl)

private def steps105 : List Step := [instruction44,.reject,.splitPrime .p [5,3],.skip .q [5,3],instruction8,.restrictLastPruned [(66,.interval 129 133)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(66,.interval 146 151)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 155 160)],.split .e,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.restrictLastPruned [(66,.interval 259 272)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction27,.reject,instruction1,.restrictLastPruned [(66,.interval 305 323)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject,instruction5,.restrictLastPruned [(66,.interval 340 363)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction10,.restrictLastPruned [(66,.interval 391 420)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(66,.interval 425 459)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction14,.reject,instruction1,.restrictLastPruned [(66,.interval 552 610)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject]
def states105 : List Cell := [cell 167 383 1215 4 4 [66],cell 167 386 386 4 4 [65,66],cell26]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block105 : Covers states104 states105 :=
  Covers.ofReplay (code := steps105) (by rfl)

private def steps106 : List Step := [.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction22,.restrictLastPruned [(66,.interval 624 699)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction20,.split .e,.restrictLastPruned [(66,.interval 855 871)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 758 773)],.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(66,.interval 1092 1115)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 939 960)],instruction1,.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(66,.interval 1380 1416)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1145 1174)],.split .f,.split .e,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(66,.interval 1621 1667)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1306 1342)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction11,.split .e,.restrictLastPruned [(66,.interval 1717 1768)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject]
def states106 : List Cell := [cell 167 483 3495 5 6 [66],cell 167 483 486 6 4 [66],cell 167 502 486 4 4 [65,66],cell26]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block106 : Covers states105 states106 :=
  Covers.ofReplay (code := steps106) (by rfl)

private def steps107 : List Step := [.reject,.restrictLastPruned [(66,.interval 1368 1407)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction6,.reject,instruction4,.reject,instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 4223 4224)],.split .f,.restrictLastPruned [(66,.interval 2696 2721)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 2594 2618)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 6566 6570)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(66,.interval 3484 3526)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 3323 3362)],.split .e,.reject,.reject,instruction3,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 22064 22109)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(66,15395741370465488247355)],.restrictLastPruned [(66,.interval 5530 5529)],.split .e,.restrictLastPruned [(66,.interval 5251 5252)],.restrictLastPruned [(66,.interval 5155 5158)],instruction1,.split .e,.reject,.split .f,.split .e,.cofactors [(66,16305303498854970708740)],.restrictLastPruned [(66,.interval 7692 7692)],.split .e,.restrictLastPruned [(66,.interval 7182 7185)],.restrictLastPruned [(66,.interval 7005 7009)],instruction19,.split .e,.reject,.split .f,.split .e,.cofactors [(66,16774908310143483840327)],.restrictLastPruned [(66,.interval 9512 9513)],.split .e,.restrictLastPruned [(66,.interval 8758 8764)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 8496 8503)],.reject,.splitPrime .p [7,3,5],.skip .q [7,3,5],instruction0,.restrictLastPruned [(66,.interval 165 171)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.restrictLastPruned [(66,.interval 177 184)],instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.restrictLastPruned [(66,.interval 327 347)],.split .e]
def states107 : List Cell := [cell 179 275 663 5 4 [66],cell 179 275 663 6 4 [66],cell 179 275 675 4 4 [66],cell 179 275 695 4 4 [66],cell 179 278 278 4 4 [65,66],cell27]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block107 : Covers states106 states107 :=
  Covers.ofReplay (code := steps107) (by rfl)

private def steps108 : List Step := [.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction27,.reject,instruction1,.restrictLastPruned [(66,.interval 404 433)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject,instruction5,.restrictLastPruned [(66,.interval 468 508)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction10,.restrictLastPruned [(66,.interval 569 627)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(66,.interval 645 719)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction14,.reject,instruction1,.split .e,.restrictLastPruned [(66,.interval 1136 1172)],.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 991 1021)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction22,.split .e,.restrictLastPruned [(66,.interval 1490 1548)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject]
def states108 : List Cell := [cell 179 399 3087 5 4 [66],cell 179 399 402 6 4 [66],cell 179 422 402 4 4 [65,66],cell27]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block108 : Covers states107 states108 :=
  Covers.ofReplay (code := steps108) (by rfl)

private def steps109 : List Step := [.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1250 1295)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction20,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 2587 2588)],.split .f,.restrictLastPruned [(66,.interval 2029 2039)],.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 1939 1950)],instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 7537 7546)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(66,.interval 4141 4190)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 3820 3864)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction2,.split .e,.reject,.split .f,.split .e,.cofactors [(66,11717435182454818835405)],.restrictLastPruned [(66,.interval 19397 19402)],.split .e,.restrictLastPruned [(66,.interval 14863 14897)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 14259 14293)],.split .f,.split .e,.reject,.reject,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,instruction21,.reject,.reject,instruction44,.skip .q [3],instruction1,.restrictLastPruned [(66,.interval 212 221)],instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.restrictLastPruned [(66,.interval 467 504)],.split .e,.reject,.split .f,.reject,.reject,.split .e]
def states109 : List Cell := [cell 195 275 975 5 4 [66],cell 195 275 975 6 4 [66],cell 195 275 983 4 4 [66],cell 195 275 999 4 4 [66],cell 195 278 278 4 4 [65,66],cell28]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block109 : Covers states108 states109 :=
  Covers.ofReplay (code := steps109) (by rfl)

private def steps110 : List Step := [.reject,.reject,.split .e,.split .f,.reject,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction27,.reject,instruction1,.restrictLastPruned [(66,.interval 641 710)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction5,.split .e,.restrictLastPruned [(66,.interval 900 933)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 820 849)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction10,.split .e,.restrictLastPruned [(66,.interval 1365 1436)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 1189 1245)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 1901 1902)],.split .f,.restrictLastPruned [(66,.interval 1665 1670)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 1576 1582)],instruction1,.reject,instruction14,.reject,instruction1,.split .e,.reject,.split .f,.split .e,.cofactors [(66,8868019209498445276128)]]
def states110 : List Cell := [cell 195 383 386 8 5 [66],cell 195 383 386 6 6 [66],cell 195 386 386 4 4 [65,66],cell28]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block110 : Covers states109 states110 :=
  Covers.ofReplay (code := steps110) (by rfl)

private def steps111 : List Step := [.restrictLastPruned [(66,.interval 15404 15406)],.split .e,.restrictLastPruned [(66,.interval 11060 11095)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 10797 10831)],.split .f,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction22,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,instruction21,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction25,.reject,instruction3,.reject,instruction17,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction26,.reject,instruction5,.reject,instruction12,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.reject,instruction7,.reject,.reject,instruction37,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction23,.reject,instruction0,.reject,instruction4,.reject,instruction1,.restrictLastPruned [(66,.interval 575 630)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject]
def states111 : List Cell := [cell 203 275 1227 6 4 [66],cell 203 275 1239 4 4 [66],cell 203 278 278 4 4 [66],cell 206 206 210 4 4 [63,65,66]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block111 : Covers states110 states111 :=
  Covers.ofReplay (code := steps111) (by rfl)

private def steps112 : List Step := [.reject,.split .e,.split .f,.reject,.reject,.reject,instruction27,.reject,instruction1,.split .e,.restrictLastPruned [(66,.interval 947 989)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(66,.interval 865 902)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.reject,instruction5,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 1397 1397)],.restrictLastPruned [(66,.interval 1226 1293)],.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction10,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 2970 2973)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(66,.interval 2498 2509)],.restrictLastPruned [(66,.interval 2290 2302)],.split .e,.reject,.reject,instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(66,.interval 7680 7702)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(66,.interval 5092 5142)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(66,.interval 4345 4388)],.split .e,.reject,.reject,instruction1,.reject,.reject,instruction44,.reject,instruction37,.reject,instruction44,.reject,.splitPrime .p [5,3,7,11,3,5],.reject,instruction44,.reject,.splitPrime .p [7,3],.skip .q [7,3],instruction1,.restrictLastPruned [(65,.interval 140 142)],instruction27,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(65,.interval 155 156)],instruction5,.restrictLastPruned [(65,.interval 161 163)],.split .e,.split .f,.reject,.reject]
def states112 : List Cell := [cell 263 315 327 6 4 [65],cell 263 326 318 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block112 : Covers states111 states112 :=
  Covers.ofReplay (code := steps112) (by rfl)

private def steps113 : List Step := [.reject,instruction0,.restrictLastPruned [(65,.interval 168 169)],.split .e,.split .f,.reject,.reject,.reject,instruction10,.restrictLastPruned [(65,.interval 172 174)],.split .e,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 178 180)],.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 184 187)],instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 203 206)],instruction22,.restrictLastPruned [(65,.interval 206 208)],instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 242 245)],instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 281 286)],.split .e,.reject,.split .f,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 289 295)],.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 294 299)],instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 307 313)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 329 335)],.split .e,.reject,.reject,instruction25,.restrictLastPruned [(65,.interval 333 340)],.split .e,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 349 356)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 355 363)],.split .e,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 368 377)],.split .e,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 373 382)],.split .e,.reject,.split .f,.reject,.reject,instruction26,.restrictLastPruned [(65,.interval 380 389)],instruction5,.reject,instruction12,.restrictLastPruned [(65,.interval 395 405)],.split .e,.reject,.reject,instruction0]
def states113 : List Cell := [cell 263 759 762 4 4 [65],cell 263 766 762 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block113 : Covers states112 states113 :=
  Covers.ofReplay (code := steps113) (by rfl)

private def steps114 : List Step := [.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.restrictLastPruned [(65,.interval 427 438)],.split .e,.reject,.reject,instruction7,.restrictLastPruned [(65,.interval 436 448)],.split .e,.reject,.reject,instruction1,.reject,instruction9,.restrictLastPruned [(65,.interval 449 462)],instruction1,.reject,instruction18,.restrictLastPruned [(65,.interval 463 476)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 470 484)],instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 498 513)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction29,.restrictLastPruned [(65,.interval 502 518)],.split .e,.reject,.reject,instruction30,.reject,instruction0,.restrictLastPruned [(65,.interval 525 542)],.split .e,.reject,.reject,instruction38,.restrictLastPruned [(65,.interval 530 547)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 539 557)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction41,.restrictLastPruned [(65,.interval 551 570)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction42,.restrictLastPruned [(65,.interval 567 587)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 589 610)],.split .e,.reject,.reject,instruction39,.restrictLastPruned [(65,.interval 596 618)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction10,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 622 646)],.split .e,.reject,.reject,.split .e,.reject,.reject]
def states114 : List Cell := [cell 263 1142 1142 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block114 : Covers states113 states114 :=
  Covers.ofReplay (code := steps114) (by rfl)

private def steps115 : List Step := [instruction3,.restrictLastPruned [(65,.interval 624 648)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(65,.interval 660 687)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction12,.reject,instruction0,.restrictLastPruned [(65,.interval 675 703)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction49,.reject,instruction9,.restrictLastPruned [(65,.interval 696 727)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction6,.restrictLastPruned [(65,.interval 716 748)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 723 756)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 731 764)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction50,.restrictLastPruned [(65,.interval 733 767)],.split .e,.reject,.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 748 783)],.split .e,.reject,.reject]
def states115 : List Cell := [cell 263 1347 1523 4 4 [65],cell 263 1347 1539 4 4 [65],cell 263 1347 1547 4 4 [65],cell 263 1354 1350 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block115 : Covers states114 states115 :=
  Covers.ofReplay (code := steps115) (by rfl)

private def steps116 : List Step := [.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction4,.restrictLastPruned [(65,.interval 753 788)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction43,.restrictLastPruned [(65,.interval 760 796)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction45,.reject,instruction51,.reject,instruction34,.restrictLastPruned [(65,.interval 792 832)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction8,.restrictLastPruned [(65,.interval 805 846)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction24,.reject,instruction16,.restrictLastPruned [(65,.interval 822 865)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 830 873)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction13,.reject,instruction3]
def states116 : List Cell := [cell 263 1503 1506 4 4 [65],cell 263 1514 1506 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block116 : Covers states115 states116 :=
  Covers.ofReplay (code := steps116) (by rfl)

private def steps117 : List Step := [.restrictLastPruned [(65,.interval 845 890)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction47,.restrictLastPruned [(65,.interval 858 904)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 868 915)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction53,.restrictLastPruned [(65,.interval 873 921)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction48,.reject,instruction54,.reject,instruction1,.restrictLastPruned [(65,.interval 919 973)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction52,.restrictLastPruned [(65,.interval 922 975)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 935 990)],.split .e]
def states117 : List Cell := [cell 263 1643 1883 5 4 [65],cell 263 1643 1883 6 4 [65],cell 263 1643 1907 4 4 [65],cell 263 1643 1935 4 4 [65],cell 263 1643 1943 4 4 [65],cell 263 1643 1955 4 4 [65],cell 263 1646 1646 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block117 : Covers states116 states117 :=
  Covers.ofReplay (code := steps117) (by rfl)

private def steps118 : List Step := [.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 937 993)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 943 999)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction7,.restrictLastPruned [(65,.interval 945 1002)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction55,.reject,instruction0,.restrictLastPruned [(65,.interval 976 1037)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 984 1046)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction56,.restrictLastPruned [(65,.interval 990 1052)],.split .e,.reject,.split .f]
def states118 : List Cell := [cell 263 1727 1983 6 5 [65],cell 263 1727 1983 6 6 [65],cell 263 1727 1995 4 4 [65],cell 263 1727 2019 4 4 [65],cell 263 1727 2027 4 4 [65],cell 263 1727 2039 4 4 [65],cell 263 1727 2067 4 4 [65],cell 263 1727 2099 4 4 [65],cell 263 1754 1730 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block118 : Covers states117 states118 :=
  Covers.ofReplay (code := steps118) (by rfl)

private def steps119 : List Step := [.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 1013 1078)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 1016 1081)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction60,.restrictLastPruned [(65,.interval 1021 1087)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 1048 1117)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction57,.restrictLastPruned [(65,.interval 1053 1124)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction46,.restrictLastPruned [(65,.interval 1064 1136)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e]
def states119 : List Cell := [cell 263 1839 2247 5 4 [65],cell 263 1839 2247 6 4 [65],cell 263 1839 2259 4 4 [65],cell 263 1858 1842 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block119 : Covers states118 states119 :=
  Covers.ofReplay (code := steps119) (by rfl)

private def steps120 : List Step := [.reject,.reject,.split .e,.reject,.reject,instruction8,.reject,instruction0,.reject,instruction28,.restrictLastPruned [(65,.interval 1093 1169)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction10,.reject,instruction61,.restrictLastPruned [(65,.interval 1110 1188)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1209 1210)],.restrictLastPruned [(65,.interval 1129 1130)],.split .f,.reject,.split .e,.reject,.reject,instruction4,.split .e,.restrictLastPruned [(65,.interval 1216 1216)],.restrictLastPruned [(65,.interval 1134 1136)],instruction6,.split .e,.restrictLastPruned [(65,.interval 1225 1226)],.restrictLastPruned [(65,.interval 1142 1144)],instruction62,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 1247 1248)],.restrictLastPruned [(65,.interval 1161 1163)],.split .f,.split .e,.reject,.reject,.reject,instruction63,.split .e,.restrictLastPruned [(65,.interval 1257 1257)],.restrictLastPruned [(65,.interval 1170 1171)],.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1276 1276)],.restrictLastPruned [(65,.interval 1186 1188)],.split .f,.split .e,.reject,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 1282 1283)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1192 1193)],instruction1,.split .e,.restrictLastPruned [(65,.interval 1292 1292)],.restrictLastPruned [(65,.interval 1200 1202)],instruction11,.reject,instruction1,.reject,instruction24,.split .e,.restrictLastPruned [(65,.interval 1314 1315)],.restrictLastPruned [(65,.interval 1219 1221)],instruction7,.reject,instruction1,.split .e]
def states120 : List Cell := [cell 263 2099 2102 5 4 [65],cell 263 2099 2102 6 4 [65],cell 263 2102 2102 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block120 : Covers states119 states120 :=
  Covers.ofReplay (code := steps120) (by rfl)

private def steps121 : List Step := [.restrictLastPruned [(65,.interval 1340 1341)],.restrictLastPruned [(65,.interval 1242 1243)],instruction9,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 1360 1360)],.restrictLastPruned [(65,.interval 1259 1260)],instruction16,.split .e,.restrictLastPruned [(65,.interval 1363 1364)],.restrictLastPruned [(65,.interval 1261 1263)],instruction64,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.split .e,.restrictLastPruned [(65,.interval 1419 1420)],.restrictLastPruned [(65,.interval 1309 1311)],instruction2,.split .e,.restrictLastPruned [(65,.interval 1429 1430)],.restrictLastPruned [(65,.interval 1318 1320)],.split .e,.reject,.reject,instruction15,.reject,instruction18,.reject,instruction5,.split .e,.restrictLastPruned [(65,.interval 1463 1464)],.restrictLastPruned [(65,.interval 1347 1349)],instruction65,.split .e,.restrictLastPruned [(65,.interval 1473 1474)],.restrictLastPruned [(65,.interval 1355 1357)],instruction1,.split .e,.restrictLastPruned [(65,.interval 1511 1512)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1387 1389)],instruction66,.split .e,.restrictLastPruned [(65,.interval 1515 1515)],.restrictLastPruned [(65,.interval 1390 1392)],instruction13,.split .e,.restrictLastPruned [(65,.interval 1532 1533)],.restrictLastPruned [(65,.interval 1405 1407)],instruction14,.split .e,.restrictLastPruned [(65,.interval 1546 1546)],.restrictLastPruned [(65,.interval 1416 1418)],instruction4,.reject,instruction35,.split .e,.restrictLastPruned [(65,.interval 1574 1574)],.restrictLastPruned [(65,.interval 1440 1442)],instruction36,.reject,instruction67,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1620 1620)],.restrictLastPruned [(65,.interval 1478 1480)],instruction28,.split .e,.restrictLastPruned [(65,.interval 1627 1628)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1484 1486)],instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction68,.reject,instruction7,.reject,instruction69,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1739 1740)],.restrictLastPruned [(65,.interval 1577 1580)],.split .e,.split .f,.reject,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 1747 1748)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1583 1586)],instruction1,.split .e,.restrictLastPruned [(65,.interval 1758 1759)],.restrictLastPruned [(65,.interval 1592 1595)],instruction3,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 1780 1781)],.restrictLastPruned [(65,.interval 1611 1614)],instruction0,.reject,instruction70]
def states121 : List Cell := [cell 263 2615 2618 4 4 [65],cell 263 2638 2618 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block121 : Covers states120 states121 :=
  Covers.ofReplay (code := steps121) (by rfl)

private def steps122 : List Step := [.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 1814 1815)],.restrictLastPruned [(65,.interval 1638 1641)],instruction3,.split .e,.restrictLastPruned [(65,.interval 1818 1819)],.restrictLastPruned [(65,.interval 1641 1644)],instruction71,.reject,instruction35,.split .e,.restrictLastPruned [(65,.interval 1895 1895)],.restrictLastPruned [(65,.interval 1704 1707)],instruction58,.split .e,.restrictLastPruned [(65,.interval 1906 1907)],.restrictLastPruned [(65,.interval 1713 1716)],instruction13,.reject,instruction72,.split .e,.restrictLastPruned [(65,.interval 1933 1934)],.restrictLastPruned [(65,.interval 1735 1738)],instruction34,.reject,instruction73,.split .e,.restrictLastPruned [(65,.interval 1989 1990)],.restrictLastPruned [(65,.interval 1779 1783)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2017 2018)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1802 1805)],instruction1,.split .e,.restrictLastPruned [(65,.interval 2025 2026)],.restrictLastPruned [(65,.interval 1808 1812)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 2037 2038)],.restrictLastPruned [(65,.interval 1818 1821)],instruction15,.split .e,.restrictLastPruned [(65,.interval 2049 2050)],.restrictLastPruned [(65,.interval 1828 1831)],instruction0,.split .e,.restrictLastPruned [(65,.interval 2065 2066)],.restrictLastPruned [(65,.interval 1840 1844)],instruction1,.reject,instruction59,.split .e,.restrictLastPruned [(65,.interval 2078 2079)],.restrictLastPruned [(65,.interval 1850 1854)],instruction74,.split .e,.restrictLastPruned [(65,.interval 2090 2091)],.restrictLastPruned [(65,.interval 1860 1864)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 2114 2116)],.restrictLastPruned [(65,.interval 1879 1883)],instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction75,.reject,instruction76,.split .e,.restrictLastPruned [(65,.interval 2198 2199)],.restrictLastPruned [(65,.interval 1945 1949)],.split .e,.split .f,.reject,.reject,.reject,instruction36,.reject,instruction77,.reject,instruction5,.split .e,.restrictLastPruned [(65,.interval 2266 2268)],.restrictLastPruned [(65,.interval 1998 2003)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e]
def states122 : List Cell := [cell 263 3099 3102 5 4 [65],cell 263 3099 3102 6 4 [65],cell 263 3106 3102 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block122 : Covers states121 states122 :=
  Covers.ofReplay (code := steps122) (by rfl)

private def steps123 : List Step := [.restrictLastPruned [(65,.interval 2279 2281)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2009 2013)],instruction2,.reject,instruction8,.split .e,.restrictLastPruned [(65,.interval 2301 2302)],.restrictLastPruned [(65,.interval 2025 2030)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2319 2320)],.restrictLastPruned [(65,.interval 2039 2043)],.split .e,.reject,.split .f,.reject,.reject,instruction78,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2345 2346)],.restrictLastPruned [(65,.interval 2059 2064)],.split .e,.split .f,.reject,.reject,.reject,instruction79,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 2434 2435)],.restrictLastPruned [(65,.interval 2128 2133)],.split .e,.reject,.reject,instruction3,.reject,instruction80,.split .e,.restrictLastPruned [(65,.interval 2452 2454)],.restrictLastPruned [(65,.interval 2142 2146)],instruction81,.split .e,.restrictLastPruned [(65,.interval 2475 2476)],.restrictLastPruned [(65,.interval 2159 2164)],instruction16,.reject,instruction0,.reject,instruction1,.reject,instruction82,.reject,instruction0,.reject,instruction1,.reject,instruction46,.split .e,.restrictLastPruned [(65,.interval 2619 2621)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2268 2273)],.split .e,.split .f,.reject,.reject,.reject,instruction85,.reject,instruction1,.reject,instruction17,.split .e,.restrictLastPruned [(65,.interval 2677 2678)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2311 2317)],.splitPrime .q [5,3,37],.reject,instruction3,.reject,instruction24,.split .e,.restrictLastPruned [(65,.interval 2735 2737)],.restrictLastPruned [(65,.interval 2354 2360)],instruction5,.split .e,.restrictLastPruned [(65,.interval 2750 2751)],.restrictLastPruned [(65,.interval 2365 2371)],.split .e,.split .f,.reject,.reject,.reject,instruction86,.reject,instruction12,.split .e,.restrictLastPruned [(65,.interval 2810 2811)],.restrictLastPruned [(65,.interval 2409 2415)],.split .e,.reject,.reject,.split .e,.reject]
def states123 : List Cell := [cell 263 3555 4827 8 4 [65],cell 263 3566 3558 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block123 : Covers states122 states123 :=
  Covers.ofReplay (code := steps123) (by rfl)

private def steps124 : List Step := [.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2825 2826)],.restrictLastPruned [(65,.interval 2420 2426)],instruction1,.reject,instruction83,.reject,instruction11,.split .e,.restrictLastPruned [(65,.interval 2870 2871)],.restrictLastPruned [(65,.interval 2453 2460)],.splitPrime .q [7,3,23,17,3],.split .e,.restrictLastPruned [(65,.interval 2895 2897)],.restrictLastPruned [(65,.interval 2472 2478)],.split .e,.reject,.split .f,.reject,.reject,.splitPrime .q [5,3,31],.split .e,.restrictLastPruned [(65,.interval 2926 2928)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2494 2501)],instruction87,.reject,instruction88,.split .e,.restrictLastPruned [(65,.interval 2988 2990)],.restrictLastPruned [(65,.interval 2540 2546)],.split .e,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 3025 3027)],.restrictLastPruned [(65,.interval 2566 2573)],instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 3052 3053)],.restrictLastPruned [(65,.interval 2585 2592)],instruction0,.split .e,.restrictLastPruned [(65,.interval 3057 3059)],.restrictLastPruned [(65,.interval 2589 2596)],instruction1,.split .e,.restrictLastPruned [(65,.interval 3068 3069)],.restrictLastPruned [(65,.interval 2597 2603)],instruction7,.reject,.splitPrime .q [31,3,5,7,3],.reject,instruction6,.reject,instruction28,.reject,instruction89,.split .e,.restrictLastPruned [(65,.interval 3165 3167)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2666 2673)],instruction1,.split .e,.restrictLastPruned [(65,.interval 3215 3216)],.restrictLastPruned [(65,.interval 2701 2708)],.split .e,.split .f,.reject,.reject,.reject,instruction90,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 3265 3267)],.restrictLastPruned [(65,.interval 2736 2744)],instruction91,.split .e,.restrictLastPruned [(65,.interval 3270 3272)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2740 2748)],instruction2,.split .e,.restrictLastPruned [(65,.interval 3333 3335)],.restrictLastPruned [(65,.interval 2784 2792)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction8,.split .e,.restrictLastPruned [(65,.interval 3350 3352)],.restrictLastPruned [(65,.interval 2796 2804)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction16,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 3402 3404)],.restrictLastPruned [(65,.interval 2832 2840)],.split .e]
def states124 : List Cell := [cell 263 3995 5675 7 4 [65],cell 263 3995 5675 8 4 [65],cell 263 3998 3998 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block124 : Covers states123 states124 :=
  Covers.ofReplay (code := steps124) (by rfl)

private def steps125 : List Step := [.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 3407 3409)],.restrictLastPruned [(65,.interval 2836 2844)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction13,.split .e,.restrictLastPruned [(65,.interval 3419 3421)],.restrictLastPruned [(65,.interval 2844 2852)],.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction84,.split .e,.restrictLastPruned [(65,.interval 3460 3462)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2872 2881)],instruction1,.reject,.splitPrime .q [3,19,5,3],.split .e,.restrictLastPruned [(65,.interval 3496 3498)],.restrictLastPruned [(65,.interval 2897 2905)],.splitPrime .q [13,3,5,23,3,7],.split .e,.restrictLastPruned [(65,.interval 3525 3527)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2917 2926)],.splitPrime .q [3,11,29,3],.split .e,.restrictLastPruned [(65,.interval 3567 3569)],.restrictLastPruned [(65,.interval 2946 2955)],.split .e,.split .f,.reject,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 3598 3600)],.restrictLastPruned [(65,.interval 2966 2975)],.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [19,3,5,31,3],.reject,instruction1,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 3671 3673)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3016 3025)],.split .e,.reject,.reject,instruction7,.split .e,.restrictLastPruned [(65,.interval 3677 3680)],.restrictLastPruned [(65,.interval 3020 3030)],.split .e,.reject,.reject,.splitPrime .q [11,3,5,7,3],.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 3746 3748)],.restrictLastPruned [(65,.interval 3067 3076)],.split .e,.reject,.split .f,.reject,.reject,.splitPrime .q [3,29,13,3,11,5,3],.split .e,.restrictLastPruned [(65,.interval 3752 3755)],.restrictLastPruned [(65,.interval 3071 3080)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 3810 3812)],.restrictLastPruned [(65,.interval 3109 3119)],.split .e,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction39]
def states125 : List Cell := [cell 263 4287 4290 4 4 [65],cell 263 4306 4290 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block125 : Covers states124 states125 :=
  Covers.ofReplay (code := steps125) (by rfl)

private def steps126 : List Step := [.reject,.splitPrime .q [5,3,17],.reject,.splitPrime .q [3,5,11,3,13,41,3,7],.reject,.splitPrime .q [3,37,5,3,11,7,3,5,13,3,31],.split .e,.restrictLastPruned [(65,.interval 3966 3968)],.restrictLastPruned [(65,.interval 3212 3222)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,.splitPrime .q [47,3],.split .e,.restrictLastPruned [(65,.interval 4059 4062)],.restrictLastPruned [(65,.interval 3273 3284)],instruction13,.split .e,.restrictLastPruned [(65,.interval 4080 4082)],.restrictLastPruned [(65,.interval 3286 3297)],.splitPrime .q [3,5,17,3,23,7,3],.reject,instruction1,.reject,instruction0,.reject,instruction43,.split .e,.restrictLastPruned [(65,.interval 4183 4185)],.restrictLastPruned [(65,.interval 3353 3364)],.split .e,.reject,.reject,.splitPrime .q [3,5,37,3,7,31,3],.split .e,.restrictLastPruned [(65,.interval 4211 4213)],.restrictLastPruned [(65,.interval 3371 3382)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction0,.reject,.splitPrime .q [5,3,43],.split .e,.restrictLastPruned [(65,.interval 4288 4291)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3420 3432)],instruction3,.split .e,.restrictLastPruned [(65,.interval 4317 4319)],.restrictLastPruned [(65,.interval 3439 3451)],.splitPrime .q [3,29],.split .e,.restrictLastPruned [(65,.interval 4338 4341)],.restrictLastPruned [(65,.interval 3452 3464)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 4360 4363)],.restrictLastPruned [(65,.interval 3466 3478)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [11,3,7,5,3],.split .e,.restrictLastPruned [(65,.interval 4374 4377)],.restrictLastPruned [(65,.interval 3475 3487)],instruction1,.reject,.splitPrime .q [3,5,7,3,11,23,3,13,17,3],.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 4507 4510)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3558 3571)],instruction1,.reject,instruction3,.reject,instruction0,.reject,instruction10,.split .e,.restrictLastPruned [(65,.interval 4574 4577)],.restrictLastPruned [(65,.interval 3600 3613)],.splitPrime .q [7,3,17,5,3,23],.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 4651 4654)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3647 3661)],instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 4689 4692)],.split .f]
def states126 : List Cell := [cell 263 4763 9383 5 5 [65],cell 263 4763 9383 5 6 [65],cell 263 4763 4766 6 4 [65],cell 263 4766 4766 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block126 : Covers states125 states126 :=
  Covers.ofReplay (code := steps126) (by rfl)

private def steps127 : List Step := [.reject,.reject,.restrictLastPruned [(65,.interval 3671 3684)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction5,.reject,instruction0,.reject,instruction2,.reject,.splitPrime .q [7,3,5,29,3],.reject,instruction33,.split .e,.restrictLastPruned [(65,.interval 4807 4810)],.restrictLastPruned [(65,.interval 3743 3757)],.splitPrime .q [41,3],.split .e,.restrictLastPruned [(65,.interval 4831 4834)],.restrictLastPruned [(65,.interval 3757 3771)],.split .e,.reject,.reject,instruction23,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 4912 4915)],.restrictLastPruned [(65,.interval 3806 3820)],instruction4,.split .e,.restrictLastPruned [(65,.interval 4928 4931)],.restrictLastPruned [(65,.interval 3815 3830)],.split .e,.reject,.reject,.splitPrime .q [31,3,11,5,3],.split .e,.restrictLastPruned [(65,.interval 4952 4955)],.restrictLastPruned [(65,.interval 3830 3845)],.splitPrime .q [23,3,5],.reject,instruction5,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 5060 5063)],.restrictLastPruned [(65,.interval 3894 3909)],.split .e,.reject,.reject,.splitPrime .q [37,3,13,5,3,19,47,3,5,11,3,41],.reject,.splitPrime .q [3,23,13,3,7,5,3,11],.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 5265 5268)],.restrictLastPruned [(65,.interval 4015 4031)],.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [17,3,43],.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 5362 5365)],.restrictLastPruned [(65,.interval 4071 4087)],instruction1,.split .e,.restrictLastPruned [(65,.interval 5389 5392)],.restrictLastPruned [(65,.interval 4086 4103)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject,.splitPrime .q [3,13,11,3,17,7,3,31,5,3],.reject,.splitPrime .q [29,3,5,13,3],.split .e,.restrictLastPruned [(65,.interval 5524 5528)],.restrictLastPruned [(65,.interval 4164 4181)],.split .e,.reject,.reject,instruction1,.reject,.splitPrime .q [3,7,23,3,19,5,3],.reject,instruction8,.split .e,.restrictLastPruned [(65,.interval 5664 5667)],.restrictLastPruned [(65,.interval 4242 4260)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 5702 5705)],.restrictLastPruned [(65,.interval 4263 4281)],.splitPrime .q [43,3,37,11,3],.split .e,.restrictLastPruned [(65,.interval 5721 5724)],.restrictLastPruned [(65,.interval 4274 4292)],.split .e]
def states127 : List Cell := [cell 263 5243 8567 7 4 [65],cell 263 5243 8567 8 4 [65],cell 263 5243 8579 6 4 [65],cell 263 5266 5246 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block127 : Covers states126 states127 :=
  Covers.ofReplay (code := steps127) (by rfl)

private def steps128 : List Step := [.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [5,3,7,19,3,5],.reject,instruction17,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 5895 5899)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4371 4389)],.split .e,.reject,.reject,instruction0,.reject,.splitPrime .q [5,3,17],.reject,instruction3,.reject,instruction5,.split .e,.restrictLastPruned [(65,.interval 5994 5998)],.restrictLastPruned [(65,.interval 4425 4444)],instruction0,.split .e,.restrictLastPruned [(65,.interval 6024 6028)],.restrictLastPruned [(65,.interval 4441 4461)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 6075 6079)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4469 4489)],.splitPrime .q [37,3,5],.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 6147 6151)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4508 4528)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction16,.split .e,.restrictLastPruned [(65,.interval 6178 6182)],.restrictLastPruned [(65,.interval 4524 4544)],instruction7,.split .e,.restrictLastPruned [(65,.interval 6209 6213)],.restrictLastPruned [(65,.interval 4541 4561)],.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 6261 6265)],.restrictLastPruned [(65,.interval 4569 4589)],instruction9,.split .e,.restrictLastPruned [(65,.interval 6272 6276)],.restrictLastPruned [(65,.interval 4574 4595)],.splitPrime .q [13,3,41],.reject,instruction0,.reject,.splitPrime .q [5,3,31,11,3,5],.split .e,.restrictLastPruned [(65,.interval 6389 6393)],.restrictLastPruned [(65,.interval 4636 4658)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.splitPrime .q [3,17,47,3],.split .e,.restrictLastPruned [(65,.interval 6465 6469)],.restrictLastPruned [(65,.interval 4676 4698)],.split .e,.reject,.reject,instruction29,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 6586 6591)],.restrictLastPruned [(65,.interval 4739 4762)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 6597 6602)],.split .f]
def states128 : List Cell := [cell 263 5583 13199 5 5 [65],cell 263 5583 13199 5 6 [65],cell 263 5583 5586 6 4 [65],cell 263 5594 5586 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block128 : Covers states127 states128 :=
  Covers.ofReplay (code := steps128) (by rfl)

private def steps129 : List Step := [.reject,.reject,.restrictLastPruned [(65,.interval 4745 4767)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 6631 6636)],.restrictLastPruned [(65,.interval 4763 4785)],instruction1,.reject,.splitPrime .q [3,7,53,3,29,5,3],.split .e,.restrictLastPruned [(65,.interval 6665 6669)],.restrictLastPruned [(65,.interval 4780 4802)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [7,3,5,11,3,19],.reject,instruction0,.reject,.splitPrime .q [17,3],.split .e,.restrictLastPruned [(65,.interval 6860 6865)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4880 4903)],.split .e,.reject,.reject,instruction13,.split .e,.restrictLastPruned [(65,.interval 6895 6900)],.restrictLastPruned [(65,.interval 4898 4921)],.split .e,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 6943 6947)],.restrictLastPruned [(65,.interval 4921 4945)],.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 6978 6983)],.restrictLastPruned [(65,.interval 4939 4963)],.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [7,3,47,19,3,13,5,3],.reject,.splitPrime .q [43,3,5],.reject,instruction40,.reject,instruction10,.reject,instruction2,.reject,.splitPrime .q [41,3,5],.split .e,.restrictLastPruned [(65,.interval 7297 7302)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 5097 5122)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,23,37,3],.reject,.splitPrime .q [29,3,7,5,3],.split .e,.restrictLastPruned [(65,.interval 7411 7416)],.restrictLastPruned [(65,.interval 5152 5178)],.split .e,.reject,.reject,.splitPrime .q [17,3,5,7,3,13],.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 7580 7585)],.restrictLastPruned [(65,.interval 5233 5260)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction6,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 7646 7652)],.split .f]
def states129 : List Cell := [cell 263 5927 15299 5 5 [65],cell 263 5927 15299 5 6 [65],cell 263 5927 5930 6 4 [65],cell 263 5938 5930 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block129 : Covers states128 states129 :=
  Covers.ofReplay (code := steps129) (by rfl)

private def steps130 : List Step := [.reject,.reject,.restrictLastPruned [(65,.interval 5265 5292)],.split .e,.reject,.reject,instruction1,.reject,.splitPrime .q [3,5,13,3,11,19,3,29,7,3,41,5,3],.split .e,.restrictLastPruned [(65,.interval 7700 7705)],.restrictLastPruned [(65,.interval 5290 5317)],.split .e,.reject,.reject,instruction1,.reject,.splitPrime .q [3,5,31,3],.reject,.splitPrime .q [23,3,7],.reject,instruction0,.reject,instruction21,.split .e,.restrictLastPruned [(65,.interval 8059 8065)],.restrictLastPruned [(65,.interval 5457 5486)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 8159 8165)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 5503 5532)],.split .e,.reject,.reject,.splitPrime .q [17,3,11],.split .e,.restrictLastPruned [(65,.interval 8188 8194)],.restrictLastPruned [(65,.interval 5516 5546)],.split .e,.reject,.reject,.splitPrime .q [3,43,5,3,7],.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 8334 8341)],.restrictLastPruned [(65,.interval 5582 5612)],.splitPrime .q [3,37,7,3,17],.split .e,.restrictLastPruned [(65,.interval 8379 8386)],.restrictLastPruned [(65,.interval 5602 5633)],instruction0,.split .e,.restrictLastPruned [(65,.interval 8469 8476)],.restrictLastPruned [(65,.interval 5642 5673)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,.splitPrime .q [11,3,5,19,3,7,29,3,13],.reject,instruction27,.split .e,.restrictLastPruned [(65,.interval 8700 8707)],.restrictLastPruned [(65,.interval 5744 5776)],.split .e,.reject,.reject,instruction1,.reject,.splitPrime .q [3,5,53,3,31,13,3],.reject,.splitPrime .q [43,3,7,5,3,47,23,3,5,7,3,29],.split .e,.restrictLastPruned [(65,.interval 8923 8930)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 5840 5873)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 9170 9177)],.restrictLastPruned [(65,.interval 5945 5979)],.splitPrime .q [3,19,5,3,11],.split .e,.restrictLastPruned [(65,.interval 9187 9194)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 5952 5986)]]
def states130 : List Cell := [cell 263 6339 11963 6 4 [65],cell 263 6362 6342 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block130 : Covers states129 states130 :=
  Covers.ofReplay (code := steps130) (by rfl)

private def steps131 : List Step := [.split .e,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 9288 9296)],.restrictLastPruned [(65,.interval 5994 6029)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 9340 9347)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6016 6051)],.split .e,.reject,.reject,.splitPrime .q [31,3,23,7,3],.reject,instruction2,.reject,instruction30,.split .e,.restrictLastPruned [(65,.interval 9531 9539)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6095 6131)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 9602 9610)],.restrictLastPruned [(65,.interval 6123 6160)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction57,.split .e,.restrictLastPruned [(65,.interval 9638 9646)],.restrictLastPruned [(65,.interval 6138 6174)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.splitPrime .q [3,53,5,3,41,7,3,5,17,3],.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,.splitPrime .q [3,13,5,3,7],.reject,.splitPrime .q [3,5,29,3,17,7,3,19,11,3,37,5,3],.split .e,.restrictLastPruned [(65,.interval 10099 10108)],.restrictLastPruned [(65,.interval 6322 6361)],instruction1,.split .e,.restrictLastPruned [(65,.interval 10371 10380)],.restrictLastPruned [(65,.interval 6427 6467)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject,instruction5,.split .e,.restrictLastPruned [(65,.interval 10450 10459)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6458 6498)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction59,.split .e,.restrictLastPruned [(65,.interval 10511 10520)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6481 6521)],.split .e,.reject]
def states131 : List Cell := [cell 263 6627 12983 8 4 [65],cell 263 6627 13043 6 4 [65],cell 263 6638 6630 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block131 : Covers states130 states131 :=
  Covers.ofReplay (code := steps131) (by rfl)

private def steps132 : List Step := [.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 10571 10580)],.restrictLastPruned [(65,.interval 6504 6545)],.split .e,.reject,.reject,instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,47,3,13],.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 10818 10828)],.restrictLastPruned [(65,.interval 6597 6639)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.splitPrime .q [17,3,7,5,3],.reject,instruction1,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 11009 11019)],.restrictLastPruned [(65,.interval 6667 6710)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 11117 11127)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6706 6750)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,11,31,3,17,5,3],.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 11315 11326)],.restrictLastPruned [(65,.interval 6778 6822)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,5,43,3,19,41,3],.reject,instruction4,.reject,.splitPrime .q [5,3,13,11,3,5,23,3,47],.split .e,.restrictLastPruned [(65,.interval 11587 11598)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6875 6920)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.splitPrime .q [3,7,19,3,11,5,3],.split .e,.restrictLastPruned [(65,.interval 11821 11832)],.split .f,.reject,.reject,.split .f,.reject]
def states132 : List Cell := [cell 263 6867 23655 5 6 [65],cell 263 6867 23663 5 4 [65],cell 263 6867 6870 6 4 [65],cell 263 6898 6870 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block132 : Covers states131 states132 :=
  Covers.ofReplay (code := steps132) (by rfl)

private def steps133 : List Step := [.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6956 7003)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction8,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 12160 12171)],.restrictLastPruned [(65,.interval 7072 7120)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 12184 12196)],.restrictLastPruned [(65,.interval 7081 7129)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 12234 12246)],.restrictLastPruned [(65,.interval 7097 7146)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,23,5,3,7,59,3,5,11,3],.split .e,.restrictLastPruned [(65,.interval 12259 12271)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7106 7154)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction47,.reject,.splitPrime .q [3,31,5,3,11],.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 12800 12812)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7284 7335)],.split .e,.reject,.reject,instruction48,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 13015 13028)],.restrictLastPruned [(65,.interval 7353 7405)],instruction0,.reject,instruction2,.reject]
def states133 : List Cell := [cell 263 7078 7070 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block133 : Covers states132 states133 :=
  Covers.ofReplay (code := steps133) (by rfl)

private def steps134 : List Step := [instruction1,.split .e,.restrictLastPruned [(65,.interval 13180 13193)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7406 7458)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,.splitPrime .q [3,53,11,3],.split .e,.restrictLastPruned [(65,.interval 13292 13305)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7441 7494)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 13433 13446)],.restrictLastPruned [(65,.interval 7485 7539)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,7,5,3,43],.reject,instruction9,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 13782 13796)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7592 7647)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,17,37,3],.split .e,.restrictLastPruned [(65,.interval 13812 13825)],.restrictLastPruned [(65,.interval 7601 7656)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [5,3,59,13,3,5],.reject,.splitPrime .q [3,23],.reject,instruction0,.reject,instruction4,.split .e,.restrictLastPruned [(65,.interval 14331 14345)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7756 7813)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [5,3,19],.split .e,.restrictLastPruned [(65,.interval 14425 14440)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7783 7841)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3]
def states134 : List Cell := [cell 263 7263 7266 4 4 [65],cell 263 7274 7266 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block134 : Covers states133 states134 :=
  Covers.ofReplay (code := steps134) (by rfl)

private def steps135 : List Step := [.reject,instruction16,.split .e,.restrictLastPruned [(65,.interval 14650 14665)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7848 7907)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.splitPrime .q [3,7,41,3,13,5,3],.split .e,.restrictLastPruned [(65,.interval 14748 14763)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7876 7936)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [7,3,5,19,3],.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 15217 15233)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 8008 8070)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 15252 15268)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 8018 8079)],.split .e,.reject,.reject,.splitPrime .q [13,3,29,5,3,7],.reject,instruction3,.reject,instruction0,.reject,.splitPrime .q [7,3,11],.split .e,.restrictLastPruned [(65,.interval 15746 15763)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 8152 8216)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,47,5,3],.split .e,.restrictLastPruned [(65,.interval 15892 15909)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 8191 8255)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [61,3,5],.reject,instruction5,.split .e,.restrictLastPruned [(65,.interval 16228 16246)]]
def states135 : List Cell := [cell 263 7455 7458 6 4 [65],cell 263 7466 7458 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block135 : Covers states134 states135 :=
  Covers.ofReplay (code := steps135) (by rfl)

private def steps136 : List Step := [.restrictLastPruned [(65,.interval 8279 8345)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,37],.split .e,.restrictLastPruned [(65,.interval 16342 16360)],.restrictLastPruned [(65,.interval 8309 8375)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,19,5,3,23,11,3,5,13,3],.split .e,.restrictLastPruned [(65,.interval 16458 16476)],.restrictLastPruned [(65,.interval 8339 8405)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.splitPrime .q [53,3],.reject,instruction1,.reject,instruction7,.split .e,.restrictLastPruned [(65,.interval 17055 17075)],.restrictLastPruned [(65,.interval 8489 8558)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [19,3,5,7,3,17],.split .e,.restrictLastPruned [(65,.interval 17262 17282)],.restrictLastPruned [(65,.interval 8540 8610)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 17558 17578)],.restrictLastPruned [(65,.interval 8612 8683)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction35,.reject,.splitPrime .q [5,3,13,37,3,5,11,3],.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 18174 18196)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 8758 8831)],.split .e,.reject,.reject,.split .e,.reject,.reject]
def states136 : List Cell := [cell 263 7643 17607 6 4 [65],cell 263 7643 17639 6 4 [65],cell 263 7643 17643 6 4 [65],cell 263 7643 17663 6 4 [65],cell 263 7646 7646 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block136 : Covers states135 states136 :=
  Covers.ofReplay (code := steps136) (by rfl)

private def steps137 : List Step := [.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction84,.reject,.splitPrime .q [5,3,11,23,3,5],.reject,instruction0,.reject,instruction1,.reject,instruction19,.reject,.splitPrime .q [5,3,53,7,3,5],.split .e,.restrictLastPruned [(65,.interval 19165 19188)],.restrictLastPruned [(65,.interval 8982 9059)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,.splitPrime .q [11,3,13],.split .e,.restrictLastPruned [(65,.interval 19616 19641)],.restrictLastPruned [(65,.interval 9079 9158)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,17,5,3,7,47,3,5],.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 20299 20325)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 9300 9304)],.restrictLastPruned [(65,.interval 9223 9228)],instruction4,.split .e,.restrictLastPruned [(65,.interval 20407 20433)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 9322 9327)],.restrictLastPruned [(65,.interval 9245 9250)],instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 20907 20934)],.split .e,.restrictLastPruned [(65,.interval 9425 9430)],.restrictLastPruned [(65,.interval 9347 9352)],.splitPrime .q [3,5,31,3,7],.reject,instruction0,.reject,.splitPrime .q [11,3,59,5,3,37,17,3,5],.reject,.splitPrime .q [3,11,29,3,41,23,3,7,5,3],.reject,.splitPrime .q [13,3,5,7,3],.split .e,.restrictLastPruned [(65,.interval 22725 22756)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 9778 9783)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 9693 9699)],.split .f,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 23120 23152)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 9850 9855)],.restrictLastPruned [(65,.interval 9764 9770)],.split .f]
def states137 : List Cell := [cell 263 8003 19535 8 5 [65],cell 263 8003 19535 8 6 [65],cell 263 8006 8006 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block137 : Covers states136 states137 :=
  Covers.ofReplay (code := steps137) (by rfl)

private def steps138 : List Step := [.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 23187 23219)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 9862 9868)],.restrictLastPruned [(65,.interval 9776 9782)],.split .f,.reject,.reject,instruction33,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 23734 23768)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 9960 9965)],.restrictLastPruned [(65,.interval 9872 9878)],instruction3,.split .e,.restrictLastPruned [(65,.interval 23804 23838)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 9972 9978)],.restrictLastPruned [(65,.interval 9884 9890)],.split .f,.reject,.reject,.splitPrime .q [3,29,37,3,11,7,3,13,5,3],.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 24820 24856)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 10146 10152)],.restrictLastPruned [(65,.interval 10055 10061)],.split .f,.split .e,.reject,.reject,.reject,instruction3,.reject,.splitPrime .q [3,31,17,3,7,13,3],.split .e,.restrictLastPruned [(65,.interval 25123 25161)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 10197 10202)],.restrictLastPruned [(65,.interval 10105 10110)],instruction2,.reject,.splitPrime .q [7,3,5,61,3],.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 26486 26527)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 10414 10420)],.restrictLastPruned [(65,.interval 10318 10324)],.split .f,.reject,.reject,instruction24,.reject,instruction83,.split .e,.restrictLastPruned [(65,.interval 26825 26867)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 10466 10472)],.restrictLastPruned [(65,.interval 10369 10375)],.splitPrime .q [3,5,23,3,13,7,3],.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,.splitPrime .q [41,3,5,11,3,7],.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 29319 29368)],.split .f]
def states138 : List Cell := [cell 263 8307 58679 5 5 [65],cell 263 8307 58679 5 6 [65],cell 263 8307 8310 6 4 [65],cell 263 8314 8310 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block138 : Covers states137 states138 :=
  Covers.ofReplay (code := steps138) (by rfl)

private def steps139 : List Step := [.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 10826 10831)],.restrictLastPruned [(65,.interval 10722 10728)],.split .f,.reject,.reject,instruction1,.reject,.splitPrime .q [3,23,5,3,11,43,3,5],.reject,.splitPrime .q [3,37,47,3,53,59,3,7,5,3,13],.split .e,.restrictLastPruned [(65,.interval 30558 30611)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 10990 10996)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 10883 10890)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 31891 31948)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11158 11164)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 11048 11054)],instruction6,.reject,instruction1,.reject,.splitPrime .q [3,41,5,3],.split .e,.restrictLastPruned [(65,.interval 32958 33018)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11286 11292)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 11173 11180)],instruction1,.split .e,.restrictLastPruned [(65,.interval 33578 33641)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11357 11364)],.restrictLastPruned [(65,.interval 11243 11250)],.split .f,.reject,.split .e,.reject,.reject,instruction52,.reject,instruction1,.reject,.splitPrime .q [3,31,7,3],.split .e,.restrictLastPruned [(65,.interval 34481 34547)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11459 11465)],.restrictLastPruned [(65,.interval 11343 11350)],instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 35567 35636)]]
def states139 : List Cell := [cell 263 8519 71187 5 4 [65],cell 263 8519 71207 5 4 [65],cell 263 8519 71235 5 4 [65],cell 263 8519 8522 6 4 [65],cell 263 8522 8522 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block139 : Covers states138 states139 :=
  Covers.ofReplay (code := steps139) (by rfl)

private def steps140 : List Step := [.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11576 11583)],.restrictLastPruned [(65,.interval 11458 11465)],instruction45,.split .e,.restrictLastPruned [(65,.interval 35707 35776)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11591 11598)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 11472 11479)],instruction1,.reject,instruction40,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 37313 37388)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11755 11762)],.restrictLastPruned [(65,.interval 11633 11640)],instruction8,.split .e,.restrictLastPruned [(65,.interval 37773 37850)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11801 11807)],.restrictLastPruned [(65,.interval 11678 11685)],.split .f,.reject,.reject,.splitPrime .q [3,11,13,3,59,31,3,19,5,3,7,29,3,5],.split .e,.restrictLastPruned [(65,.interval 38402 38482)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 11861 11868)],.restrictLastPruned [(65,.interval 11737 11744)],.split .f,.reject,.reject,.splitPrime .q [3,61,7,3],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 40939 40938)],.split .e,.restrictLastPruned [(65,.interval 12093 12100)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 11964 11971)],.split .f,.reject,.reject,instruction1,.reject,.splitPrime .q [3,43,5,3],.reject,instruction26,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 42996 42995)],.split .e,.restrictLastPruned [(65,.interval 12266 12273)],.restrictLastPruned [(65,.interval 12133 12141)],instruction5,.reject,.splitPrime .q [3,11,17,3],.reject,.splitPrime .q [5,3,29,13,3,5,41,3],.split .e,.split .f,.reject]
def states140 : List Cell := [cell 263 8747 8750 5 6 [65],cell 263 8747 8750 6 4 [65],cell 263 8782 8750 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block140 : Covers states139 states140 :=
  Covers.ofReplay (code := steps140) (by rfl)

private def steps141 : List Step := [.restrictLastPruned [(65,.interval 45462 45461)],.split .e,.restrictLastPruned [(65,.interval 12459 12466)],.restrictLastPruned [(65,.interval 12322 12329)],.split .f,.reject,.reject,instruction28,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 47485 47484)],.split .e,.restrictLastPruned [(65,.interval 12606 12614)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 12466 12474)],.splitPrime .q [53,3,7,5,3],.reject,.splitPrime .q [11,3,5,7,3],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 49678 49677)],.split .e,.restrictLastPruned [(65,.interval 12756 12763)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 12612 12620)],instruction1,.reject,.splitPrime .q [3,19,43,3,11,5,3,23],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 51515 51514)],.split .e,.restrictLastPruned [(65,.interval 12874 12881)],.restrictLastPruned [(65,.interval 12727 12735)],instruction3,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 54969 54968)],.split .e,.restrictLastPruned [(65,.interval 13079 13087)],.restrictLastPruned [(65,.interval 12928 12936)],.splitPrime .q [61,3],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 55587 55586)],.split .e,.restrictLastPruned [(65,.interval 13114 13121)],.restrictLastPruned [(65,.interval 12962 12970)],instruction4,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 56537 56536)],.split .e,.restrictLastPruned [(65,.interval 13166 13174)],.restrictLastPruned [(65,.interval 13013 13021)],.splitPrime .q [5,3,41,17,3,5,11,3],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 57518 57517)],.split .e,.restrictLastPruned [(65,.interval 13218 13226)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 13064 13072)],instruction1,.reject,.splitPrime .q [3,7,67,3],.reject,.splitPrime .q [5,3,11,7,3,5],.reject,instruction12,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 65794 65793)],.split .e,.restrictLastPruned [(65,.interval 13612 13620)],.restrictLastPruned [(65,.interval 13448 13457)],instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 67096 67095)],.split .e,.restrictLastPruned [(65,.interval 13667 13675)],.restrictLastPruned [(65,.interval 13502 13510)],instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 67991 67990)],.split .e,.restrictLastPruned [(65,.interval 13703 13712)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 13538 13546)],instruction0,.reject,.splitPrime .q [5,3,7,23,3,5,13,3,19,7,3],.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 75485 75484)],.split .e,.restrictLastPruned [(65,.interval 13983 13992)],.restrictLastPruned [(65,.interval 13811 13820)],.splitPrime .q [3,29,5,3,47],.reject,instruction3,.reject,.splitPrime .q [3,7,17,3,23,19,3]]
def states141 : List Cell := [cell 263 9135 9138 4 4 [65],cell 263 9166 9138 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block141 : Covers states140 states141 :=
  Covers.ofReplay (code := steps141) (by rfl)

private def steps142 : List Step := [.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 81402 81401)],.split .e,.restrictLastPruned [(65,.interval 14174 14183)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 13997 14006)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,instruction43,.reject,instruction3,.reject,.splitPrime .q [3,43],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 92114 92113)],.split .e,.restrictLastPruned [(65,.interval 14467 14476)],.restrictLastPruned [(65,.interval 14283 14292)],.splitPrime .q [3,17,11,3,7,5,3,31],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 94584 94583)],.split .e,.restrictLastPruned [(65,.interval 14527 14536)],.restrictLastPruned [(65,.interval 14341 14350)],.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [3,5,7,3,11,41,3],.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 120034 120033)],.split .e,.restrictLastPruned [(65,.interval 15016 15025)],.restrictLastPruned [(65,.interval 14817 14827)],.split .f,.split .e,.reject,.reject,.reject,.splitPrime .q [3,59],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 124162 124161)],.split .e,.restrictLastPruned [(65,.interval 15078 15088)],.restrictLastPruned [(65,.interval 14878 14888)],.split .f,.reject,.reject,.splitPrime .q [3,13,7,3],.reject,instruction2,.reject,.splitPrime .q [31,3,5,43,3],.reject,.splitPrime .q [13,3,7,37,3],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 153893 153893)],.split .e,.restrictLastPruned [(65,.interval 15441 15450)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 15231 15241)],.split .f,.reject,.reject,.splitPrime .q [5,3,17,7,3,5,53,3],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 167949 167948)],.split .e,.restrictLastPruned [(65,.interval 15571 15581)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 15358 15368)],.split .f,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 194414 194414)],.split .e,.restrictLastPruned [(65,.interval 15770 15781)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 15551 15562)],.split .f,.reject,.split .e,.reject,.reject]
def states142 : List Cell := [cell 263 9446 9446 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block142 : Covers states141 states142 :=
  Covers.ofReplay (code := steps142) (by rfl)

private def steps143 : List Step := [.splitPrime .q [3,29],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 197864 197864)],.split .e,.restrictLastPruned [(65,.interval 15793 15803)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 15573 15584)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,.splitPrime .q [5,3,7,11,3,5,47,3],.reject,.splitPrime .q [7,3,67],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 262714 262715)],.split .e,.restrictLastPruned [(65,.interval 16110 16121)],.restrictLastPruned [(65,.interval 15882 15893)],.splitPrime .q [3,11,5,3,19,13,3,5,17,3,7],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 289631 289632)],.split .e,.restrictLastPruned [(65,.interval 16202 16213)],.restrictLastPruned [(65,.interval 15971 15982)],.split .f,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 449671 449674)],.split .e,.restrictLastPruned [(65,.interval 16532 16542)],.restrictLastPruned [(65,.interval 16291 16303)],.split .f,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 468028 468031)],.split .e,.restrictLastPruned [(65,.interval 16555 16566)],.restrictLastPruned [(65,.interval 16314 16326)],instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 509581 509585)],.split .e,.restrictLastPruned [(65,.interval 16603 16614)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 16361 16372)],.split .f,.reject,.reject,instruction1,.reject,.splitPrime .q [3,5,11,3,17],.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 912741 912755)],.split .e,.restrictLastPruned [(65,.interval 16846 16857)],.restrictLastPruned [(65,.interval 16596 16608)],.split .f,.reject,.reject,.splitPrime .q [61,3,7,5,3,11],.reject,.splitPrime .q [3,5,7,3,47,29,3,37,13,3,23,5,3,43],.reject,.splitPrime .q [3,5,31,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 17449 17461)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 17181 17193)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction6,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 17578 17590)],.restrictLastPruned [(65,.interval 17307 17319)],.split .f,.reject,.reject,.splitPrime .q [7,3,19,5,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 17657 17669)],.split .f,.reject,.reject]
def states143 : List Cell := [cell 263 9755 35319 7 4 [65],cell 263 9755 35339 7 4 [65],cell 263 9755 9758 8 4 [65],cell 263 9778 9758 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block143 : Covers states142 states143 :=
  Covers.ofReplay (code := steps143) (by rfl)

private def steps144 : List Step := [.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 17382 17395)],.split .f,.reject,.reject,.splitPrime .q [67,3,5,59,3,13],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 17815 17827)],.restrictLastPruned [(65,.interval 17536 17549)],.split .f,.reject,.reject,instruction5,.reject,.splitPrime .q [3,17,5,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 18083 18096)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 17796 17809)],.splitPrime .q [7,3,5,13,3],.reject,instruction1,.reject,instruction0,.reject,instruction6,.reject,instruction13,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 18553 18566)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 18251 18265)],.split .f,.reject,.split .e,.reject,.reject,instruction3,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 18666 18680)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 18360 18374)],.split .f,.reject,.reject,instruction17,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 18896 18909)],.restrictLastPruned [(65,.interval 18582 18597)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,.splitPrime .q [5,3,13,17,3,5],.reject,instruction5,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 19189 19202)],.restrictLastPruned [(65,.interval 18865 18880)],instruction18,.reject,instruction0,.reject,instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 19428 19442)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 19096 19111)],instruction1,.reject,.splitPrime .q [3,5,29,3],.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 19702 19716)],.restrictLastPruned [(65,.interval 19361 19376)],.splitPrime .q [3,11,47,3,7,5,3],.reject,.splitPrime .q [71,3,5,7,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 19982 19997)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 19632 19647)],.splitPrime .q [31,3,13]]
def states144 : List Cell := [cell 263 10103 10106 4 4 [65],cell 263 10118 10106 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block144 : Covers states143 states144 :=
  Covers.ofReplay (code := steps144) (by rfl)

private def steps145 : List Step := [.reject,.splitPrime .q [3,61,5,3,37,11,3,5],.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 20593 20608)],.restrictLastPruned [(65,.interval 20221 20237)],.split .f,.reject,.reject,instruction10,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 20659 20674)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 20285 20301)],instruction29,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 20758 20774)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 20381 20397)],instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 20960 20976)],.restrictLastPruned [(65,.interval 20575 20591)],.split .f,.split .e,.reject,.reject,.reject,instruction3,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 20993 21009)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 20607 20624)],.split .f,.reject,.reject,instruction18,.reject,instruction5,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 21198 21214)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 20804 20821)],.splitPrime .q [3,47,5,3,23,7,3,5,11,3,53,37,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 21302 21318)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 20904 20921)],instruction33,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 21795 21812)],.restrictLastPruned [(65,.interval 21379 21397)],.split .f,.reject,.split .e,.reject,.reject,.splitPrime .q [5,3,7,13,3,5],.reject,instruction0,.reject,.splitPrime .q [7,3,31],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 22232 22249)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 21799 21817)],.split .f,.split .e,.reject,.reject,.reject,.splitPrime .q [3,71,5,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 22380 22398)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 21942 21961)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.splitPrime .q [29,3,5],.reject,.splitPrime .q [3,7,11,3,41],.reject,.splitPrime .q [3,13,5,3,17,23,3,5],.reject,instruction0]
def states145 : List Cell := [cell 263 10455 10458 4 4 [65],cell 263 10462 10458 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block145 : Covers states144 states145 :=
  Covers.ofReplay (code := steps145) (by rfl)

private def steps146 : List Step := [.reject,instruction1,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 23425 23444)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 22945 22965)],.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [13,3,7,5,3,29,59,3,5,7,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 23505 23524)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 23022 23042)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.splitPrime .q [19,3,23,11,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 23996 24016)],.restrictLastPruned [(65,.interval 23493 23514)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 24248 24268)],.restrictLastPruned [(65,.interval 23734 23755)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,.splitPrime .q [3,5,17,3,11,67,3],.reject,instruction4,.reject,instruction2,.reject,.splitPrime .q [47,3,5,13,3,17],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 25028 25050)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 24481 24504)],.split .f,.reject,.reject,.splitPrime .q [3,7,73,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 25342 25364)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 24782 24804)],.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [5,3,19,7,3,5],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 25571 25593)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 25000 25023)],instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 25896 25918)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 25310 25334)],.splitPrime .q [53,3,11,23,3,31,5,3,7,41,3,5,19,3]]
def states146 : List Cell := [cell 263 10703 10706 4 4 [65],cell 263 10762 10706 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block146 : Covers states145 states146 :=
  Covers.ofReplay (code := steps146) (by rfl)

private def steps147 : List Step := [.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 25990 26012)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 25400 25424)],.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction4,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 26713 26737)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 26091 26116)],.splitPrime .q [17,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 26862 26885)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 26232 26257)],.split .f,.reject,.reject,instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 27011 27035)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 26375 26400)],.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction15,.reject,instruction5,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 27521 27545)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 26860 26887)],.split .f,.reject,.reject,instruction1,.reject,.splitPrime .q [3,11,5,3,61],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 27676 27701)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 27009 27035)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.reject,instruction0,.split .e,.reject]
def states147 : List Cell := [cell 263 10875 10878 6 4 [65],cell 263 10882 10878 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block147 : Covers states146 states147 :=
  Covers.ofReplay (code := steps147) (by rfl)

private def steps148 : List Step := [.split .e,.restrictLastPruned [(65,.interval 28152 28178)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 27462 27489)],instruction1,.reject,instruction12,.reject,.splitPrime .q [3,7,5,3,53,43,3,5,7,3],.reject,instruction10,.reject,instruction1,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 29316 29343)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 28568 28597)],.split .f,.reject,.reject,.splitPrime .q [5,3,11,17,3,5,23,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 29430 29458)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 28677 28706)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 29957 29985)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 29176 29206)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,.splitPrime .q [7,3,37,5,3],.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 30498 30528)],.restrictLastPruned [(65,.interval 29689 29721)],.split .f,.reject,.reject,instruction3,.reject,instruction0,.reject,.splitPrime .q [11,3,7,29,3,23,5,3,31,7,3,5],.reject,.splitPrime .q [3,67],.reject,instruction18,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 32090 32122)],.restrictLastPruned [(65,.interval 31196 31230)],instruction13,.reject,.splitPrime .q [3,5,37,3],.reject,.splitPrime .q [7,3,29,11,3,13,5,3,71,31,3,5,41,3,7],.reject,.splitPrime .q [3,17,13,3,43,5,3],.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 34562 34598)],.restrictLastPruned [(65,.interval 33527 33565)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,instruction3,.reject,instruction0,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 35017 35055)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 33956 33995)]]
def states148 : List Cell := [cell 263 11306 11306 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block148 : Covers states147 states148 :=
  Covers.ofReplay (code := steps148) (by rfl)

private def steps149 : List Step := [instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 35094 35132)],.restrictLastPruned [(65,.interval 34028 34067)],instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 35249 35287)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 34173 34213)],.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction7,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 35327 35365)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 34246 34286)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.splitPrime .q [53,3,5,7,3,13],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 35720 35759)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 34616 34656)],.split .f,.reject,.reject,instruction16,.reject,instruction0,.reject,.splitPrime .q [5,3,41],.reject,instruction11,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 37029 37071)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 35844 35887)],instruction35,.reject,.splitPrime .q [7,3,59,5,3,17,11,3,5],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 37715 37758)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 36486 36530)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 38784 38829)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 37486 37533)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction5,.reject,.splitPrime .q [3,11,5,3,13,7,3,5,73,3,29,23,3,53],.split .e]
def states149 : List Cell := [cell 263 11499 11502 5 4 [65],cell 263 11499 11502 6 4 [65],cell 263 11558 11502 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block149 : Covers states148 states149 :=
  Covers.ofReplay (code := steps149) (by rfl)

private def steps150 : List Step := [.reject,.split .e,.restrictLastPruned [(65,.interval 39152 39198)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 37830 37877)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction13,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 40785 40834)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 39352 39403)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction14,.reject,instruction4,.reject,instruction58,.reject,instruction36,.reject,instruction3,.reject,.splitPrime .q [3,7,19,3,13],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 43079 43133)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 41483 41539)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 43743 43799)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 42099 42156)],.split .f,.reject,.split .e,.reject,.reject,instruction2,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 43969 44025)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 42308 42365)],.split .f,.reject,.reject,instruction1,.reject,instruction3,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 44426 44483)],.split .f]
def states150 : List Cell := [cell 263 11703 88907 7 5 [65],cell 263 11703 88907 7 6 [65],cell 263 11703 11706 8 4 [65],cell 263 11714 11706 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block150 : Covers states149 states150 :=
  Covers.ofReplay (code := steps150) (by rfl)

private def steps151 : List Step := [.reject,.reject,.restrictLastPruned [(65,.interval 42731 42789)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 44774 44832)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 43053 43112)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction6,.reject,instruction1,.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 45365 45424)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 43599 43660)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction7,.reject,instruction1,.reject,.splitPrime .q [3,5,7,3,43,71,3],.reject,.splitPrime .q [17,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 47222 47285)],.restrictLastPruned [(65,.interval 45311 45377)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [5,3,19,23,3,5,61,3,31],.reject,instruction0,.reject,.splitPrime .q [7,3,17,5,3],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 49217 49285)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 47145 47215)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [13,3,5,19,3,11],.reject,.splitPrime .q [3,7,59,3,67,5,3,47,7,3,5,43,3],.reject,.splitPrime .q [31,3]]
def states151 : List Cell := [cell 263 11963 11966 4 4 [65],cell 263 11974 11966 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block151 : Covers states150 states151 :=
  Covers.ofReplay (code := steps151) (by rfl)

private def steps152 : List Step := [.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 53205 53283)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 50792 50872)],.split .f,.reject,.reject,.splitPrime .q [53,3,13,5,3,7,17,3,5],.split .e,.reject,.split .e,.restrictLastPruned [(65,.interval 53684 53763)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.restrictLastPruned [(65,.interval 51301 51309)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 51228 51236)],instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(65,52642978375505177986829361532)],.restrictLastPruned [(65,.interval 55335 55334)],.split .f,.restrictLastPruned [(65,.interval 52807 52815)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 52730 52738)],.splitPrime .q [7,3,11,13,3,19,5,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,52783342024687064135467373322)],.restrictLastPruned [(65,.interval 55676 55675)],.split .f,.restrictLastPruned [(65,.interval 53117 53126)],.restrictLastPruned [(65,.interval 53039 53048)],.splitPrime .q [37,3,5],.reject,instruction5,.reject,instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(65,53916380804725190127465233305)],.restrictLastPruned [(65,.interval 58548 58547)],.split .f,.restrictLastPruned [(65,.interval 55723 55733)],.restrictLastPruned [(65,.interval 55639 55648)],instruction28,.reject,.splitPrime .q [5,3,73,11,3,5],.split .e,.reject,.split .e,.split .f,.cofactors [(65,54274167340179561397888371211)],.restrictLastPruned [(65,.interval 59500 59499)],.split .f,.restrictLastPruned [(65,.interval 56585 56595)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 56498 56508)],.split .e,.reject,.reject,instruction12,.split .e,.reject,.split .e,.split .f,.cofactors [(65,54778056415639843762306659836)],.restrictLastPruned [(65,.interval 60881 60880)],.split .f,.restrictLastPruned [(65,.interval 57832 57843)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 57741 57752)],.splitPrime .q [3,59],.split .e,.reject,.split .e,.split .f,.cofactors [(65,54995079520910284386203165560)],.restrictLastPruned [(65,.interval 61490 61489)],.split .f,.restrictLastPruned [(65,.interval 58382 58392)],.restrictLastPruned [(65,.interval 58289 58300)],instruction7]
def states152 : List Cell := [cell 263 12159 12162 4 4 [65],cell 263 12178 12162 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block152 : Covers states151 states152 :=
  Covers.ofReplay (code := steps152) (by rfl)

private def steps153 : List Step := [.split .e,.reject,.split .e,.split .f,.cofactors [(65,55212746850077632214563187606)],.restrictLastPruned [(65,.interval 62111 62110)],.split .f,.restrictLastPruned [(65,.interval 58941 58951)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 58847 58858)],instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,55576960800524707919861652910)],.restrictLastPruned [(65,.interval 63171 63170)],.split .f,.restrictLastPruned [(65,.interval 59894 59905)],.restrictLastPruned [(65,.interval 59797 59808)],.split .e,.reject,.reject,instruction9,.reject,.splitPrime .q [17,3,31,41,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,56016392679919268789892731303)],.restrictLastPruned [(65,.interval 64486 64485)],.split .f,.restrictLastPruned [(65,.interval 61075 61087)],.restrictLastPruned [(65,.interval 60975 60987)],.splitPrime .q [5,3,29],.reject,instruction14,.split .e,.reject,.split .e,.split .f,.cofactors [(65,56754563567699722936874400556)],.restrictLastPruned [(65,.interval 66793 66792)],.split .f,.restrictLastPruned [(65,.interval 63139 63152)],.restrictLastPruned [(65,.interval 63033 63045)],instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,57126372912395021672829171546)],.restrictLastPruned [(65,.interval 68003 68002)],.split .f,.restrictLastPruned [(65,.interval 64219 64232)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 64109 64123)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,17,7,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,57200953453800981714241165690)],.restrictLastPruned [(65,.interval 68249 68249)],.split .f,.restrictLastPruned [(65,.interval 64439 64452)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 64329 64342)],instruction36,.reject,.splitPrime .q [3,5,47,3,61],.split .e,.reject,.split .e,.split .f,.cofactors [(65,57875469128454351008679366996)],.restrictLastPruned [(65,.interval 70546 70546)],.split .f,.restrictLastPruned [(65,.interval 66482 66496)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 66365 66380)],.split .e,.reject,.reject,.splitPrime .q [3,7,31,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,58328448495784151290462128954)],.restrictLastPruned [(65,.interval 72158 72157)],.split .f,.restrictLastPruned [(65,.interval 67911 67925)],.restrictLastPruned [(65,.interval 67789 67804)],.split .e,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [5,3,37,7,3,5,23,3,41,11,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,58707958104734373422710296090)]]
def states153 : List Cell := [cell 263 12347 12350 7 6 [65],cell 263 12347 12350 8 4 [65],cell 263 12394 12350 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block153 : Covers states152 states153 :=
  Covers.ofReplay (code := steps153) (by rfl)

private def steps154 : List Step := [.restrictLastPruned [(65,.interval 73552 73551)],.split .f,.restrictLastPruned [(65,.interval 69144 69160)],.restrictLastPruned [(65,.interval 69019 69034)],.split .e,.reject,.reject,instruction1,.reject,instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(65,59703351059723257182657134421)],.restrictLastPruned [(65,.interval 77421 77420)],.split .f,.restrictLastPruned [(65,.interval 72551 72568)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 72414 72431)],.split .e,.reject,.reject,instruction13,.split .e,.reject,.split .e,.split .f,.cofactors [(65,59857604517267833785991316845)],.restrictLastPruned [(65,.interval 78049 78048)],.split .f,.restrictLastPruned [(65,.interval 73102 73120)],.restrictLastPruned [(65,.interval 72964 72981)],.split .e,.reject,.reject,instruction3,.reject,instruction0,.reject,instruction47,.reject,.splitPrime .q [3,23,5,3,17,79,3,5],.split .e,.reject,.split .e,.split .f,.cofactors [(65,60867550319934196502055997117)],.restrictLastPruned [(65,.interval 82375 82374)],.split .f,.restrictLastPruned [(65,.interval 76882 76902)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 76730 76750)],.split .e,.reject,.reject,instruction48,.split .e,.reject,.split .e,.split .f,.cofactors [(65,61574192421070671840566469868)],.restrictLastPruned [(65,.interval 85638 85637)],.split .f,.restrictLastPruned [(65,.interval 79716 79737)],.restrictLastPruned [(65,.interval 79554 79574)],.split .e,.reject,.reject,instruction6,.split .e,.reject,.split .e,.split .f,.cofactors [(65,61969420044633138015669764091)],.restrictLastPruned [(65,.interval 87556 87555)],.split .f,.restrictLastPruned [(65,.interval 81375 81397)],.restrictLastPruned [(65,.interval 81206 81228)],.split .e,.reject,.reject,instruction2,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,62446201194213922251353868538)],.restrictLastPruned [(65,.interval 89965 89964)],.split .f,.restrictLastPruned [(65,.interval 83451 83474)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 83275 83298)],instruction3,.reject,.splitPrime .q [3,11,61,3],.reject,.splitPrime .q [19,3,7,5,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,63166524808934146722337995989)],.restrictLastPruned [(65,.interval 93819 93818)],.split .f,.restrictLastPruned [(65,.interval 86756 86781)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 86566 86591)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction9,.reject]
def states154 : List Cell := [cell 263 12622 12606 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block154 : Covers states153 states154 :=
  Covers.ofReplay (code := steps154) (by rfl)

private def steps155 : List Step := [.splitPrime .q [59,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,64136628455030673960992250232)],.restrictLastPruned [(65,.interval 99463 99462)],.split .f,.restrictLastPruned [(65,.interval 91559 91587)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 91349 91377)],.split .e,.reject,.reject,.splitPrime .q [71,3],.reject,instruction2,.reject,instruction30,.reject,instruction24,.reject,instruction17,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,.splitPrime .q [3,23],.split .e,.reject,.split .e,.split .f,.cofactors [(65,66443638982605675526155150769)],.restrictLastPruned [(65,.interval 115466 115465)],.split .f,.restrictLastPruned [(65,.interval 104943 104980)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 104672 104709)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction5,.split .e,.reject,.split .e,.split .f,.cofactors [(65,66694458145302841059071768508)],.restrictLastPruned [(65,.interval 117471 117470)],.split .f,.restrictLastPruned [(65,.interval 106597 106635)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 106318 106356)],.split .e,.reject,.reject,instruction46,.reject,instruction8,.reject,.splitPrime .q [3,37,19,3,43,13,3,11,5,3,7],.split .e,.reject,.split .e,.split .f,.cofactors [(65,67704842634816672905460637128)],.restrictLastPruned [(65,.interval 126197 126196)],.split .f,.restrictLastPruned [(65,.interval 113730 113774)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 113415 113458)],.split .e,.reject,.reject,instruction3,.split .e,.reject,.split .e,.split .f,.cofactors [(65,68726663955534428882588843139)],.restrictLastPruned [(65,.interval 136241 136240)],.split .f,.restrictLastPruned [(65,.interval 121822 121872)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 121463 121513)],.split .e,.reject,.reject,.split .e,.reject,.reject,.splitPrime .q [3,59,7,3,41,47,3,17,5,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,68983916359366838059545803878)],.restrictLastPruned [(65,.interval 138994 138993)],.split .f,.restrictLastPruned [(65,.interval 124017 124069)],.restrictLastPruned [(65,.interval 123646 123698)],.split .e,.reject,.reject]
def states155 : List Cell := [cell 263 12855 247335 8 6 [65],cell 263 12898 12858 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block155 : Covers states154 states155 :=
  Covers.ofReplay (code := steps155) (by rfl)

private def steps156 : List Step := [.split .e,.reject,.reject,instruction1,.reject,.splitPrime .q [3,5,11,3,7,23,3,29],.split .e,.reject,.split .e,.split .f,.cofactors [(65,70020154667049572513658056578)],.restrictLastPruned [(65,.interval 151154 151153)],.split .f,.restrictLastPruned [(65,.interval 133604 133665)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 133177 133237)],.split .e,.reject,.reject,instruction0,.reject,instruction36,.split .e,.reject,.split .e,.split .f,.cofactors [(65,70980254951107253652635968240)],.restrictLastPruned [(65,.interval 164230 164229)],.split .f,.restrictLastPruned [(65,.interval 143716 143786)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 143224 143294)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction11,.reject,.splitPrime .q [43,3,73,67,3,7,5,3,23,17,3,5,7,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,71773107406951703730279680487)],.restrictLastPruned [(65,.interval 176657 176656)],.split .f,.restrictLastPruned [(65,.interval 153140 153220)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 152665 152665)],.restrictLastPruned [(65,.interval 152585 152586)],.splitPrime .q [11,3,61],.split .e,.reject,.split .e,.split .f,.cofactors [(65,73109265599430887809621196499)],.restrictLastPruned [(65,.interval 201937 201937)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(65,1254626990845930007119843518689386)],.restrictLastPruned [(65,.interval 171776 171776)],.split .e,.restrictLastPruned [(65,.interval 171185 171184)],.restrictLastPruned [(65,.interval 171084 171085)],.splitPrime .q [3,47,5,3,13,31,3,5],.reject,instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(65,74282283962102402505623008767)],.restrictLastPruned [(65,.interval 230249 230248)],.split .f,.split .e,.cofactors [(65,1274757141060118558223588182214054)],.restrictLastPruned [(65,.interval 191834 191835)],.split .e,.restrictLastPruned [(65,.interval 191105 191104)],.restrictLastPruned [(65,.interval 190979 190981)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.reject,.splitPrime .q [3,79,7,3],.split .e,.reject,.split .e,.split .f]
def states156 : List Cell := [cell 263 13107 13110 7 5 [65],cell 263 13107 13110 7 6 [65],cell 263 13107 13110 8 4 [65],cell 263 13126 13110 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block156 : Covers states155 states156 :=
  Covers.ofReplay (code := steps156) (by rfl)

private def steps157 : List Step := [.cofactors [(65,74554973022979866253211647079)],.restrictLastPruned [(65,.interval 237908 237908)],.split .f,.split .e,.cofactors [(65,1279436753870891355297578499623507)],.restrictLastPruned [(65,.interval 197120 197121)],.split .e,.restrictLastPruned [(65,.interval 196352 196351)],.restrictLastPruned [(65,.interval 196219 196221)],instruction2,.split .e,.reject,.split .e,.split .f,.cofactors [(65,75011122335747742172035821021)],.restrictLastPruned [(65,.interval 251837 251837)],.split .f,.split .e,.cofactors [(65,1287264725263601419787181810868826)],.restrictLastPruned [(65,.interval 206585 206586)],.split .e,.restrictLastPruned [(65,.interval 205744 205743)],.restrictLastPruned [(65,.interval 205598 205600)],instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,75285814690413254779130458890)],.restrictLastPruned [(65,.interval 260983 260983)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(65,1291978716568488095120098595263022)],.restrictLastPruned [(65,.interval 212697 212698)],.split .e,.restrictLastPruned [(65,.interval 211808 211807)],.restrictLastPruned [(65,.interval 211653 211655)],instruction3,.split .e,.reject,.split .e,.split .f,.cofactors [(65,75377546242233479586950161612)],.restrictLastPruned [(65,.interval 264177 264177)],.split .f,.split .e,.cofactors [(65,1293552920328876157323317424096980)],.restrictLastPruned [(65,.interval 214813 214815)],.split .e,.restrictLastPruned [(65,.interval 213907 213906)],.restrictLastPruned [(65,.interval 213749 213751)],.split .e,.reject,.reject,instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(65,75653243912591419574072212008)],.restrictLastPruned [(65,.interval 274234 274233)],.split .f,.split .e,.cofactors [(65,1298284163841013155939940139615834)],.restrictLastPruned [(65,.interval 221413 221415)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 220453 220452)],.restrictLastPruned [(65,.interval 220285 220287)],.splitPrime .q [29,3,7,11,3,19,5,3],.reject,instruction8,.split .e,.reject,.split .e,.split .f,.cofactors [(65,76670610393128757632397820399)],.restrictLastPruned [(65,.interval 318501 318501)],.split .f,.split .e,.cofactors [(65,1315743174482121056117739863550217)],.restrictLastPruned [(65,.interval 249390 249393)],.split .e,.restrictLastPruned [(65,.interval 248182 248181)],.restrictLastPruned [(65,.interval 247970 247972)],.splitPrime .q [3,11,17,3,13],.reject,.splitPrime .q [3,37,5,3,7,19,3,5],.split .e,.reject,.split .e,.split .f,.cofactors [(65,77604361574358214947251806490)],.restrictLastPruned [(65,.interval 372871 372871)],.split .f,.split .e,.cofactors [(65,1331767264248300310656850549809522)],.restrictLastPruned [(65,.interval 281524 281527)],.split .e,.restrictLastPruned [(65,.interval 279996 279995)],.restrictLastPruned [(65,.interval 279726 279729)],.splitPrime .q [3,29,7,3,17,61,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,78452006301892514424997909960)],.restrictLastPruned [(65,.interval 440100 440100)],.split .f,.split .e,.cofactors [(65,1346313682477141498263205785274267)],.restrictLastPruned [(65,.interval 318214 318218)],.split .e,.restrictLastPruned [(65,.interval 316275 316275)],.restrictLastPruned [(65,.interval 315931 315936)],instruction2,.reject,instruction1,.reject,.splitPrime .q [3,5,59,3,7],.reject,instruction16,.split .e]
def states157 : List Cell := [cell 263 13347 13350 5 4 [65],cell 263 13347 13350 6 4 [65],cell 263 13358 13350 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block157 : Covers states156 states157 :=
  Covers.ofReplay (code := steps157) (by rfl)

private def steps158 : List Step := [.reject,.split .e,.split .f,.cofactors [(65,80168108377897894815105839202)],.restrictLastPruned [(65,.interval 685173 685175)],.split .f,.split .e,.cofactors [(65,1375763684004988843672924185506603)],.restrictLastPruned [(65,.interval 429173 429182)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 425699 425699)],.restrictLastPruned [(65,.interval 425075 425085)],.split .e,.reject,.reject,.splitPrime .q [3,41,5,3],.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,80939790555706617346039425464)],.restrictLastPruned [(65,.interval 908197 908202)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(65,1389006510077654343022141815701855)],.restrictLastPruned [(65,.interval 507160 507172)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 502343 502343)],.restrictLastPruned [(65,.interval 501474 501488)],.splitPrime .q [3,5,37,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,81036641057190233572501014689)],.restrictLastPruned [(65,.interval 946609 946614)],.split .f,.split .e,.cofactors [(65,1390668560055068586525343584928084)],.restrictLastPruned [(65,.interval 518915 518928)],.split .e,.restrictLastPruned [(65,.interval 513876 513877)],.restrictLastPruned [(65,.interval 512968 512982)],.split .e,.reject,.reject,instruction1,.reject,instruction18,.reject,instruction7,.split .e,.reject,.split .e,.split .f,.cofactors [(65,81912211887687704775742050390)],.restrictLastPruned [(65,.interval 1525597 1525611)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(65,1405694217710533275326975900353896)],.restrictLastPruned [(65,.interval 655181 655202)],.split .e,.restrictLastPruned [(65,.interval 647219 647221)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 645778 645801)],.splitPrime .q [11,3,5,7,3,53],.reject,instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(65,83090653452492613102005136300)],.split .f,.cofactors [(65,3766772523070194584514107176536179107)],.restrictLastPruned [(65,.interval 8048025 8048024)],.split .f,.split .e,.cofactors [(65,1425917435413740892851417207783699)],.restrictLastPruned [(65,.interval 1004795 1004847)],.split .e,.restrictLastPruned [(65,.interval 986344 986349)],.restrictLastPruned [(65,.interval 983001 983057)],.splitPrime .q [23,3,11,5,3,17,43,3,5,29,3],.reject,instruction1,.reject,.splitPrime .q [3,67,7,3,13,5,3],.split .e,.reject,.split .e,.reject,.split .f,.split .e,.cofactors [(65,1451502396514778107398866796494276)],.split .e,.cofactors [(65,24909232542013585738572213618982985354)],.restrictLastPruned [(65,.interval 2970085 2970086)],.split .e,.restrictLastPruned [(65,.interval 2816002 2816053)],.split .f,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 2789332 2789382)],.restrictLastPruned [(65,.interval 2788928 2788978)],.split .f,.reject,.reject,instruction1,.split .e,.reject]
def states158 : List Cell := [cell 263 13559 13562 6 4 [65],cell 263 13562 13562 4 4 [65],cell0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block158 : Covers states157 states158 :=
  Covers.ofReplay (code := steps158) (by rfl)

private def steps159 : List Step := [.split .e,.reject,.split .f,.reject,.split .e,.split .f,.cofactors [(65,67337060350422765917575083235346016641546)],.restrictLastPruned [(65,.interval 161988318 161988330)],.split .e,.split .f,.cofactors [(65,1155571288749991294467060835650200419597907308)],.restrictLastPruned [(65,.interval 104507694 104507699)],.split .f,.split .e,.cofactors [(65,19830758885210613790984185747149305816918995005464)],.restrictLastPruned [(65,.interval 104011820 104011852)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 103944578 103944582)],.restrictLastPruned [(65,.interval 103942407 103942444)],.split .e,.reject,.reject,.reject,instruction37,instruction27,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(65,.interval 163 165)],.split .e,.reject,.split .f,.reject,.reject,instruction5,.restrictLastPruned [(65,.interval 170 172)],instruction0,.restrictLastPruned [(65,.interval 177 179)],.split .e,.split .f,.reject,.reject,.reject,instruction10,.restrictLastPruned [(65,.interval 182 184)],instruction2,.restrictLastPruned [(65,.interval 189 191)],instruction1,.restrictLastPruned [(65,.interval 196 199)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 218 221)],instruction22,.restrictLastPruned [(65,.interval 221 224)],instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 263 267)],instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 309 315)],.split .e,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 320 326)],.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 325 332)],.split .e,.reject,.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 342 348)],instruction0,.reject,instruction1]
def states159 : List Cell := [cell 275 623 626 4 4 [65],cell 275 626 626 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block159 : Covers states158 states159 :=
  Covers.ofReplay (code := steps159) (by rfl)

private def steps160 : List Step := [.reject,instruction0,.restrictLastPruned [(65,.interval 369 377)],.split .e,.reject,.reject,instruction25,.restrictLastPruned [(65,.interval 374 383)],instruction3,.restrictLastPruned [(65,.interval 394 403)],.split .e,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 403 412)],.split .e,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 420 430)],.split .e,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 426 436)],.split .e,.reject,.reject,instruction26,.restrictLastPruned [(65,.interval 434 445)],.split .e,.reject,.reject,instruction5,.reject,instruction12,.restrictLastPruned [(65,.interval 455 467)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.restrictLastPruned [(65,.interval 497 512)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction7,.restrictLastPruned [(65,.interval 510 525)],.split .e,.reject,.reject,instruction1,.reject,instruction9,.restrictLastPruned [(65,.interval 528 544)],.split .e,.reject,.reject,instruction1,.reject,instruction18,.restrictLastPruned [(65,.interval 547 565)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 557 575)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 596 617)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction29,.restrictLastPruned [(65,.interval 603 624)],.split .e,.reject,.reject,instruction30,.reject,instruction0,.restrictLastPruned [(65,.interval 636 660)],.split .e,.reject,.reject,.split .e,.reject]
def states160 : List Cell := [cell 275 975 1307 6 4 [65],cell 275 975 1319 4 4 [65],cell 275 982 978 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block160 : Covers states159 states160 :=
  Covers.ofReplay (code := steps160) (by rfl)

private def steps161 : List Step := [.reject,.split .e,.split .f,.reject,.reject,.reject,instruction38,.restrictLastPruned [(65,.interval 643 667)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 657 682)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction41,.restrictLastPruned [(65,.interval 674 701)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction42,.restrictLastPruned [(65,.interval 699 727)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 731 762)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction39,.restrictLastPruned [(65,.interval 742 774)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction10,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 783 819)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 787 823)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.restrictLastPruned [(65,.interval 845 887)]]
def states161 : List Cell := [cell 275 1203 1691 4 4 [65],cell 275 1203 1707 4 4 [65],cell 275 1203 1719 4 4 [65],cell 275 1203 1727 4 4 [65],cell 275 1203 1763 4 4 [65],cell 275 1203 1767 4 4 [65],cell 275 1203 1775 4 4 [65],cell 275 1214 1206 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block161 : Covers states160 states161 :=
  Covers.ofReplay (code := steps161) (by rfl)

private def steps162 : List Step := [.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction12,.reject,instruction0,.restrictLastPruned [(65,.interval 869 913)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction49,.reject,instruction9,.restrictLastPruned [(65,.interval 906 954)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction6,.restrictLastPruned [(65,.interval 939 990)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 952 1005)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 964 1019)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject]
def states162 : List Cell := [cell 275 1319 1955 6 4 [65],cell 275 1319 1983 4 4 [65],cell 275 1319 1995 4 4 [65],cell 275 1319 2019 4 4 [65],cell 275 1319 2027 4 4 [65],cell 275 1319 2039 4 4 [65],cell 275 1322 1322 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block162 : Covers states161 states162 :=
  Covers.ofReplay (code := steps162) (by rfl)

private def steps163 : List Step := [.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction50,.restrictLastPruned [(65,.interval 969 1024)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 995 1053)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction4,.restrictLastPruned [(65,.interval 1003 1062)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction43,.restrictLastPruned [(65,.interval 1017 1077)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction45,.reject,instruction51,.reject,instruction34,.restrictLastPruned [(65,.interval 1075 1143)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e]
def states163 : List Cell := [cell 275 1419 2259 5 4 [65],cell 275 1419 2259 6 4 [65],cell 275 1438 1422 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block163 : Covers states162 states163 :=
  Covers.ofReplay (code := steps163) (by rfl)

private def steps164 : List Step := [.reject,.reject,instruction8,.restrictLastPruned [(65,.interval 1098 1169)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction24,.reject,instruction16,.restrictLastPruned [(65,.interval 1131 1207)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 1146 1223)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction13,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 1254 1256)],.restrictLastPruned [(65,.interval 1175 1177)],instruction0,.reject,instruction47,.split .e,.restrictLastPruned [(65,.interval 1282 1284)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1199 1202)],instruction0,.split .e,.restrictLastPruned [(65,.interval 1305 1307)],.restrictLastPruned [(65,.interval 1219 1222)],instruction53,.split .e,.restrictLastPruned [(65,.interval 1317 1319)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1229 1232)],instruction48,.reject,instruction54,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 1425 1427)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1323 1326)],instruction52,.split .e,.restrictLastPruned [(65,.interval 1431 1433)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1328 1331)],instruction1,.split .e,.restrictLastPruned [(65,.interval 1462 1464)],.restrictLastPruned [(65,.interval 1355 1358)],instruction0,.split .e,.restrictLastPruned [(65,.interval 1469 1471)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1361 1364)],.split .f,.reject,.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 1481 1484)],.restrictLastPruned [(65,.interval 1372 1375)]]
def states164 : List Cell := [cell 275 1658 1658 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block164 : Covers states163 states164 :=
  Covers.ofReplay (code := steps164) (by rfl)

private def steps165 : List Step := [instruction7,.split .e,.restrictLastPruned [(65,.interval 1488 1490)],.restrictLastPruned [(65,.interval 1377 1380)],instruction55,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1567 1569)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1444 1448)],.split .f,.split .e,.reject,.reject,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1587 1590)],.restrictLastPruned [(65,.interval 1462 1465)],instruction56,.split .e,.restrictLastPruned [(65,.interval 1601 1603)],.restrictLastPruned [(65,.interval 1473 1477)],instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 1664 1666)],.restrictLastPruned [(65,.interval 1526 1530)],instruction0,.split .e,.restrictLastPruned [(65,.interval 1671 1674)],.restrictLastPruned [(65,.interval 1533 1536)],instruction60,.split .e,.restrictLastPruned [(65,.interval 1685 1688)],.restrictLastPruned [(65,.interval 1545 1548)],instruction0,.split .e,.restrictLastPruned [(65,.interval 1759 1762)],.restrictLastPruned [(65,.interval 1606 1610)],instruction57,.split .e,.restrictLastPruned [(65,.interval 1774 1777)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1619 1623)],.split .f,.reject,.split .e,.reject,.reject,instruction46,.split .e,.restrictLastPruned [(65,.interval 1805 1807)],.restrictLastPruned [(65,.interval 1644 1648)],instruction8,.reject,instruction0,.reject,instruction28,.split .e,.restrictLastPruned [(65,.interval 1891 1894)],.restrictLastPruned [(65,.interval 1716 1721)],instruction10,.reject,instruction61,.split .e,.restrictLastPruned [(65,.interval 1940 1943)],.restrictLastPruned [(65,.interval 1756 1761)],instruction0,.split .e,.restrictLastPruned [(65,.interval 1999 2002)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1804 1809)],instruction4,.split .e,.restrictLastPruned [(65,.interval 2016 2020)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1818 1823)],.split .f,.split .e,.reject,.reject,.reject,instruction6,.split .e,.restrictLastPruned [(65,.interval 2042 2046)],.restrictLastPruned [(65,.interval 1839 1845)],instruction62,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 2104 2108)],.restrictLastPruned [(65,.interval 1890 1895)],instruction63,.split .e,.restrictLastPruned [(65,.interval 2132 2135)],.restrictLastPruned [(65,.interval 1911 1917)],.split .f,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2187 2191)],.restrictLastPruned [(65,.interval 1956 1962)],instruction2,.split .e,.restrictLastPruned [(65,.interval 2206 2210)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1971 1977)],.split .f,.reject,.split .e]
def states165 : List Cell := [cell 275 2027 3947 7 6 [65],cell 275 2027 3947 8 6 [65],cell 275 2038 2030 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block165 : Covers states164 states165 :=
  Covers.ofReplay (code := steps165) (by rfl)

private def steps166 : List Step := [.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 2235 2239)],.restrictLastPruned [(65,.interval 1994 2000)],.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction11,.reject,instruction1,.reject,instruction24,.split .e,.restrictLastPruned [(65,.interval 2303 2307)],.restrictLastPruned [(65,.interval 2048 2054)],.split .f,.split .e,.reject,.reject,.reject,instruction7,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 2384 2388)],.restrictLastPruned [(65,.interval 2112 2118)],.split .f,.reject,.split .e,.reject,.reject,instruction9,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 2447 2451)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2161 2168)],instruction16,.split .e,.restrictLastPruned [(65,.interval 2458 2462)],.restrictLastPruned [(65,.interval 2169 2176)],instruction64,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction4,.split .e,.restrictLastPruned [(65,.interval 2647 2652)],.restrictLastPruned [(65,.interval 2316 2323)],instruction2,.split .e,.restrictLastPruned [(65,.interval 2682 2687)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2343 2350)],instruction15,.reject,instruction18,.reject,instruction5,.split .e,.restrictLastPruned [(65,.interval 2804 2809)],.restrictLastPruned [(65,.interval 2435 2443)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction65,.split .e,.restrictLastPruned [(65,.interval 2841 2847)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2463 2472)],instruction1,.split .e,.restrictLastPruned [(65,.interval 2985 2990)],.restrictLastPruned [(65,.interval 2570 2579)],.split .e,.split .f,.reject,.reject,.reject,instruction66,.split .e,.restrictLastPruned [(65,.interval 2998 3004)],.restrictLastPruned [(65,.interval 2580 2589)],instruction13,.split .e,.restrictLastPruned [(65,.interval 3067 3073)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2631 2640)],instruction14,.split .e,.restrictLastPruned [(65,.interval 3123 3129)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2672 2682)],.split .e,.split .f,.reject,.reject,.reject,instruction4]
def states166 : List Cell := [cell 275 2363 2366 4 4 [65],cell 275 2374 2366 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block166 : Covers states165 states166 :=
  Covers.ofReplay (code := steps166) (by rfl)

private def steps167 : List Step := [.reject,instruction35,.split .e,.restrictLastPruned [(65,.interval 3239 3246)],.restrictLastPruned [(65,.interval 2757 2767)],.split .e,.split .f,.reject,.reject,.reject,instruction36,.reject,instruction67,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 3440 3447)],.restrictLastPruned [(65,.interval 2901 2912)],.split .e,.split .f,.reject,.reject,.reject,instruction28,.split .e,.restrictLastPruned [(65,.interval 3473 3480)],.restrictLastPruned [(65,.interval 2924 2935)],.split .e,.reject,.split .f,.reject,.reject,instruction2,.reject,instruction1,.reject,instruction3,.reject,instruction68,.reject,instruction7,.reject,instruction69,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 4030 4039)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3309 3323)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 4070 4079)],.restrictLastPruned [(65,.interval 3336 3350)],.split .e,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 4130 4140)],.restrictLastPruned [(65,.interval 3377 3391)],.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction0,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 4256 4266)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3460 3476)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction70,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 4455 4465)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3590 3607)],instruction3,.split .e,.restrictLastPruned [(65,.interval 4478 4488)]]
def states167 : List Cell := [cell 275 2643 2646 6 4 [65],cell 275 2654 2646 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block167 : Covers states166 states167 :=
  Covers.ofReplay (code := steps167) (by rfl)

private def steps168 : List Step := [.restrictLastPruned [(65,.interval 3605 3622)],.split .e,.split .f,.reject,.reject,.reject,instruction71,.reject,instruction35,.split .e,.restrictLastPruned [(65,.interval 4973 4985)],.restrictLastPruned [(65,.interval 3919 3939)],.split .e,.reject,.reject,instruction58,.split .e,.restrictLastPruned [(65,.interval 5054 5067)],.restrictLastPruned [(65,.interval 3969 3989)],.split .e,.split .f,.reject,.reject,.reject,instruction13,.reject,instruction72,.split .e,.restrictLastPruned [(65,.interval 5250 5264)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4090 4111)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction34,.reject,instruction73,.split .e,.restrictLastPruned [(65,.interval 5679 5694)],.restrictLastPruned [(65,.interval 4345 4369)],.split .e,.reject,.split .f,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 5914 5930)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4481 4506)],instruction1,.split .e,.restrictLastPruned [(65,.interval 5983 6000)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4521 4546)],instruction0,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 6090 6107)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4582 4607)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction15,.split .e,.restrictLastPruned [(65,.interval 6200 6217)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4644 4670)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 6351 6369)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4728 4755)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction59,.split .e,.restrictLastPruned [(65,.interval 6468 6487)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4792 4820)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject]
def states168 : List Cell := [cell 275 2907 9627 8 4 [65],cell 275 2918 2910 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block168 : Covers states167 states168 :=
  Covers.ofReplay (code := steps168) (by rfl)

private def steps169 : List Step := [.reject,instruction74,.split .e,.restrictLastPruned [(65,.interval 6589 6608)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4858 4887)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 6840 6861)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4994 5024)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction75,.reject,instruction76,.split .e,.restrictLastPruned [(65,.interval 7800 7826)],.restrictLastPruned [(65,.interval 5487 5523)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction36,.reject,instruction77,.reject,instruction5,.split .e,.restrictLastPruned [(65,.interval 8734 8766)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 5933 5975)],instruction0,.split .e,.restrictLastPruned [(65,.interval 8930 8963)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6023 6066)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.reject,instruction8,.split .e,.restrictLastPruned [(65,.interval 9273 9307)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6177 6222)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 9563 9600)],.restrictLastPruned [(65,.interval 6304 6351)],.split .e,.reject,.split .f,.reject,.reject,instruction78]
def states169 : List Cell := [cell 275 3143 3146 4 4 [65],cell 275 3158 3146 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block169 : Covers states168 states169 :=
  Covers.ofReplay (code := steps169) (by rfl)

private def steps170 : List Step := [.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 10028 10067)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 6503 6552)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction79,.reject,instruction0,.reject,instruction4,.reject,instruction1,.reject,instruction0,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 11893 11946)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7239 7299)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction80,.split .e,.restrictLastPruned [(65,.interval 12338 12395)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7402 7465)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction81,.split .e,.restrictLastPruned [(65,.interval 12937 12999)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 7613 7680)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction16,.reject,instruction0,.reject,instruction1,.reject,instruction82,.reject]
def states170 : List Cell := [cell 275 3386 3342 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block170 : Covers states169 states170 :=
  Covers.ofReplay (code := steps170) (by rfl)

private def steps171 : List Step := [instruction0,.reject,instruction1,.reject,instruction46,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 18176 18175)],.split .e,.restrictLastPruned [(65,.interval 9234 9263)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 9168 9197)],.split .f,.reject,.reject,instruction85,.reject,instruction1,.reject,instruction17,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 21356 21355)],.split .e,.restrictLastPruned [(65,.interval 9990 10023)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 9913 9945)],.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [5,3,37],.reject,instruction3,.reject,instruction24,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 25736 25735)],.split .e,.restrictLastPruned [(65,.interval 10854 10892)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 10763 10800)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction5,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 27101 27101)],.split .e,.restrictLastPruned [(65,.interval 11090 11129)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 10995 11033)],instruction86,.reject,instruction12,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 34249 34248)],.split .e,.restrictLastPruned [(65,.interval 12125 12171)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 12011 12057)],.split .f,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 36622 36622)],.split .e,.restrictLastPruned [(65,.interval 12410 12458)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 12291 12338)],.split .f,.reject,.reject,instruction1,.reject,instruction83,.reject,instruction11,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 46076 46076)],.split .e,.restrictLastPruned [(65,.interval 13337 13391)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f]
def states171 : List Cell := [cell 275 3603 26763 7 5 [65],cell 275 3603 26763 7 6 [65],cell 275 3603 3606 8 4 [65],cell 275 3622 3606 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block171 : Covers states170 states171 :=
  Covers.ofReplay (code := steps171) (by rfl)

private def steps172 : List Step := [.reject,.reject,.restrictLastPruned [(65,.interval 13200 13253)],.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [7,3,23,17,3],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 53651 53651)],.split .e,.restrictLastPruned [(65,.interval 13905 13964)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 13756 13814)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.splitPrime .q [5,3,31],.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 66639 66639)],.split .e,.restrictLastPruned [(65,.interval 14645 14709)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 14480 14543)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction87,.reject,instruction88,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 126865 126869)],.split .e,.restrictLastPruned [(65,.interval 16351 16429)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 16145 16222)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 262359 262379)],.split .e,.split .f,.cofactors [(65,634416128856313753016275215)],.restrictLastPruned [(65,.interval 17517 17516)],.split .f,.restrictLastPruned [(65,.interval 17368 17368)],.restrictLastPruned [(65,.interval 17281 17281)],instruction0,.reject,instruction1,.split .e,.split .f,.reject,.split .f,.cofactors [(65,120896734939010788142550393625)],.restrictLastPruned [(65,.interval 1062540 1062539)],.split .e,.split .f,.cofactors [(65,648164316899187479190650696)],.restrictLastPruned [(65,.interval 18445 18444)],.split .f,.restrictLastPruned [(65,.interval 18278 18278)],.restrictLastPruned [(65,.interval 18183 18183)],instruction0,.split .e,.split .f,.reject,.split .f,.cofactors [(65,121674272710590678890393898185)],.restrictLastPruned [(65,.interval 2697365 2697365)],.split .e,.split .f,.cofactors [(65,650940548147169032417063600)],.restrictLastPruned [(65,.interval 18641 18640)],.split .f,.restrictLastPruned [(65,.interval 18470 18470)],.restrictLastPruned [(65,.interval 18373 18374)],instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,656519756306757660110688932)]]
def states172 : List Cell := [cell 275 3755 3758 7 6 [65],cell 275 3755 3758 8 4 [65],cell 275 3758 3758 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block172 : Covers states171 states172 :=
  Covers.ofReplay (code := steps172) (by rfl)

private def steps173 : List Step := [.restrictLastPruned [(65,.interval 19044 19044)],.split .f,.restrictLastPruned [(65,.interval 18866 18866)],.restrictLastPruned [(65,.interval 18766 18766)],instruction7,.reject,.splitPrime .q [31,3,5,7,3],.reject,instruction6,.reject,instruction28,.reject,instruction89,.split .e,.reject,.split .e,.split .f,.cofactors [(65,708361479807108678147423543)],.restrictLastPruned [(65,.interval 23536 23535)],.split .f,.restrictLastPruned [(65,.interval 23258 23259)],.restrictLastPruned [(65,.interval 23111 23112)],instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,735404468550526294088397324)],.restrictLastPruned [(65,.interval 26583 26582)],.split .f,.restrictLastPruned [(65,.interval 26226 26227)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 26043 26044)],instruction90,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,763214477079564397239476525)],.restrictLastPruned [(65,.interval 30453 30452)],.split .f,.restrictLastPruned [(65,.interval 29981 29982)],.restrictLastPruned [(65,.interval 29746 29748)],instruction91,.split .e,.reject,.split .e,.split .f,.cofactors [(65,766352447765075681211670042)],.restrictLastPruned [(65,.interval 30948 30948)],.split .f,.restrictLastPruned [(65,.interval 30460 30462)],.restrictLastPruned [(65,.interval 30218 30220)],instruction2,.split .e,.reject,.split .e,.split .f,.cofactors [(65,801512483129983040512434851)],.restrictLastPruned [(65,.interval 37595 37594)],.split .f,.restrictLastPruned [(65,.interval 36869 36872)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 36523 36526)],.split .e,.reject,.reject,instruction8,.split .e,.reject,.split .e,.split .f,.cofactors [(65,811308064268058405195228104)],.restrictLastPruned [(65,.interval 39899 39898)],.split .f,.restrictLastPruned [(65,.interval 39080 39083)],.restrictLastPruned [(65,.interval 38693 38697)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,instruction16,.reject,instruction0,.reject,instruction1,.split .e,.reject,.split .e,.split .f,.cofactors [(65,841234064590629753361293919)],.restrictLastPruned [(65,.interval 48754 48753)],.split .f,.restrictLastPruned [(65,.interval 47527 47532)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 46966 46972)],instruction0,.split .e,.reject,.split .e,.split .f,.cofactors [(65,844609544312329073031908719)],.restrictLastPruned [(65,.interval 49974 49973)],.split .f,.restrictLastPruned [(65,.interval 48684 48690)],.restrictLastPruned [(65,.interval 48097 48104)],instruction13,.split .e,.reject,.split .e,.split .f,.cofactors [(65,851390968056008177901214788)],.restrictLastPruned [(65,.interval 52598 52598)],.split .f,.restrictLastPruned [(65,.interval 51169 51175)],.restrictLastPruned [(65,.interval 50524 50531)],instruction3]
def states173 : List Cell := [cell 275 4023 4026 4 4 [65],cell 275 4034 4026 4 4 [65],cell3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block173 : Covers states172 states173 :=
  Covers.ofReplay (code := steps173) (by rfl)

private def steps174 : List Step := [.reject,instruction84,.split .e,.reject,.split .e,.split .f,.cofactors [(65,875447964057149135012840863)],.restrictLastPruned [(65,.interval 64315 64315)],.split .f,.restrictLastPruned [(65,.interval 62178 62188)],.restrictLastPruned [(65,.interval 61241 61251)],instruction1,.reject,.splitPrime .q [3,19,5,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,896470914928911133295000352)],.restrictLastPruned [(65,.interval 79254 79255)],.split .f,.restrictLastPruned [(65,.interval 76016 76032)],.restrictLastPruned [(65,.interval 74636 74653)],.splitPrime .q [13,3,5,23,3,7],.split .e,.reject,.split .e,.split .f,.cofactors [(65,914277363123348567449102181)],.restrictLastPruned [(65,.interval 98023 98024)],.split .f,.restrictLastPruned [(65,.interval 93096 93120)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 91055 91080)],.splitPrime .q [3,11,29,3],.split .e,.reject,.split .e,.split .f,.cofactors [(65,939650419048639424920380579)],.restrictLastPruned [(65,.interval 145796 145800)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(65,.interval 135098 135149)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 130898 130950)],.split .e,.reject,.reject,instruction2,.split .e,.reject,.split .e,.split .f,.cofactors [(65,958094727263401323591994230)],.restrictLastPruned [(65,.interval 222274 222284)],.split .f,.split .e,.cofactors [(65,17982465949985140171806408183689)],.restrictLastPruned [(65,.interval 198240 198240)],.split .e,.restrictLastPruned [(65,.interval 189512 189519)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 189409 189417)],.splitPrime .q [19,3,5,31,3],.reject,instruction1,.reject,instruction0,.reject,.reject,.splitPrime .p [3,11,5,3],.reject,instruction37,.reject,.splitPrime .p [3,5],.skip .q [3,5],instruction5,.restrictLastPruned [(65,.interval 192 195)],instruction0,.restrictLastPruned [(65,.interval 201 204)],instruction10,.restrictLastPruned [(65,.interval 208 210)],instruction2,.restrictLastPruned [(65,.interval 217 220)],instruction1,.restrictLastPruned [(65,.interval 226 229)],instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 256 259)],instruction22,.restrictLastPruned [(65,.interval 259 263)],instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 319 325)],.split .e,.split .f,.reject,.reject]
def states174 : List Cell := [cell 303 467 651 6 4 [65],cell 303 478 470 4 4 [65],cell8]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block174 : Covers states173 states174 :=
  Covers.ofReplay (code := steps174) (by rfl)

private def steps175 : List Step := [.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 391 399)],instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 408 417)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 416 426)],.split .e,.reject,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 443 454)],instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 491 503)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction25,.restrictLastPruned [(65,.interval 500 513)],.split .e,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 536 551)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 552 568)],.split .e,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 585 602)],.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 596 614)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction26,.restrictLastPruned [(65,.interval 613 633)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction5,.reject,instruction12,.restrictLastPruned [(65,.interval 655 677)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.restrictLastPruned [(65,.interval 747 775)],.split .e]
def states175 : List Cell := [cell 303 803 1503 5 4 [65],cell 303 803 1503 6 4 [65],cell 303 803 1523 4 4 [65],cell 303 803 1539 4 4 [65],cell 303 803 1547 4 4 [65],cell 303 818 806 4 4 [65],cell8]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block175 : Covers states174 states175 :=
  Covers.ofReplay (code := steps175) (by rfl)

private def steps176 : List Step := [.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction7,.restrictLastPruned [(65,.interval 775 805)],instruction1,.reject,instruction9,.restrictLastPruned [(65,.interval 819 853)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction18,.restrictLastPruned [(65,.interval 866 903)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 890 930)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 994 1044)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction29,.restrictLastPruned [(65,.interval 1013 1064)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction30,.reject,instruction0,.restrictLastPruned [(65,.interval 1111 1174)],.split .e,.reject,.reject,.split .e,.reject,.reject]
def states176 : List Cell := [cell 303 975 2303 4 4 [65],cell 303 975 2307 4 4 [65],cell 303 975 2327 4 4 [65],cell 303 975 2343 4 4 [65],cell 303 982 978 4 4 [65],cell8]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block176 : Covers states175 states176 :=
  Covers.ofReplay (code := steps176) (by rfl)

private def steps177 : List Step := [.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction38,.restrictLastPruned [(65,.interval 1132 1197)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 1176 1246)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction41,.restrictLastPruned [(65,.interval 1233 1310)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction42,.split .e,.restrictLastPruned [(65,.interval 1400 1406)],.restrictLastPruned [(65,.interval 1318 1324)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 1536 1544)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1438 1446)],.split .f,.reject,.reject,instruction39,.split .e,.restrictLastPruned [(65,.interval 1586 1593)],.restrictLastPruned [(65,.interval 1481 1489)],instruction10,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 1785 1794)],.restrictLastPruned [(65,.interval 1654 1663)],instruction3,.split .e,.restrictLastPruned [(65,.interval 1805 1814)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1671 1680)],instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 2143 2155)],.restrictLastPruned [(65,.interval 1957 1969)],instruction12,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2303 2317)],.restrictLastPruned [(65,.interval 2090 2103)],instruction1,.reject,instruction49,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 2579 2595)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2314 2330)]]
def states177 : List Cell := [cell 303 1282 1266 4 4 [65],cell8]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block177 : Covers states176 states177 :=
  Covers.ofReplay (code := steps177) (by rfl)

private def steps178 : List Step := [instruction1,.reject,instruction0,.reject,instruction6,.split .e,.restrictLastPruned [(65,.interval 2869 2888)],.restrictLastPruned [(65,.interval 2545 2563)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.split .e,.restrictLastPruned [(65,.interval 2991 3011)],.restrictLastPruned [(65,.interval 2640 2659)],.split .f,.split .e,.reject,.reject,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 3121 3142)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2741 2761)],.split .f,.reject,.reject,instruction50,.split .e,.restrictLastPruned [(65,.interval 3166 3188)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2775 2797)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 3461 3487)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3000 3024)],.split .f,.split .e,.reject,.reject,.reject,instruction4,.split .e,.restrictLastPruned [(65,.interval 3569 3596)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3081 3106)],.split .f,.reject,.reject,instruction43,.split .e,.restrictLastPruned [(65,.interval 3742 3772)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3209 3236)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction45,.reject,instruction51,.reject,instruction34,.split .e,.restrictLastPruned [(65,.interval 4682 4725)],.split .f,.reject,.reject,.split .f,.reject,.reject]
def states178 : List Cell := [cell 303 1419 9443 5 4 [65],cell 303 1419 9447 5 4 [65],cell 303 1419 1422 6 4 [65],cell 303 1438 1422 4 4 [65],cell8]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block178 : Covers states177 states178 :=
  Covers.ofReplay (code := steps178) (by rfl)

private def steps179 : List Step := [.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3875 3914)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction8,.split .e,.restrictLastPruned [(65,.interval 5154 5205)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4194 4238)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction24,.reject,instruction16,.split .e,.restrictLastPruned [(65,.interval 5971 6037)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4719 4773)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 6393 6468)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4979 5038)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction13,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 7417 7416)],.restrictLastPruned [(65,.interval 5578 5652)],.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction0]
def states179 : List Cell := [cell 303 1515 1518 4 4 [65],cell 303 1522 1518 4 4 [65],cell8]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block179 : Covers states178 states179 :=
  Covers.ofReplay (code := steps179) (by rfl)

private def steps180 : List Step := [.reject,instruction47,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 8521 8521)],.split .f,.restrictLastPruned [(65,.interval 6248 6270)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 6181 6202)],.split .e,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 9643 9643)],.split .f,.restrictLastPruned [(65,.interval 6829 6855)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 6751 6776)],.split .e,.reject,.reject,instruction53,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 10312 10311)],.split .f,.restrictLastPruned [(65,.interval 7156 7185)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 7071 7100)],instruction48,.reject,instruction54,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 25327 25328)],.split .f,.split .e,.cofactors [(65,40617223147030160727951481)],.restrictLastPruned [(65,.interval 12137 12137)],.split .e,.restrictLastPruned [(65,.interval 11999 11999)],.restrictLastPruned [(65,.interval 11916 11916)],instruction52,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 27443 27445)],.split .f,.split .e,.cofactors [(65,41020493255685429224475274)],.restrictLastPruned [(65,.interval 12602 12601)],.split .e,.restrictLastPruned [(65,.interval 12454 12454)],.restrictLastPruned [(65,.interval 12364 12364)],instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 46645 46651)],.split .f,.split .e,.cofactors [(65,43082072623813561427631856)],.restrictLastPruned [(65,.interval 15531 15530)],.split .e,.restrictLastPruned [(65,.interval 15315 15315)],.restrictLastPruned [(65,.interval 15180 15180)],instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 54106 54115)],.split .f,.split .e,.cofactors [(65,43503538352245891759970805)],.restrictLastPruned [(65,.interval 16276 16276)],.split .e,.restrictLastPruned [(65,.interval 16042 16042)],.restrictLastPruned [(65,.interval 15893 15894)],instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 79286 79308)],.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(65,44355739279959654128737916)],.restrictLastPruned [(65,.interval 17991 17990)],.split .e,.restrictLastPruned [(65,.interval 17709 17709)],.restrictLastPruned [(65,.interval 17528 17529)],instruction7,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 103106 103142)],.split .f,.split .e,.cofactors [(65,44786504547309043372042550)],.restrictLastPruned [(65,.interval 18983 18983)]]
def states180 : List Cell := [cell 303 1659 1662 6 6 [65],cell 303 1678 1662 4 4 [65],cell8]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block180 : Covers states179 states180 :=
  Covers.ofReplay (code := steps180) (by rfl)

private def steps181 : List Step := [.split .e,.restrictLastPruned [(65,.interval 18673 18673)],.restrictLastPruned [(65,.interval 18472 18473)],instruction55,.reject,instruction0,.split .e,.reject,.split .f,.split .e,.cofactors [(65,50204177683581143340613610)],.restrictLastPruned [(65,.interval 53024 53028)],.split .e,.restrictLastPruned [(65,.interval 50880 50887)],.restrictLastPruned [(65,.interval 49414 49426)],.split .f,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.split .e,.reject,.split .f,.split .e,.cofactors [(65,51632117025007014084448063)],.restrictLastPruned [(65,.interval 93461 93477)],.split .e,.restrictLastPruned [(65,.interval 87144 87167)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 82932 82966)],instruction56,.split .e,.reject,.split .f,.split .e,.cofactors [(65,52600853991398385024655608)],.restrictLastPruned [(65,.interval 187875 187943)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(65,39175432825668725836767499129548)],.restrictLastPruned [(65,.interval 164321 164320)],.split .f,.restrictLastPruned [(65,.interval 150029 150072)],.restrictLastPruned [(65,.interval 149959 150002)],.split .e,.reject,.reject,.split .e,.reject,.reject,.reject,.splitPrime .p [3,7],.skip .q [3,7],instruction0,.restrictLastPruned [(65,.interval 212 215)],instruction10,.restrictLastPruned [(65,.interval 219 222)],instruction2,.restrictLastPruned [(65,.interval 229 232)],instruction1,.restrictLastPruned [(65,.interval 240 243)],instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 273 277)],.split .e,.split .f,.reject,.reject,.reject,instruction22,.restrictLastPruned [(65,.interval 277 281)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 347 354)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject]
def states181 : List Cell := [cell 315 526 518 4 4 [65],cell11]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block181 : Covers states180 states181 :=
  Covers.ofReplay (code := steps181) (by rfl)

private def steps182 : List Step := [instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 433 443)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 454 465)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 465 476)],.split .e,.reject,.split .f,.reject,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 499 511)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 560 575)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction25,.restrictLastPruned [(65,.interval 572 589)],instruction3,.restrictLastPruned [(65,.interval 620 639)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 641 661)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 686 709)],.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 701 725)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction26,.restrictLastPruned [(65,.interval 725 751)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction5,.reject,instruction12,.restrictLastPruned [(65,.interval 785 815)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject]
def states182 : List Cell := [cell 315 747 1623 6 4 [65],cell 315 758 750 4 4 [65],cell11]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block182 : Covers states181 states182 :=
  Covers.ofReplay (code := steps182) (by rfl)

private def steps183 : List Step := [.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.restrictLastPruned [(65,.interval 919 960)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction7,.restrictLastPruned [(65,.interval 962 1007)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction9,.restrictLastPruned [(65,.interval 1031 1083)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction18,.restrictLastPruned [(65,.interval 1106 1165)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.restrictLastPruned [(65,.interval 1146 1209)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1401 1410)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1325 1333)],instruction29,.split .e,.restrictLastPruned [(65,.interval 1439 1447)],.split .f,.reject,.reject,.split .f,.reject]
def states183 : List Cell := [cell 315 935 2895 5 6 [65],cell 315 935 938 6 4 [65],cell 315 958 938 4 4 [65],cell11]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block183 : Covers states182 states183 :=
  Covers.ofReplay (code := steps183) (by rfl)

private def steps184 : List Step := [.reject,.restrictLastPruned [(65,.interval 1358 1367)],.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction30,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1647 1657)],.restrictLastPruned [(65,.interval 1542 1553)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction38,.split .e,.restrictLastPruned [(65,.interval 1693 1704)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1583 1594)],instruction0,.split .e,.restrictLastPruned [(65,.interval 1792 1804)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1669 1681)],instruction2,.reject,instruction41,.split .e,.restrictLastPruned [(65,.interval 1928 1941)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1786 1799)],instruction1,.reject,instruction42,.split .e,.restrictLastPruned [(65,.interval 2145 2161)],.restrictLastPruned [(65,.interval 1971 1986)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 2483 2503)],.restrictLastPruned [(65,.interval 2253 2272)],instruction39,.split .e,.restrictLastPruned [(65,.interval 2614 2636)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2361 2381)],.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction10,.reject,instruction2,.reject,instruction1,.split .e,.restrictLastPruned [(65,.interval 3205 3237)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2832 2861)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 3270 3302)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2883 2912)],.split .f,.split .e,.reject,.reject,.reject,instruction40,.reject,instruction33]
def states184 : List Cell := [cell 315 1175 1178 4 4 [65],cell 315 1186 1178 4 4 [65],cell11]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block184 : Covers states183 states184 :=
  Covers.ofReplay (code := steps184) (by rfl)

private def steps185 : List Step := [.reject,instruction2,.reject,instruction1,.reject,instruction3,.split .e,.restrictLastPruned [(65,.interval 4575 4633)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3851 3900)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction12,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 5375 5452)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 4403 4465)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.reject,instruction49,.reject,instruction9,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 7164 7164)],.split .f,.restrictLastPruned [(65,.interval 5613 5629)],.restrictLastPruned [(65,.interval 5535 5550)],instruction1,.reject,instruction0,.reject,instruction6,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 9955 9955)],.split .f,.restrictLastPruned [(65,.interval 7187 7213)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 7065 7091)],instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 11591 11591)],.split .f,.restrictLastPruned [(65,.interval 8000 8032)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 7852 7884)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.split .e,.split .f]
def states185 : List Cell := [cell 315 1319 1322 5 5 [65],cell 315 1319 1322 5 6 [65],cell 315 1319 1322 6 4 [65],cell 315 1322 1322 4 4 [65],cell11]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block185 : Covers states184 states185 :=
  Covers.ofReplay (code := steps185) (by rfl)

private def steps186 : List Step := [.reject,.restrictLastPruned [(65,.interval 13822 13822)],.split .f,.restrictLastPruned [(65,.interval 8999 9040)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 8816 8856)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction50,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 14757 14757)],.split .f,.restrictLastPruned [(65,.interval 9385 9430)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 9187 9230)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 24492 24495)],.split .f,.split .e,.cofactors [(65,24576145507847085758900387)],.restrictLastPruned [(65,.interval 12547 12546)],.restrictLastPruned [(65,.interval 12208 12285)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction4,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 31188 31193)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(65,25165871998217363370999391)],.restrictLastPruned [(65,.interval 14092 14092)],.split .e,.restrictLastPruned [(65,.interval 13768 13768)],.restrictLastPruned [(65,.interval 13671 13671)],instruction43,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 52337 52353)],.split .f,.split .e,.cofactors [(65,26070282292435583916659959)],.restrictLastPruned [(65,.interval 17229 17228)],.split .e,.restrictLastPruned [(65,.interval 16758 16758)],.restrictLastPruned [(65,.interval 16613 16615)],instruction45,.reject,instruction51,.reject,instruction34,.split .e,.reject,.split .f,.split .e,.cofactors [(65,30274088557135398345487011)],.restrictLastPruned [(65,.interval 218199 218277)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(65,15218178836052933205998827224731)]]
def states186 : List Cell := [cell 315 1419 1422 7 8 [65],cell 315 1419 1422 8 6 [65],cell 315 1438 1422 4 4 [65],cell11]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block186 : Covers states185 states186 :=
  Covers.ofReplay (code := steps186) (by rfl)

private def steps187 : List Step := [.restrictLastPruned [(65,.interval 165031 165030)],.split .f,.restrictLastPruned [(65,.interval 152154 152191)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 152024 152062)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.reject,instruction44,.skip .q [3],instruction10,.restrictLastPruned [(65,.interval 231 234)],.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 242 246)],instruction1,.restrictLastPruned [(65,.interval 254 258)],instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 292 296)],.split .e,.reject,.split .f,.reject,.reject,instruction22,.restrictLastPruned [(65,.interval 296 301)],instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 378 385)],instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 482 493)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 508 521)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 522 535)],.split .e,.reject,.split .f,.reject,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 565 580)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 644 663)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject]
def states187 : List Cell := [cell 327 627 1323 6 4 [65],cell 327 634 630 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block187 : Covers states186 states187 :=
  Covers.ofReplay (code := steps187) (by rfl)

private def steps188 : List Step := [.reject,instruction25,.restrictLastPruned [(65,.interval 661 681)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 724 749)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 754 780)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 816 847)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 838 871)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction26,.restrictLastPruned [(65,.interval 873 908)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction5,.reject,instruction12,.restrictLastPruned [(65,.interval 960 1003)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.restrictLastPruned [(65,.interval 1170 1233)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject]
def states188 : List Cell := [cell 327 803 2435 4 4 [65],cell 327 818 806 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block188 : Covers states187 states188 :=
  Covers.ofReplay (code := steps188) (by rfl)

private def steps189 : List Step := [.split .e,.reject,.reject,instruction7,.restrictLastPruned [(65,.interval 1240 1311)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 1432 1442)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1358 1368)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction18,.split .e,.restrictLastPruned [(65,.interval 1580 1593)],.restrictLastPruned [(65,.interval 1490 1502)],instruction0,.split .e,.restrictLastPruned [(65,.interval 1663 1676)],.restrictLastPruned [(65,.interval 1564 1577)],.split .f,.reject,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2068 2087)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1917 1935)],.split .f,.reject,.reject,instruction29,.split .e,.restrictLastPruned [(65,.interval 2150 2171)],.restrictLastPruned [(65,.interval 1987 2007)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction30,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2650 2679)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2407 2434)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction38,.split .e,.restrictLastPruned [(65,.interval 2773 2804)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2508 2536)],.split .f,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 3048 3085)],.split .f,.reject,.reject,.split .f,.reject,.reject]
def states189 : List Cell := [cell 327 999 6159 5 4 [65],cell 327 999 1002 6 4 [65],cell 327 1006 1002 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block189 : Covers states188 states189 :=
  Covers.ofReplay (code := steps189) (by rfl)

private def steps190 : List Step := [.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2731 2764)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,instruction2,.reject,instruction41,.split .e,.restrictLastPruned [(65,.interval 3463 3509)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3060 3100)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.reject,instruction42,.split .e,.restrictLastPruned [(65,.interval 4233 4299)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3645 3700)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 5788 5788)],.split .f,.restrictLastPruned [(65,.interval 4821 4831)],.restrictLastPruned [(65,.interval 4743 4752)],.split .e,.reject,.reject,instruction39,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 6557 6556)],.split .f,.restrictLastPruned [(65,.interval 5340 5352)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 5246 5258)],instruction10,.reject,instruction2,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 12201 12201)],.split .f,.restrictLastPruned [(65,.interval 8550 8583)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 8329 8361)],.split .e,.reject,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 13190 13191)],.split .f,.restrictLastPruned [(65,.interval 9022 9059)],.split .e,.reject]
def states190 : List Cell := [cell 327 1143 18087 8 5 [65],cell 327 1143 18119 6 5 [65],cell 327 1143 1146 6 6 [65],cell 327 1154 1146 4 4 [65],cell14]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block190 : Covers states189 states190 :=
  Covers.ofReplay (code := steps190) (by rfl)

private def steps191 : List Step := [.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 8778 8814)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction40,.reject,instruction33,.reject,instruction2,.reject,instruction1,.reject,instruction3,.split .e,.reject,.split .f,.split .e,.cofactors [(65,19575070614651571960208095)],.restrictLastPruned [(65,.interval 41899 41901)],.split .e,.restrictLastPruned [(65,.interval 38195 38208)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 37531 37545)],.split .f,.reject,.reject,instruction12,.reject,.reject,.splitPrime .p [13,3],.skip .q [13,3],instruction2,.restrictLastPruned [(65,.interval 251 255)],instruction1,.restrictLastPruned [(65,.interval 264 268)],instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 305 310)],instruction22,.restrictLastPruned [(65,.interval 310 315)],.split .e,.split .f,.reject,.reject,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 400 408)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 518 531)],.split .e,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 549 563)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 565 580)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 615 633)],.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 710 734)],.split .e]
def states191 : List Cell := [cell 335 627 1439 5 4 [65],cell 335 627 1439 6 4 [65],cell 335 627 1467 4 4 [65],cell 335 634 630 4 4 [65],cell18]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block191 : Covers states190 states191 :=
  Covers.ofReplay (code := steps191) (by rfl)

private def steps192 : List Step := [.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction25,.restrictLastPruned [(65,.interval 731 756)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 810 840)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 847 879)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 927 965)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 955 996)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction26,.restrictLastPruned [(65,.interval 1000 1045)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction5,.reject,instruction12,.restrictLastPruned [(65,.interval 1117 1173)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.split .e]
def states192 : List Cell := [cell 335 803 806 5 4 [65],cell 335 803 806 6 4 [65],cell 335 818 806 4 4 [65],cell18]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block192 : Covers states191 states192 :=
  Covers.ofReplay (code := steps192) (by rfl)

private def steps193 : List Step := [.restrictLastPruned [(65,.interval 1487 1500)],.restrictLastPruned [(65,.interval 1411 1423)],.split .f,.reject,.reject,instruction7,.split .e,.restrictLastPruned [(65,.interval 1603 1618)],.restrictLastPruned [(65,.interval 1515 1529)],.split .f,.reject,.reject,instruction1,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 1804 1822)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1693 1710)],.split .f,.reject,.reject,instruction1,.reject,instruction18,.split .e,.restrictLastPruned [(65,.interval 2047 2068)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1905 1925)],.split .f,.reject,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2188 2212)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2027 2049)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2947 2988)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2663 2698)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction29,.split .e,.restrictLastPruned [(65,.interval 3117 3161)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2800 2839)],.split .f,.reject,.split .e,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction30,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 4291 4369)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3713 3777)],.split .f,.reject]
def states193 : List Cell := [cell 335 975 7443 6 6 [65],cell 335 975 7455 6 4 [65],cell 335 975 7467 6 4 [65],cell 335 975 7479 6 4 [65],cell 335 975 7539 6 4 [65],cell 335 982 978 4 4 [65],cell18]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block193 : Covers states192 states193 :=
  Covers.ofReplay (code := steps193) (by rfl)

private def steps194 : List Step := [.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction38,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 4622 4621)],.restrictLastPruned [(65,.interval 3958 4030)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 5441 5440)],.split .f,.restrictLastPruned [(65,.interval 4629 4637)],.restrictLastPruned [(65,.interval 4544 4552)],.split .e,.reject,.reject,instruction2,.reject,instruction41,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 6921 6920)],.split .f,.restrictLastPruned [(65,.interval 5653 5665)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 5531 5544)],instruction1,.reject,instruction42,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 10869 10869)],.split .f,.restrictLastPruned [(65,.interval 8024 8051)],.restrictLastPruned [(65,.interval 7795 7821)],instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 35074 35089)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.cofactors [(65,14864537809186174801792294)],.restrictLastPruned [(65,.interval 16295 16295)],.split .e,.restrictLastPruned [(65,.interval 15536 15538)],.restrictLastPruned [(65,.interval 15433 15435)],instruction39,.split .e,.split .f,.reject,.split .f,.cofactors [(65,166677217574630131499823197)],.restrictLastPruned [(65,.interval 120874 120874)],.split .f,.split .e,.cofactors [(65,15535327449907588284959579)],.restrictLastPruned [(65,.interval 24270 24269)],.split .e,.restrictLastPruned [(65,.interval 22662 22667)],.restrictLastPruned [(65,.interval 22443 22448)],instruction10,.reject,.reject,.splitPrime .p [5,3],.skip .q [5,3],instruction1,.restrictLastPruned [(65,.interval 279 283)],.split .e,.reject,.split .f,.reject,.reject,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 325 331)],.split .e,.reject]
def states194 : List Cell := [cell 347 395 651 6 4 [65],cell 347 395 663 4 4 [65],cell 347 398 398 4 4 [65],cell15]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block194 : Covers states193 states194 :=
  Covers.ofReplay (code := steps194) (by rfl)

private def steps195 : List Step := [.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction22,.restrictLastPruned [(65,.interval 331 336)],.split .e,.reject,.split .f,.reject,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 436 445)],.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 581 596)],instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 619 637)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 639 658)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 705 727)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 832 863)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction25,.restrictLastPruned [(65,.interval 861 894)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 973 1014)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e]
def states195 : List Cell := [cell 347 663 2019 5 4 [65],cell 347 663 2019 6 4 [65],cell 347 663 2027 4 4 [65],cell 347 674 666 4 4 [65],cell15]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block195 : Covers states194 states195 :=
  Covers.ofReplay (code := steps195) (by rfl)

private def steps196 : List Step := [.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 1026 1072)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 1146 1203)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction2,.restrictLastPruned [(65,.interval 1190 1251)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction26,.restrictLastPruned [(65,.interval 1261 1329)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction5,.reject,instruction12,.split .e,.restrictLastPruned [(65,.interval 1526 1542)],.restrictLastPruned [(65,.interval 1451 1467)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.split .e,.restrictLastPruned [(65,.interval 2135 2162)],.restrictLastPruned [(65,.interval 1991 2017)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction7,.split .e,.restrictLastPruned [(65,.interval 2382 2416)],.split .f,.reject,.reject,.split .f,.reject]
def states196 : List Cell := [cell 347 819 4827 5 6 [65],cell 347 819 822 6 4 [65],cell 347 838 822 4 4 [65],cell15]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block196 : Covers states195 states196 :=
  Covers.ofReplay (code := steps196) (by rfl)

private def steps197 : List Step := [.reject,.restrictLastPruned [(65,.interval 2205 2235)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction9,.split .e,.restrictLastPruned [(65,.interval 2855 2901)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2604 2644)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction18,.split .e,.restrictLastPruned [(65,.interval 3513 3580)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 3141 3197)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 3951 3950)],.restrictLastPruned [(65,.interval 3485 3554)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 7390 7390)],.split .f,.restrictLastPruned [(65,.interval 6082 6095)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 5913 5927)],.split .e,.split .f,.reject,.reject,.reject,instruction29,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 8558 8558)],.split .f,.restrictLastPruned [(65,.interval 6847 6864)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 6638 6655)],instruction30,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 34369 34388)],.split .f,.split .e,.cofactors [(65,12063050416573909193306766)],.restrictLastPruned [(65,.interval 17047 17047)],.split .e,.reject,.reject,.split .e,.restrictLastPruned [(65,.interval 15998 16002)]]
def states197 : List Cell := [cell 347 975 978 8 6 [65],cell 347 982 978 4 4 [65],cell15]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block197 : Covers states196 states197 :=
  Covers.ofReplay (code := steps197) (by rfl)

private def steps198 : List Step := [.restrictLastPruned [(65,.interval 15900 15903)],instruction38,.split .e,.split .f,.reject,.split .f,.cofactors [(65,100405608721311449101223425)],.restrictLastPruned [(65,.interval 80632 80631)],.split .f,.split .e,.cofactors [(65,12464489233655428776082374)],.restrictLastPruned [(65,.interval 23790 23789)],.split .e,.restrictLastPruned [(65,.interval 21828 21835)],.restrictLastPruned [(65,.interval 21645 21652)],instruction0,.split .e,.reject,.split .f,.split .e,.cofactors [(65,13297340664750089264897693)],.restrictLastPruned [(65,.interval 104363 104374)],.split .e,.reject,.reject,.split .e,.split .f,.cofactors [(65,3311037825640123350301858756457)],.restrictLastPruned [(65,.interval 75604 75604)],.split .f,.restrictLastPruned [(65,.interval 73540 73545)],.restrictLastPruned [(65,.interval 73453 73458)],.reject,instruction37,instruction14,.reject,instruction1,.reject,instruction0,.reject,instruction1,.restrictLastPruned [(65,.interval 347 353)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction22,.restrictLastPruned [(65,.interval 353 359)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 476 486)],instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 654 673)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 703 725)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 729 753)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject]
def states198 : List Cell := [cell 359 566 566 4 4 [65],cell19]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block198 : Covers states197 states198 :=
  Covers.ofReplay (code := steps198) (by rfl)

private def steps199 : List Step := [instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 816 844)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.split .e,.reject,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.restrictLastPruned [(65,.interval 991 1033)],.split .e,.reject,.split .f,.reject,.split .e,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction25,.restrictLastPruned [(65,.interval 1032 1078)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction3,.restrictLastPruned [(65,.interval 1197 1257)],.split .e,.reject,.reject,.split .e,.reject,.reject,instruction17,.restrictLastPruned [(65,.interval 1279 1348)],.split .e,.reject,.split .f,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 1542 1561)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1470 1488)],.split .f,.reject,.reject,instruction2,.split .e]
def states199 : List Cell := [cell 359 707 710 5 4 [65],cell 359 707 710 6 4 [65],cell 359 718 710 4 4 [65],cell19]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block199 : Covers states198 states199 :=
  Covers.ofReplay (code := steps199) (by rfl)

private def steps200 : List Step := [.restrictLastPruned [(65,.interval 1623 1643)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1544 1563)],.split .f,.reject,.reject,.split .f,.reject,.reject,instruction26,.split .e,.restrictLastPruned [(65,.interval 1757 1781)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1665 1687)],instruction5,.reject,instruction12,.split .e,.restrictLastPruned [(65,.interval 2152 2185)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2015 2045)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction0,.reject,instruction2,.reject,instruction31,.reject,instruction0,.reject,instruction32,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 3596 3596)],.restrictLastPruned [(65,.interval 3230 3299)],.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction7,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 4359 4359)],.split .f,.restrictLastPruned [(65,.interval 3922 3927)],.restrictLastPruned [(65,.interval 3832 3837)],instruction1,.reject,instruction9,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 6255 6255)],.split .f,.restrictLastPruned [(65,.interval 5383 5392)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 5224 5233)],.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction18,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 10616 10618)],.split .f,.restrictLastPruned [(65,.interval 8306 8329)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 7952 7975)],instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 15947 15952)],.split .f,.restrictLastPruned [(65,.interval 11229 11273)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 10608 10650)],.split .e,.reject,.reject,.split .e,.reject]
def states200 : List Cell := [cell 359 879 21255 8 6 [65],cell 359 886 882 4 4 [65],cell19]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block200 : Covers states199 states200 :=
  Covers.ofReplay (code := steps200) (by rfl)

private def steps201 : List Step := [.reject,instruction2,.reject,instruction15,.reject,instruction0,.reject,.reject,.splitPrime .p [3,5,11,3],.reject,instruction37,.reject,instruction44,.reject,instruction37,instruction22,.restrictLastPruned [(65,.interval 430 439)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 627 644)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 979 1017)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 1093 1141)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 1158 1211)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction19,.reject,instruction21,.restrictLastPruned [(65,.interval 1392 1468)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e]
def states201 : List Cell := [cell 395 587 2879 5 4 [65],cell 395 587 2879 6 4 [65],cell 395 587 2895 4 4 [65],cell 395 587 2907 4 4 [65],cell 395 587 2919 4 4 [65],cell 395 614 590 4 4 [65],cell29]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block201 : Covers states200 states201 :=
  Covers.ofReplay (code := steps201) (by rfl)

private def steps202 : List Step := [.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2105 2151)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1996 2038)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction25,.split .e,.restrictLastPruned [(65,.interval 2300 2353)],.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2170 2219)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 3314 3313)],.split .f,.restrictLastPruned [(65,.interval 3139 3140)],.restrictLastPruned [(65,.interval 3051 3053)],instruction17,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 4030 4030)],.split .f,.restrictLastPruned [(65,.interval 3769 3772)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 3647 3651)],instruction1,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 6830 6831)],.split .f,.restrictLastPruned [(65,.interval 6091 6099)],.restrictLastPruned [(65,.interval 5799 5809)],instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 8769 8772)],.split .f,.restrictLastPruned [(65,.interval 7576 7590)],.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 7140 7154)],.split .e,.reject,.reject,instruction26,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 14965 14974)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(65,.interval 11758 11793)],.restrictLastPruned [(65,.interval 10770 10804)]]
def states202 : List Cell := [cell 395 719 21543 6 6 [65],cell 395 719 21563 6 6 [65],cell 395 734 722 4 4 [65],cell29]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block202 : Covers states201 states202 :=
  Covers.ofReplay (code := steps202) (by rfl)

private def steps203 : List Step := [.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction5,.reject,.reject,.splitPrime .p [3,7,5,3,11],.skip .q [3,7,5,3,11],instruction20,.reject,instruction0,.reject,instruction1,.reject,instruction0,.reject,instruction2,.restrictLastPruned [(65,.interval 648 666)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.restrictLastPruned [(65,.interval 1030 1072)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction3,.reject,instruction0,.restrictLastPruned [(65,.interval 1157 1210)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction1,.restrictLastPruned [(65,.interval 1230 1290)],.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,.split .e,.split .f,.reject,.reject,.reject,instruction19,.reject,instruction21,.split .e,.restrictLastPruned [(65,.interval 1557 1585)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 1498 1524)],.split .f,.reject,.reject,instruction0,.reject,instruction1,.reject,instruction0,.split .e,.restrictLastPruned [(65,.interval 2354 2412)],.split .f]
def states203 : List Cell := [cell 399 627 4743 5 5 [65],cell 399 627 4743 5 6 [65],cell 399 627 4763 5 4 [65],cell 399 627 4823 5 4 [65],cell 399 627 630 6 4 [65],cell 399 634 630 4 4 [65],cell 422 402 406 4 4 [65]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block203 : Covers states202 states203 :=
  Covers.ofReplay (code := steps203) (by rfl)

private def steps204 : List Step := [.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2221 2273)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.split .e,.reject,.reject,.reject,instruction25,.split .e,.restrictLastPruned [(65,.interval 2600 2669)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 2439 2500)],.split .f,.reject,.reject,.split .f,.reject,.reject,.split .f,.reject,.reject,instruction3,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 3976 3975)],.split .f,.restrictLastPruned [(65,.interval 3733 3736)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 3610 3613)],instruction17,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 5053 5053)],.split .f,.restrictLastPruned [(65,.interval 4661 4665)],.restrictLastPruned [(65,.interval 4476 4481)],instruction1,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 10398 10402)],.split .f,.restrictLastPruned [(65,.interval 8816 8835)],.split .e,.reject,.reject,.split .e,.reject,.reject,.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 8218 8238)],.split .e,.reject,.split .f,.reject,.reject,.split .e,.reject,.reject,instruction2,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 15674 15684)],.split .f,.restrictLastPruned [(65,.interval 12310 12348)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 11198 11234)],instruction26,.split .e,.split .f,.reject,.split .f,.cofactors [(65,26857265943511855089164489)],.restrictLastPruned [(65,.interval 60291 60290)],.split .f,.split .e,.cofactors [(65,8252232562041800194574572)],.restrictLastPruned [(65,.interval 29164 29163)],.split .e,.restrictLastPruned [(65,.interval 23902 23926)],.split .f,.reject,.reject,.restrictLastPruned [(65,.interval 23758 23782)],.split .f,.reject,.reject,.split .f,.reject,.reject,.reject,.splitPrime .p [3,5,7,3,13],.reject]
def states204 : List Cell := [cell 446 426 430 4 4 [65]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block204 : Covers states203 states204 :=
  Covers.ofReplay (code := steps204) (by rfl)

private def steps205 : List Step := [instruction44,.reject,instruction37,.reject,instruction44,.reject,.splitPrime .p [5,3],.skip .q [5,3],instruction1,.reject,instruction11,.reject,instruction6,.reject,instruction4,.reject,instruction2,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 4493 4494)],.split .f,.restrictLastPruned [(65,.interval 4401 4403)],.restrictLastPruned [(65,.interval 4147 4150)],instruction3,.reject,instruction0,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 8651 8657)],.split .f,.restrictLastPruned [(65,.interval 8261 8271)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 7453 7466)],.split .e,.reject,.split .f,.reject,.reject,instruction1,.split .e,.split .f,.reject,.restrictLastPruned [(65,.interval 15530 15551)],.split .f,.reject,.reject,.split .f,.restrictLastPruned [(65,.interval 14242 14273)],.split .e,.reject,.reject,.restrictLastPruned [(65,.interval 12053 12088)],.split .e,.reject,.reject,instruction19,.reject,.reject,instruction37,.reject,.splitPrime .p [3,5,13,3],.reject,.splitPrime .p [11,3],.reject,.reject]
def states205 : List Cell := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem block205 : Covers states204 states205 :=
  Covers.ofReplay (code := steps205) (by rfl)

theorem through : Covers states0 states205 :=
  (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block1 block2) (Covers.trans block3 block4)) (Covers.trans (Covers.trans block5 block6) block7)) (Covers.trans (Covers.trans (Covers.trans block8 block9) block10) (Covers.trans (Covers.trans block11 block12) block13))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block14 block15) (Covers.trans block16 block17)) (Covers.trans (Covers.trans block18 block19) block20)) (Covers.trans (Covers.trans (Covers.trans block21 block22) block23) (Covers.trans (Covers.trans block24 block25) block26)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block27 block28) (Covers.trans block29 block30)) (Covers.trans (Covers.trans block31 block32) block33)) (Covers.trans (Covers.trans (Covers.trans block34 block35) block36) (Covers.trans (Covers.trans block37 block38) block39))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block40 block41) (Covers.trans block42 block43)) (Covers.trans (Covers.trans block44 block45) block46)) (Covers.trans (Covers.trans (Covers.trans block47 block48) block49) (Covers.trans (Covers.trans block50 block51) block52))))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block53 block54) (Covers.trans block55 block56)) (Covers.trans (Covers.trans block57 block58) block59)) (Covers.trans (Covers.trans (Covers.trans block60 block61) block62) (Covers.trans (Covers.trans block63 block64) block65))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block66 block67) (Covers.trans block68 block69)) (Covers.trans (Covers.trans block70 block71) block72)) (Covers.trans (Covers.trans (Covers.trans block73 block74) block75) (Covers.trans (Covers.trans block76 block77) block78)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block79 block80) (Covers.trans block81 block82)) (Covers.trans (Covers.trans block83 block84) block85)) (Covers.trans (Covers.trans (Covers.trans block86 block87) block88) (Covers.trans (Covers.trans block89 block90) block91))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block92 block93) block94) (Covers.trans (Covers.trans block95 block96) block97)) (Covers.trans (Covers.trans (Covers.trans block98 block99) block100) (Covers.trans (Covers.trans block101 block102) block103)))))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block104 block105) (Covers.trans block106 block107)) (Covers.trans (Covers.trans block108 block109) block110)) (Covers.trans (Covers.trans (Covers.trans block111 block112) block113) (Covers.trans (Covers.trans block114 block115) block116))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block117 block118) (Covers.trans block119 block120)) (Covers.trans (Covers.trans block121 block122) block123)) (Covers.trans (Covers.trans (Covers.trans block124 block125) block126) (Covers.trans (Covers.trans block127 block128) block129)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block130 block131) (Covers.trans block132 block133)) (Covers.trans (Covers.trans block134 block135) block136)) (Covers.trans (Covers.trans (Covers.trans block137 block138) block139) (Covers.trans (Covers.trans block140 block141) block142))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block143 block144) block145) (Covers.trans (Covers.trans block146 block147) block148)) (Covers.trans (Covers.trans (Covers.trans block149 block150) block151) (Covers.trans (Covers.trans block152 block153) block154))))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block155 block156) (Covers.trans block157 block158)) (Covers.trans (Covers.trans block159 block160) block161)) (Covers.trans (Covers.trans (Covers.trans block162 block163) block164) (Covers.trans (Covers.trans block165 block166) block167))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block168 block169) (Covers.trans block170 block171)) (Covers.trans (Covers.trans block172 block173) block174)) (Covers.trans (Covers.trans (Covers.trans block175 block176) block177) (Covers.trans (Covers.trans block178 block179) block180)))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans (Covers.trans block181 block182) (Covers.trans block183 block184)) (Covers.trans (Covers.trans block185 block186) block187)) (Covers.trans (Covers.trans (Covers.trans block188 block189) block190) (Covers.trans (Covers.trans block191 block192) block193))) (Covers.trans (Covers.trans (Covers.trans (Covers.trans block194 block195) block196) (Covers.trans (Covers.trans block197 block198) block199)) (Covers.trans (Covers.trans (Covers.trans block200 block201) block202) (Covers.trans (Covers.trans block203 block204) block205)))))))

theorem no_valid (x : Point) (valid : x.Valid) : False :=
  Covers.excludesRoot through valid

end A224H1LiteralCertificate

theorem A224H1Link.fullH1 :
    ∀ p q r e f k : Nat, p.Prime → q.Prime → r.Prime →
      3 ≤ p → p < q → q < r → p < 389 → 1 < e → 1 < f → (2 < e ∨ 2 < f) →
      25 < k → k < 214 → ¬IsSquare k →
      let d := 8*(p+1)*(q+1)*(r+1)
      let s := (p*p^e+(if Even e then p+2 else 2*p+1)) *
        (q*q^f+(if Even f then q+2 else 2*q+1)) *
        (r*r+(if Even (1 : Nat) then r+2 else 2*r+1))
      d^2*((p^e*q^f*r)^2-1) ≠ k*s*(s-d) :=
  A224H1Link.H1_of_noValid A224H1LiteralCertificate.no_valid

#print axioms A224H1Link.fullH1
