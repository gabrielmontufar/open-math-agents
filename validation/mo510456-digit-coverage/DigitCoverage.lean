import Mathlib

/-! Exact detection of digits in positive multiples in arbitrary bases. -/

namespace MultipleDigits

private theorem threshold_floor (x modulus boundary : Nat)
    (hm : 0 < modulus) (hb : boundary ≤ modulus) :
    (x + modulus - boundary) / modulus =
      x / modulus + if boundary ≤ x % modulus then 1 else 0 := by
  let r := x % modulus
  let q := x / modulus
  have hr : r < modulus := Nat.mod_lt x hm
  have hsplit : x + modulus - boundary = (r + modulus - boundary) + modulus * q := by
    have hdiv : r + modulus * q = x := Nat.mod_add_div x modulus
    omega
  have hsmall : (r + modulus - boundary) / modulus = if boundary ≤ r then 1 else 0 := by
    by_cases h : boundary ≤ r
    · rw [if_pos h]
      have lower : 1 ≤ (r + modulus - boundary) / modulus :=
        (Nat.le_div_iff_mul_le hm).2 (by omega)
      have upper : (r + modulus - boundary) / modulus < 2 :=
        (Nat.div_lt_iff_lt_mul hm).2 (by omega)
      omega
    · rw [if_neg h]
      exact Nat.div_eq_of_lt (by omega)
  rw [hsplit, Nat.add_mul_div_left _ _ hm, hsmall]
  exact Nat.add_comm _ _

theorem interval_indicator (x modulus lo hi : Nat)
    (hm : 0 < modulus) (hlo : lo ≤ hi) (hhi : hi ≤ modulus) :
    (x + modulus - lo) / modulus - (x + modulus - hi) / modulus =
      if lo ≤ x % modulus ∧ x % modulus < hi then 1 else 0 := by
  rw [threshold_floor _ _ _ hm (Nat.le_trans hlo hhi), threshold_floor _ _ _ hm hhi]
  by_cases lower : lo ≤ x % modulus
  · by_cases upper : x % modulus < hi
    · have notUpper : ¬ hi ≤ x % modulus := by omega
      have inside : lo ≤ x % modulus ∧ x % modulus < hi := ⟨lower, upper⟩
      simp only [if_pos lower, if_neg notUpper, if_pos inside]
      omega
    · have atLeast : hi ≤ x % modulus := by omega
      have outside : ¬ (lo ≤ x % modulus ∧ x % modulus < hi) := fun h => upper h.2
      simp only [if_pos lower, if_pos atLeast, if_neg outside]
      omega
  · have below : ¬ hi ≤ x % modulus := by omega
    have outside : ¬ (lo ≤ x % modulus ∧ x % modulus < hi) := fun h => lower h.1
    simp only [if_neg lower, if_neg below, if_neg outside]
    omega

theorem top_residue_omits_last (k g h : Nat) (hh : 0 < h) (hg : h < g) :
    (k * g / h) % g < g - 1 := by
  let r := k % h
  let q := k / h
  have hr : r < h := Nat.mod_lt k hh
  have hprod : r * g + g ≤ h * g := by
    calc
      r * g + g = (r + 1) * g := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ h * g := Nat.mul_le_mul_right g (by omega)
  have hbound : (g - 1) * h + h = h * g := by
    calc
      (g - 1) * h + h = (g - 1 + 1) * h := by rw [Nat.add_mul, Nat.one_mul]
      _ = g * h := by rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
      _ = h * g := Nat.mul_comm _ _
  have hquot : r * g / h < g - 1 :=
    (Nat.div_lt_iff_lt_mul hh).2 (by omega)
  have hk : r + h * q = k := Nat.mod_add_div k h
  have hrewrite : k * g = r * g + h * (q * g) := by
    calc
      k * g = (r + h * q) * g := congrArg (fun s => s * g) hk.symm
      _ = r * g + h * (q * g) := by rw [Nat.add_mul, Nat.mul_assoc]
  rw [hrewrite, Nat.add_mul_div_left _ _ hh, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega : r * g / h < g)]
  exact hquot


open scoped BigOperators

def DigitAt (n x j d : ℕ) : Prop := n^j ≤ x ∧ (x / n^j) % n = d

def Occurs (n x d : ℕ) : Prop := ∃ j, DigitAt n x j d

def Seen (n m d K : ℕ) : Prop := ∃ k, 0 < k ∧ k ≤ K ∧ Occurs n (k*m) d

def Covers (n m K : ℕ) : Prop := ∀ d < n, Seen n m d K

def bound (n : ℕ) : ℕ := max n ((n-1)^2)

def firstAtLeast (x m : ℕ) : ℕ := (x-1)/m+1

theorem occurs_iff_mem_digits {n x d : ℕ} (hn : 2 ≤ n) (hx : 0 < x) :
    Occurs n x d ↔ d ∈ Nat.digits n x := by
  have hl := Nat.length_digits n x (by omega) hx.ne'
  have hpow (j : ℕ) : j < (Nat.digits n x).length ↔ n^j ≤ x := by
    rw [hl, Nat.lt_succ_iff]
    exact Nat.le_log_iff_pow_le (by omega) hx.ne'
  have hval (j : ℕ) (hj : j < (Nat.digits n x).length) :
      (Nat.digits n x)[j] = x / n^j % n := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
      Nat.getD_digits x j hn
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hp,hd⟩
    have hj := (hpow j).mpr hp
    exact ⟨j,hj,(hval j hj).trans hd⟩
  · rintro ⟨j,hj,hd⟩
    exact ⟨j,(hpow j).mp hj,(hval j hj).symm.trans hd⟩

private theorem residue_div (x B n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    (x % (B*n)) / B = (x/B) % n := by
  let r := x%B
  let q := (x/B)%n
  let t := (x/B)/n
  have hr : r < B := Nat.mod_lt x hB
  have hq : q < n := Nat.mod_lt _ hn
  have ht : r+B*q < B*n := by
    have h := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at h
    omega
  have hd : x = (r+B*q) + t*(B*n) := by
    calc
      x = r+B*(x/B) := (Nat.mod_add_div x B).symm
      _ = r+B*(q+n*t) := congrArg (fun z => r+B*z) (Nat.mod_add_div (x/B) n).symm
      _ = (r+B*q)+t*(B*n) := by ring
  have he : x%(B*n) = r+B*q := by
    calc
      x%(B*n) = ((r+B*q)+t*(B*n))%(B*n) := congrArg (· % (B*n)) hd
      _ = r+B*q := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [he, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hr, zero_add]

theorem digitAt_iff_interval {n x j d : ℕ} (hn : 2 ≤ n) :
    DigitAt n x j d ↔
      d*n^j ≤ x%(n^j*n) ∧ x%(n^j*n) < (d+1)*n^j ∧ (d ≠ 0 ∨ n^j*n ≤ x) := by
  let B := n^j
  have hB : 0 < B := pow_pos (by omega) _
  have hn0 : 0 < n := by omega
  have hcalc := residue_div x B n hB hn0
  have hBmul : B ≤ B*n := by have h := Nat.mul_le_mul_left B (show 1 ≤ n by omega); simpa using h
  change (B ≤ x ∧ x/B%n=d) ↔
    d*B ≤ x%(B*n) ∧ x%(B*n) < (d+1)*B ∧ (d ≠ 0 ∨ B*n ≤ x)
  constructor
  · rintro ⟨hBx,hd⟩
    rw [hd] at hcalc
    refine ⟨(Nat.le_div_iff_mul_le hB).mp hcalc.ge,
      (Nat.div_lt_iff_lt_mul hB).mp (hcalc.trans_lt (Nat.lt_succ_self d)), ?_⟩
    by_cases h : d=0
    · right
      have hxB : 1 ≤ x/B := (Nat.le_div_iff_mul_le hB).mpr (by simpa)
      have hquot : n ≤ x/B := by
        by_contra! hn'
        have hz : x/B = 0 := (Nat.mod_eq_of_lt hn').symm.trans (hd.trans h)
        omega
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hquot
    · exact Or.inl h
  · rintro ⟨hl,hu,hz⟩
    have hdlo : d ≤ (x%(B*n))/B := (Nat.le_div_iff_mul_le hB).mpr hl
    have hdhi : (x%(B*n))/B < d+1 := (Nat.div_lt_iff_lt_mul hB).mpr hu
    refine ⟨?_,hcalc.symm.trans (by omega)⟩
    rcases hz with hp | hp
    · have hd : B ≤ d*B := by
        have h := Nat.mul_le_mul_right B (show 1 ≤ d by omega)
        simpa using h
      exact hd.trans (hl.trans (Nat.mod_le _ _))
    · exact hBmul.trans hp

theorem firstAtLeast_le_iff {x m k : ℕ} (hx : 0 < x) (hm : 0 < m) :
    firstAtLeast x m ≤ k ↔ x ≤ k*m := by
  unfold firstAtLeast
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hm]
  omega

theorem firstAtLeast_bounds {x m : ℕ} (hx : 0 < x) (hm : 0 < m) :
    0 < firstAtLeast x m ∧ x ≤ firstAtLeast x m*m ∧ firstAtLeast x m*m < x+m := by
  have hl := (firstAtLeast_le_iff (k:=firstAtLeast x m) hx hm).mp le_rfl
  have h := Nat.div_mul_le_self (x-1) m
  refine ⟨Nat.succ_pos _,hl,?_⟩
  unfold firstAtLeast
  rw [Nat.add_mul,one_mul]
  omega

def threshold (n B d : ℕ) : ℕ := if d=0 then B*n else d*B

private theorem threshold_pos {n B d : ℕ} (hn : 0 < n) (hB : 0 < B) :
    0 < threshold n B d := by
  by_cases hd : d=0
  · simpa [threshold,hd] using Nat.mul_pos hB hn
  · simpa [threshold,hd] using Nat.mul_pos (Nat.pos_of_ne_zero hd) hB

private theorem digit_lower {n x d j : ℕ} (hn : 2 ≤ n) (h : DigitAt n x j d) :
    threshold n (n^j) d ≤ x := by
  obtain ⟨hl,_,hz⟩ := (digitAt_iff_interval hn).mp h
  by_cases hd : d=0
  · simp only [threshold,if_pos hd]
    exact hz.resolve_left (fun h => h hd)
  · simpa [threshold,hd] using hl.trans (Nat.mod_le _ _)

private theorem digit_in_first_interval {n x d j : ℕ} (hn : 2 ≤ n) (hd : d < n)
    (hl : threshold n (n^j) d ≤ x) (hu : x < threshold n (n^j) d+n^j) :
    DigitAt n x j d := by
  let B := n^j
  have hB : 0 < B := pow_pos (by omega) _
  have hBn : B ≤ B*n := by have h := Nat.mul_le_mul_left B (show 1 ≤ n by omega); simpa using h
  apply (digitAt_iff_interval hn).mpr
  change d*B ≤ x%(B*n) ∧ x%(B*n) < (d+1)*B ∧ (d≠0∨B*n ≤ x)
  change threshold n B d ≤ x at hl
  change x < threshold n B d+B at hu
  by_cases hz : d=0
  · subst d
    change B*n ≤ x at hl
    change x < B*n+B at hu
    have hr : x-B*n < B := by omega
    have hrM := hr.trans_le hBn
    have e : x%(B*n) = x-B*n := by
      calc
        x%(B*n) = ((x-B*n)+B*n)%(B*n) := congrArg (· % (B*n)) (Nat.sub_add_cancel hl).symm
        _ = x-B*n := by simp [Nat.add_mod, Nat.mod_eq_of_lt hrM]
    simp [e,hr,hl]
  · simp only [threshold,if_neg hz] at hl hu
    have hf : x < (d+1)*B := by simpa [Nat.add_mul] using hu
    have hlast : (d+1)*B ≤ B*n := by
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hd)
      simpa [Nat.mul_comm] using h
    rw [Nat.mod_eq_of_lt (hf.trans_le hlast)]
    exact ⟨hl,hf,Or.inl hz⟩

theorem place_witness {n m d j : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hd : d < n)
    (hmB : m ≤ n^j) :
    DigitAt n (firstAtLeast (threshold n (n^j) d) m * m) j d := by
  have hp : 0 < threshold n (n^j) d := threshold_pos (by omega) (pow_pos (by omega) _)
  obtain ⟨_,hl,hu⟩ := firstAtLeast_bounds hp hm
  exact digit_in_first_interval hn hd hl (hu.trans_le (Nat.add_le_add_left hmB _))

theorem universal_coverage {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) : Covers n m (bound n) := by
  intro d hd
  have hn0 : 0 < n := by omega
  by_cases hz : d=0
  · subst d
    refine ⟨n,hn0,le_max_left _ _,0,?_⟩
    simp only [DigitAt,pow_zero,Nat.div_one]
    exact ⟨Nat.mul_pos hn0 hm, Nat.mul_mod_right n m⟩
  · let l := n.log m
    let B := n^l
    have hBm : B ≤ m := Nat.pow_log_le_self n hm.ne'
    have hmN : m < n*B := by
      simpa [l,B,pow_succ'] using Nat.lt_pow_succ_log_self (by omega : 1 < n) m
    have hnB : n*B=(n-1)*B+B := by
      have hh : n-1+1=n := by omega
      calc n*B = (n-1+1)*B := congrArg (fun k => k*B) hh.symm
           _ = _ := by ring
    have hD : 0 < d := Nat.pos_of_ne_zero hz
    by_cases hsmall : (n-1)*m < n*B
    · have heq : (n-1)*m = (n-1)*B+(n-1)*(m-B) := by
        calc
          (n-1)*m = (n-1)*(B+(m-B)) := congrArg _ (Nat.add_sub_of_le hBm).symm
          _ = _ := by ring
      have hgap : (n-1)*(m-B) < B := by omega
      have hDgap := (Nat.mul_le_mul_right (m-B) (show d ≤ n-1 by omega)).trans_lt hgap
      have hDm : d*m=d*B+d*(m-B) := by
        calc d*m = d*(B+(m-B)) := congrArg _ (Nat.add_sub_of_le hBm).symm
             _ = _ := by ring
      have hloc : DigitAt n (d*m) l d := by
        refine digit_in_first_interval hn hd ?_ ?_
        · simpa [threshold,hz,B] using Nat.mul_le_mul_left d hBm
        · change d*m < threshold n B d+B
          simp only [threshold,if_neg hz]
          omega
      exact ⟨d,hD,(by omega : d ≤ n).trans (le_max_left _ _),l,hloc⟩
    · let K := firstAtLeast (d*n^(l+1)) m
      have hmB : m ≤ n^(l+1) := by simpa [B,pow_succ'] using hmN.le
      have hpos : 0 < d*n^(l+1) := Nat.mul_pos hD (pow_pos hn0 _)
      have hle : K ≤ d*(n-1) := by
        apply (firstAtLeast_le_iff hpos hm).mpr
        have h := Nat.mul_le_mul_left d (le_of_not_gt hsmall)
        calc d*n^(l+1) = d*(n*B) := by simp [B,pow_succ']
             _ ≤ d*((n-1)*m) := h
             _ = d*(n-1)*m := by ring
      have hbig : d*(n-1) ≤ (n-1)^2 := by
        simpa [pow_two] using Nat.mul_le_mul_right (n-1) (show d ≤ n-1 by omega)
      refine ⟨K,Nat.succ_pos _,hle.trans (hbig.trans (le_max_right _ _)),l+1,?_⟩
      simpa [K,threshold,hz] using place_witness (j:=l+1) hn hm hd hmB

theorem seen_with_bounded_place {n m d K J : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hd : d < n)
    (hJ : m ≤ n^J) :
    Seen n m d K ↔ ∃ k, 0 < k ∧ k ≤ K ∧ ∃ j ≤ J, DigitAt n (k*m) j d := by
  constructor
  · rintro ⟨k,hk,hK,j,hj⟩
    by_cases h : j ≤ J
    · exact ⟨k,hk,hK,j,h,hj⟩
    · have hpow : n^J ≤ n^j := Nat.pow_le_pow_right (by omega) (by omega)
      have hT : threshold n (n^J) d ≤ threshold n (n^j) d := by
        by_cases heq : d=0
        · simpa [threshold,heq] using Nat.mul_le_mul_right n hpow
        · simpa [threshold,heq] using Nat.mul_le_mul_left d hpow
      have hX := hT.trans (digit_lower hn hj)
      have hpos : 0 < threshold n (n^J) d := threshold_pos (by omega) (pow_pos (by omega) _)
      have hk' := (firstAtLeast_le_iff hpos hm).mpr hX
      exact ⟨firstAtLeast (threshold n (n^J) d) m,Nat.succ_pos _,hk'.trans hK,
        J,le_rfl,place_witness hn hm hd hJ⟩
  · rintro ⟨k,hk,hK,j,_,hj⟩
    exact ⟨k,hk,hK,j,hj⟩

def firstEligible (n m d j : ℕ) : ℕ :=
  if d=0 then firstAtLeast (n^j*n) m else 1

def residueIndicator (n m d j k : ℕ) : ℕ :=
  let B := n^j
  let M := B*n
  (k*m+M-d*B)/M - (k*m+M-(d+1)*B)/M

def positionCount (n m d j K : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc (firstEligible n m d j) K, residueIndicator n m d j k

def prefixCount (n m d J K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (J+1), positionCount n m d j K

private theorem eligible_pos (n m d j : ℕ) : 0 < firstEligible n m d j := by
  by_cases h : d=0 <;> simp [firstEligible,h,firstAtLeast]

private theorem eligible_iff {n m d j k : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hk : 0 < k) :
    firstEligible n m d j ≤ k ↔ d≠0 ∨ n^j*n ≤ k*m := by
  have ht : 0 < n^j*n := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  by_cases h : d=0
  · simpa [firstEligible,h] using (firstAtLeast_le_iff (k:=k) ht hm)
  · simp [firstEligible,h, show 1 ≤ k from hk]

theorem indicator_formula {n m d j k : ℕ} (hn : 2 ≤ n) (hd : d < n) :
    residueIndicator n m d j k =
      if d*n^j ≤ (k*m)%(n^j*n) ∧ (k*m)%(n^j*n) < (d+1)*n^j then 1 else 0 := by
  have hB : 0 < n^j := pow_pos (by omega) _
  have hM : 0 < n^j*n := Nat.mul_pos hB (by omega)
  have h₁ := Nat.mul_le_mul_right (n^j) (Nat.le_succ d)
  have h₂ : (d+1)*n^j ≤ n^j*n := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (n^j) (Nat.succ_le_of_lt hd)
  exact interval_indicator _ _ _ _ hM h₁ h₂

private theorem sum_pos_iff {α : Type*} (S : Finset α) (f : α → ℕ) :
    0 < (∑ i ∈ S, f i) ↔ ∃ i ∈ S, 0 < f i := by
  classical
  constructor
  · intro h
    by_contra! hh
    have hzero : (∑ i ∈ S, f i)=0 :=
      Finset.sum_eq_zero (fun i hi => by have := hh i hi; omega)
    omega
  · rintro ⟨i,hi,h⟩
    exact h.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)

theorem positionCount_pos_iff {n m d j K : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hd : d < n) :
    0 < positionCount n m d j K ↔ ∃ k, 0 < k ∧ k ≤ K ∧ DigitAt n (k*m) j d := by
  classical
  rw [positionCount,sum_pos_iff]
  constructor
  · rintro ⟨k,hk,hI⟩
    have hks := Finset.mem_Icc.mp hk
    have hp : 0 < k := (eligible_pos n m d j).trans_le hks.1
    have hLead := (eligible_iff hn hm hp).mp hks.1
    rw [indicator_formula hn hd] at hI
    by_cases h :
        d*n^j ≤ k*m%(n^j*n) ∧ k*m%(n^j*n) < (d+1)*n^j
    · exact ⟨k,hp,hks.2,(digitAt_iff_interval hn).mpr ⟨h.1,h.2,hLead⟩⟩
    · simp [h] at hI
  · rintro ⟨k,hk,hK,ha⟩
    obtain ⟨hl,hu,hLead⟩ := (digitAt_iff_interval hn).mp ha
    refine ⟨k,Finset.mem_Icc.mpr ⟨(eligible_iff hn hm hk).mpr hLead,hK⟩,?_⟩
    rw [indicator_formula hn hd,if_pos ⟨hl,hu⟩]
    decide

theorem prefixCount_pos_iff {n m d J K : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hd : d < n)
    (hJ : m ≤ n^J) : 0 < prefixCount n m d J K ↔ Seen n m d K := by
  rw [prefixCount,sum_pos_iff,seen_with_bounded_place hn hm hd hJ]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨k,hk,hK,ha⟩ := (positionCount_pos_iff hn hm hd).mp h
    exact ⟨k,hk,hK,j,Nat.lt_succ_iff.mp (Finset.mem_range.mp hj),ha⟩
  · rintro ⟨k,hk,hK,j,hj,ha⟩
    exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj),
      (positionCount_pos_iff hn hm hd).mpr ⟨k,hk,hK,ha⟩⟩

/-- An exact finite formula for the first multiplier of any digit. -/
theorem first_multiplier_formula {n m d : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hd : d < n) :
    let candidates := (Finset.Icc 1 (bound n)).filter
      (fun K => 0 < prefixCount n m d (n.clog m) K)
    ∃ h : candidates.Nonempty, IsLeast {K | Seen n m d K} (candidates.min' h) := by
  let candidates := (Finset.Icc 1 (bound n)).filter
    (fun K => 0 < prefixCount n m d (n.clog m) K)
  have hs := universal_coverage hn hm d hd
  have hJ := Nat.le_pow_clog (by omega : 1 < n) m
  have hb : bound n ∈ candidates := Finset.mem_filter.mpr ⟨
    Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ n).trans (le_max_left _ _),le_rfl⟩,
    (prefixCount_pos_iff hn hm hd hJ).mpr hs⟩
  let hne : candidates.Nonempty := ⟨bound n,hb⟩
  refine ⟨hne,?_⟩
  have hIn := Finset.min'_mem candidates hne
  refine ⟨(prefixCount_pos_iff hn hm hd hJ).mp (Finset.mem_filter.mp hIn).2, ?_⟩
  intro K hK
  change Seen n m d K at hK
  by_cases h : K ≤ (bound n)
  · obtain ⟨k,hk,hkK,hOcc⟩ := hK
    have hmem : K ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h⟩,
      (prefixCount_pos_iff hn hm hd hJ).mpr ⟨k,hk,hkK,hOcc⟩⟩
    exact Finset.min'_le candidates K hmem
  · exact (Finset.min'_le candidates (bound n) hb).trans (le_of_not_ge h)

theorem coverage_via_prefix_counts {n m K : ℕ} (hn : 2 ≤ n) (hm : 0 < m) :
    Covers n m K ↔ ∀ d < n, 0 < prefixCount n m d (n.clog m) K := by
  have hJ := Nat.le_pow_clog (show 1 < n from hn) m
  exact ⟨fun h d hd => (prefixCount_pos_iff hn hm hd hJ).mpr (h d hd),
    fun h d hd => (prefixCount_pos_iff hn hm hd hJ).mp (h d hd)⟩

/-- A family where the last digit to appear is n-1 and the exact stopping
index is (n/g)*h*(n-1). -/
theorem family_coverage_iff {n g h : ℕ} (hn : 2 ≤ n) (hh : 0 < h) (hgh : h < g)
    (hgn : g∣n) (hhn : h∣n) (K : ℕ) :
    Covers n (g*(n/h)) K ↔ (n/g)*h*(n-1) ≤ K := by
  let m := g*(n/h)
  let L := (n/g)*h*(n-1)
  change Covers n m K ↔ L ≤ K
  have hG : g*(n/g)=n := by rw [Nat.mul_comm, Nat.div_mul_cancel hgn]
  have hH : h*(n/h)=n := by rw [Nat.mul_comm, Nat.div_mul_cancel hhn]
  have hg0 : 0 < g := hh.trans hgh
  have hGpos : 0 < n/g := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn0 : n=0 := by simpa [hz] using hG.symm
    omega
  have hHpos : 0 < n/h := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn0 : n=0 := by simpa [hz] using hH.symm
    omega
  have hm : 0 < m := Nat.mul_pos hg0 hHpos
  have hLm : L*m=(n-1)*n^2 := by
    calc L*m = (n-1)*(g*(n/g))*(h*(n/h)) := by dsimp [L,m]; ring
         _ = (n-1)*n^2 := by rw [hG,hH,pow_two]; ring
  have hlast : (n-1)%g=g-1 := by
    have hg' : g-1+1=g := by omega
    have ht' : n/g-1+1=n/g := by omega
    have heq : n-1 = g-1+(n/g-1)*g := by
      have eq : n=(g-1)+(n/g-1)*g+1 := by
        calc
          n = g*(n/g) := hG.symm
          _ = g*((n/g-1)+1) := congrArg (fun t => g*t) ht'.symm
          _ = (n/g-1)*g+g := by ring
          _ = (g-1)+(n/g-1)*g+1 := by omega
      omega
    calc (n-1)%g = (g-1+(n/g-1)*g)%g := congrArg (·%g) heq
         _ = g-1 := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have units (k : ℕ) : ¬ DigitAt n (k*m) 0 (n-1) := by
    intro hD
    have hD' : (k*m)%n=n-1 := by simpa using hD.2
    have hgm : g∣k*m := ⟨k*(n/h), by dsimp [m]; ring⟩
    have hmod := congrArg (·%g) hD'
    rw [Nat.mod_mod_of_dvd _ hgn, Nat.dvd_iff_mod_eq_zero.mp hgm, hlast] at hmod
    omega
  have next (k : ℕ) : ¬ DigitAt n (k*m) 1 (n-1) := by
    intro hD
    have hD' : (k*m/n)%n=n-1 := by simpa using hD.2
    have hdiv : k*m/n = k*g/h := by
      calc k*m/n = (k*g*(n/h))/(h*(n/h)) := by simp [m,hH,Nat.mul_assoc]
           _ = k*g/h := Nat.mul_div_mul_right _ _ hHpos
    have hmod := congrArg (·%g) hD'
    rw [hdiv, Nat.mod_mod_of_dvd _ hgn, hlast] at hmod
    have hshort := top_residue_omits_last k g h hh hgh
    omega
  constructor
  · intro hc
    obtain ⟨k,_,hk,j,hj⟩ := hc (n-1) (by omega)
    have h2 : 2 ≤ j := by
      by_contra! hsmall
      have h : j=0 ∨ j=1 := by omega
      rcases h with rfl | rfl
      · exact units k hj
      · exact next k hj
    have hf : (n-1)*n^j ≤ k*m := by
      simpa [threshold,show n-1≠0 by omega] using digit_lower hn hj
    have hp := Nat.pow_le_pow_right (show 0 < n by omega) h2
    have hh' : L*m ≤ k*m := by
      rw [hLm]
      exact (Nat.mul_le_mul_left (n-1) hp).trans hf
    exact (Nat.le_of_mul_le_mul_right hh' hm).trans hk
  · intro hK d hd
    by_cases hz : d=0
    · subst d
      have hL : n/g ≤ L := by
        have hfac := Nat.mul_pos hh (show 0 < n-1 by omega)
        calc n/g=(n/g)*1 := by simp
             _ ≤ (n/g)*(h*(n-1)) := Nat.mul_le_mul_left _ hfac
             _=L := by simp [L,Nat.mul_assoc]
      have hj : (n/g)*m=n*(n/h) := by
        calc (n/g)*m=(g*(n/g))*(n/h) := by dsimp [m]; ring
             _=n*(n/h) := by rw [hG]
      refine ⟨n/g,hGpos,hL.trans hK,0,?_⟩
      simp only [DigitAt,pow_zero,Nat.div_one,hj]
      exact ⟨Nat.mul_pos (by omega) hHpos,Nat.mul_mod_right _ _⟩
    · have hg_le := Nat.le_of_dvd (show 0 < n by omega) hgn
      have hm_le : m ≤ n^2 := by
        simpa [m,pow_two] using Nat.mul_le_mul hg_le (Nat.div_le_self n h)
      let k := firstAtLeast (d*n^2) m
      have hp : 0 < d*n^2 := Nat.mul_pos (Nat.pos_of_ne_zero hz) (pow_pos (by omega) _)
      have hk : k ≤ L := by
        apply (firstAtLeast_le_iff hp hm).mpr
        rw [hLm]
        exact Nat.mul_le_mul_right (n^2) (show d ≤ n-1 by omega)
      refine ⟨k,Nat.succ_pos _,hk.trans hK,2,?_⟩
      simpa [k,threshold,hz] using place_witness (j:=2) hn hm hd hm_le

theorem near_quadratic_family {g : ℕ} (hg : 2 ≤ g) (K : ℕ) :
    Covers (g*(g-1)) (g*g) K ↔ (g-1)^2*(g*(g-1)-1) ≤ K := by
  have hh : 0 < g-1 := by omega
  have hn : 2 ≤ g*(g-1) := hg.trans (by simpa using Nat.mul_le_mul_left g hh)
  have hgn : g∣g*(g-1) := ⟨g-1,rfl⟩
  have hhn : g-1∣g*(g-1) := ⟨g,Nat.mul_comm _ _⟩
  have h := family_coverage_iff hn hh (by omega) hgn hhn K
  simpa [Nat.mul_div_cancel g hh, Nat.mul_div_cancel_left (g-1) (show 0 < g by omega), pow_two] using h

def floorSum (N M a b : ℕ) : ℕ := ∑ i ∈ Finset.range N, (a*i+b)/M

theorem count_as_floor_sums {n m d j K : ℕ} (hn : 2 ≤ n) (hd : d < n) :
    let B := n^j
    let M := B*n
    let L := firstEligible n m d j
    let N := K+1-L
    positionCount n m d j K =
      floorSum N M m (m*L+M-d*B) - floorSum N M m (m*L+M-(d+1)*B) := by
  let B := n^j
  let M := B*n
  let L := firstEligible n m d j
  let N := K+1-L
  let A := d*B
  let C := (d+1)*B
  change positionCount n m d j K = floorSum N M m (m*L+M-A) - floorSum N M m (m*L+M-C)
  have hAM : A ≤ M := by
    change d*B ≤ B*n
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right B hd.le
  have hCM : C ≤ M := by
    change (d+1)*B ≤ B*n
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right B (Nat.succ_le_of_lt hd)
  have hset : Finset.Icc L K = (Finset.range N).image (fun i => L+i) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hL,hK⟩
      exact ⟨k-L,by dsimp [N]; omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      dsimp [N] at hi
      omega
  have hshift (c i : ℕ) (hc : c ≤ M) :
      ((L+i)*m+M-c)/M = (m*i+(m*L+M-c))/M := by
    have ha : (L+i)*m+M = m*i+(m*L+M) := by ring
    exact congrArg (·/M) (by omega)
  have hMono (i : ℕ) :
      (m*i+(m*L+M-C))/M ≤ (m*i+(m*L+M-A))/M := by
    have h : A ≤ C := by dsimp [A,C]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact Nat.div_le_div_right (by omega)
  have hEq : positionCount n m d j K =
      ∑ i ∈ Finset.range N, ((m*i+(m*L+M-A))/M - (m*i+(m*L+M-C))/M) := by
    unfold positionCount
    change (∑ k ∈ Finset.Icc L K, residueIndicator n m d j k) = _
    rw [hset,Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      change ((L+i)*m+M-A)/M - ((L+i)*m+M-C)/M = _
      rw [hshift A i hAM,hshift C i hCM]
    · intro x _ y _ h
      exact Nat.add_left_cancel h
  have hs :
      (∑ i ∈ Finset.range N, ((m*i+(m*L+M-A))/M - (m*i+(m*L+M-C))/M)) +
        floorSum N M m (m*L+M-C) = floorSum N M m (m*L+M-A) := by
    unfold floorSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (hMono i)
  rw [← hEq] at hs
  omega

private theorem count_initial {N t : ℕ} (ht : t ≤ N) :
    (∑ j ∈ Finset.range N, if j < t then (1:ℕ) else 0) = t := by
  rw [← Finset.sum_filter]
  have heq : (Finset.range N).filter (fun j => j < t) = Finset.range t := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp [heq]

private theorem reflect_sum (N : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range N, f (N-1-i)) = ∑ i ∈ Finset.range N, f i := by
  apply Finset.sum_bij (fun i _ => N-1-i)
  · intro i hi
    have hh := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj heq
    have h₁ := Finset.mem_range.mp hi
    have h₂ := Finset.mem_range.mp hj
    omega
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact ⟨N-1-i,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl

private theorem sum_indices (N : ℕ) : (∑ i ∈ Finset.range N, i) = N*(N-1)/2 := by
  exact Finset.sum_range_id N

theorem floorSum_extract (N M a b : ℕ) (hM : 0 < M) :
    floorSum N M a b =
      floorSum N M (a%M) (b%M) + (a/M)*(N*(N-1)/2) + (b/M)*N := by
  have h (i : ℕ) : (a*i+b)/M = ((a%M)*i+b%M)/M + (a/M)*i+b/M := by
    have e : a*i+b = ((a%M)*i+b%M) + M*((a/M)*i+b/M) := by
      calc a*i+b = (a%M+M*(a/M))*i+(b%M+M*(b/M)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
           _ = _ := by ring
    calc
      (a*i+b)/M = (((a%M)*i+b%M) + M*((a/M)*i+b/M))/M := congrArg (·/M) e
      _ = ((a%M)*i+b%M)/M + (a/M)*i+b/M := by rw [Nat.add_mul_div_left _ _ hM,add_assoc]
  have hlin : (∑ i ∈ Finset.range N, (a/M)*i) = (a/M)*(N*(N-1)/2) := by
    calc
      _ = (a/M) * (∑ i ∈ Finset.range N, i) := by rw [Finset.mul_sum]
      _ = _ := by rw [sum_indices]
  have hconst : (∑ i ∈ Finset.range N, b/M) = (b/M)*N := by
    calc
      _ = N*(b/M) := by simp
      _ = _ := Nat.mul_comm _ _
  unfold floorSum
  simp only [h,Finset.sum_add_distrib]
  rw [hlin,hconst]

/-- After reducing the offset modulo M, exchange the roles of the numerator
slope and denominator by counting the same integer points in the other order. -/
theorem floorSum_swap (N M a b : ℕ) (hM : 0 < M) (hb : b < M) :
    floorSum N M a b = floorSum ((a*N+b)/M) a M ((a*N+b)%M) := by
  let q := (a*N+b)/M
  let r := (a*N+b)%M
  change floorSum N M a b = floorSum q a M r
  have hqr : q*M+r=a*N+b := by simpa [q,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (a*N+b) M
  have hBound (i : ℕ) (hi : i < N) : (a*i+b)/M ≤ q :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a hi.le) b)
  by_cases hz : q=0
  · unfold floorSum
    rw [hz,Finset.range_zero,Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro i hi
    exact Nat.eq_zero_of_le_zero (hz ▸ hBound i (Finset.mem_range.mp hi))
  · have ha : 0 < a := by
      by_contra! h
      have heq : a=0 := by omega
      exact hz (by simp [q,heq,Nat.div_eq_of_lt hb])
    calc
      floorSum N M a b =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q,
            if (j+1)*M ≤ a*i+b then 1 else 0 := by
        unfold floorSum
        apply Finset.sum_congr rfl
        intro i hi
        simp only [← Nat.le_div_iff_mul_le hM,Nat.succ_le_iff,count_initial (hBound i (Finset.mem_range.mp hi))]
      _ = ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range N,
            if (j+1)*M ≤ a*i+b then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range q, ((q-1-j)*M+r)/a := by
        apply Finset.sum_congr rfl
        intro j hj'
        have hj := Finset.mem_range.mp hj'
        let R := (q-1-j)*M+r
        have hparts : (q-1-j)*M+(j+1)*M=q*M := by
          rw [←Nat.add_mul]
          congr 1
          omega
        have hR : R+(j+1)*M=a*N+b := by dsimp [R]; omega
        have hMle : M ≤ (j+1)*M := by
          simpa using Nat.mul_le_mul_right M (show 1 ≤ j+1 by omega)
        have hRN : R < N*a := by rw [Nat.mul_comm N a]; omega
        have hRquot : R/a ≤ N := ((Nat.div_lt_iff_lt_mul ha).mpr hRN).le
        calc
          (∑ i ∈ Finset.range N, if (j+1)*M ≤ a*i+b then 1 else 0) =
            ∑ i ∈ Finset.range N, if (j+1)*M ≤ a*(N-1-i)+b then 1 else 0 :=
              (reflect_sum N (fun i => if (j+1)*M ≤ a*i+b then 1 else 0)).symm
          _ = ∑ i ∈ Finset.range N, if i < R/a then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro i hi'
            have hi := Finset.mem_range.mp hi'
            have hadd : a*(N-1-i)+a*(i+1)=a*N := by
              rw [←Nat.mul_add]
              congr 1
              omega
            have hh : (j+1)*M ≤ a*(N-1-i)+b ↔ i < R/a := by
              rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le ha, Nat.mul_comm (i+1) a]
              omega
            simp only [hh]
          _ = R/a := count_initial hRquot
      _ = floorSum q a M r := by
        simpa [floorSum,Nat.mul_comm] using reflect_sum q (fun j => (M*j+r)/a)

/-- Compute a floor sum by reducing the slope and offset and then decreasing
the denominator as in Euclid's algorithm. -/
def fastFloorSum (N M a b : ℕ) : ℕ :=
  if hM : 0 < M then
    let A := a%M
    let B := b%M
    let smaller := if hA : 0 < A then
      fastFloorSum ((A*N+B)/M) A M ((A*N+B)%M)
      else 0
    smaller + (a/M)*(N*(N-1)/2) + (b/M)*N
  else 0
termination_by M
decreasing_by exact Nat.mod_lt _ hM

theorem fastFloorSum_correct (N M a b : ℕ) (hM : 0 < M) :
    fastFloorSum N M a b = floorSum N M a b := by
  induction M using Nat.strong_induction_on generalizing N a b with
  | h M ih =>
    rw [fastFloorSum, dif_pos hM, floorSum_extract N M a b hM]
    dsimp only
    by_cases ha : 0 < a%M
    · rw [dif_pos ha]
      have hsmall :
          fastFloorSum ((a%M*N+b%M)/M) (a%M) M ((a%M*N+b%M)%M) =
            floorSum ((a%M*N+b%M)/M) (a%M) M ((a%M*N+b%M)%M) :=
        ih (a%M) (Nat.mod_lt _ hM) ((a%M*N+b%M)/M) M ((a%M*N+b%M)%M) ha
      rw [hsmall, ←floorSum_swap N M (a%M) (b%M) hM (Nat.mod_lt _ hM)]
    · have ha0 : a%M=0 := by omega
      simp [ha0,floorSum,Nat.div_eq_of_lt (Nat.mod_lt b hM)]

theorem position_count_via_algorithm {n m d j K : ℕ} (hn : 2 ≤ n) (hd : d < n) :
    let B := n^j
    let M := B*n
    let L := firstEligible n m d j
    let N := K+1-L
    positionCount n m d j K =
      fastFloorSum N M m (m*L+M-d*B) - fastFloorSum N M m (m*L+M-(d+1)*B) := by
  have hM : 0 < n^j*n := mul_pos (pow_pos (by omega) _) (by omega)
  simpa only [fastFloorSum_correct _ _ _ _ hM] using count_as_floor_sums (m:=m) (j:=j) (K:=K) hn hd

end MultipleDigits

#print axioms MultipleDigits.occurs_iff_mem_digits
#print axioms MultipleDigits.digitAt_iff_interval
#print axioms MultipleDigits.universal_coverage
#print axioms MultipleDigits.seen_with_bounded_place
#print axioms MultipleDigits.prefixCount_pos_iff
#print axioms MultipleDigits.first_multiplier_formula
#print axioms MultipleDigits.coverage_via_prefix_counts
#print axioms MultipleDigits.family_coverage_iff
#print axioms MultipleDigits.near_quadratic_family
#print axioms MultipleDigits.count_as_floor_sums
#print axioms MultipleDigits.floorSum_extract
#print axioms MultipleDigits.floorSum_swap
#print axioms MultipleDigits.fastFloorSum_correct
#print axioms MultipleDigits.position_count_via_algorithm

