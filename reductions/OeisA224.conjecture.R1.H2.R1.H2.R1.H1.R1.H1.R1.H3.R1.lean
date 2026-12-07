import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! A nonsquare quotient for three prime powers forces the smallest base below 389. -/

namespace OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

private theorem quotient_eq_64 {n a k : Nat}
    (hn : 389^3 ≤ n)
    (hlo : 389^3*n ≤ 780^3*(a-1))
    (hhi : 778^3*a ≤ 390^3*n)
    (heq : n*n = k*a*(a-1)+1) : k = 64 := by
  let l := 389^3
  let m := 780^3
  let b := 778^3
  let c := 390^3
  change l*n ≤ m*(a-1) at hlo
  change b*a ≤ c*n at hhi
  have hlo' : l*n ≤ m*a := Nat.le_trans hlo (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hupper : (k*(l*l))*(n*n) < (m*m)*(n*n) := calc
    (k*(l*l))*(n*n) = k*((l*n)*(l*n)) := by ac_rfl
    _ ≤ k*((m*a)*(m*(a-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hlo' hlo)
    _ = (m*m)*(k*a*(a-1)) := by ac_rfl
    _ < (m*m)*(n*n) :=
      Nat.mul_lt_mul_of_pos_left (by rw [heq]; exact Nat.lt_succ_self _) (by decide)
  have hless : k*(l*l) < m*m := Nat.lt_of_mul_lt_mul_right hupper
  have hk65 : k < 65 := Nat.lt_of_not_ge (fun hk =>
    have hconst : m*m ≤ 65*(l*l) := by decide
    Nat.not_lt_of_ge (Nat.le_trans hconst (Nat.mul_le_mul_right _ hk)) hless)
  by_cases hk : 64 ≤ k
  · exact Nat.le_antisymm (Nat.le_of_lt_succ hk65) hk
  have hk63 : k ≤ 63 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hk)
  have hsq : n*n-1 ≤ 63*(a*a) := calc
    n*n-1 = k*a*(a-1) := by rw [heq, Nat.add_sub_cancel]
    _ ≤ (63*a)*a := Nat.mul_le_mul (Nat.mul_le_mul_right _ hk63) (Nat.sub_le _ _)
    _ = 63*(a*a) := by ac_rfl
  have hscaled : (b*b)*(n*n-1) ≤ (63*(c*c))*(n*n) := calc
    (b*b)*(n*n-1) ≤ (b*b)*(63*(a*a)) := Nat.mul_le_mul_left _ hsq
    _ = 63*((b*a)*(b*a)) := by ac_rfl
    _ ≤ 63*((c*n)*(c*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hhi hhi)
    _ = (63*(c*c))*(n*n) := by ac_rfl
  let gap := b*b-63*(c*c)
  have hconst : gap + 63*(c*c) = b*b := by decide
  have hdistrib : gap*(n*n) + (63*(c*c))*(n*n) = (b*b)*(n*n) := by
    rw [← Nat.add_mul, hconst]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hscaled
  have hsum : gap*(n*n) + (63*(c*c))*(n*n) ≤ (b*b) + (63*(c*c))*(n*n) := calc
    _ = (b*b)*(n*n) := hdistrib
    _ ≤ (63*(c*c))*(n*n) + (b*b) := Nat.sub_le_iff_le_add.mp hscaled
    _ = _ := Nat.add_comm _ _
  have hgap : gap*(n*n) ≤ b*b := Nat.le_of_add_le_add_right hsum
  have hlarge : b*b < gap*(389^3*389^3) := by decide
  have hcontra := Nat.lt_of_lt_of_le hlarge (Nat.mul_le_mul_left gap (Nat.mul_le_mul hn hn))
  exact False.elim ((Nat.not_lt_of_ge hgap) hcontra)

private theorem three_counts_quotient {u v w a b c k : Nat}
    (hu : 389 ≤ u) (hv : 389 ≤ v) (hw : 389 ≤ w)
    (ha : 389*u + 390 ≤ 780*a ∧ 778*a ≤ 390*u)
    (hb : 389*v + 390 ≤ 780*b ∧ 778*b ≤ 390*v)
    (hc : 389*w + 390 ≤ 780*c ∧ 778*c ≤ 390*w)
    (h : (u*v*w)*(u*v*w) = k*(a*b*c)*(a*b*c-1)+1) : k = 64 := by
  have hN : 389^3 ≤ u*v*w := Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw
  have hmul : 389^3*(u*v*w) + (390*389*389)*(v*w) ≤ 780^3*(a*b*c) := calc
    _ = ((389*u+390)*(389*v))*(389*w) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul]
      ac_rfl
    _ ≤ (780*a)*(780*b)*(780*c) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha.1 (Nat.le_trans (Nat.le_add_right _ _) hb.1))
        (Nat.le_trans (Nat.le_add_right _ _) hc.1)
    _ = _ := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
  have hmargin : 780^3 ≤ (390*389*389)*(v*w) :=
    Nat.le_trans (by decide : 780^3 ≤ (390*389*389)*(389*389))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hv hw))
  have hlo : 389^3*(u*v*w) ≤ 780^3*(a*b*c-1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left hmargin _) hmul)
  have hhi : 778^3*(a*b*c) ≤ 390^3*(u*v*w) := calc
    _ = (778*a)*(778*b)*(778*c) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    _ ≤ (390*u)*(390*v)*(390*w) := Nat.mul_le_mul (Nat.mul_le_mul ha.2 hb.2) hc.2
    _ = _ := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
  exact quotient_eq_64 hN hlo hhi h

private theorem large_base_cleared {p q r u v w a b c cp cq cr k : Nat}
    (hu : 389 ≤ u) (hv : 389 ≤ v) (hw : 389 ≤ w)
    (ha : 389*u + 390 ≤ 780*a ∧ 778*a ≤ 390*u)
    (hb : 389*v + 390 ≤ 780*b ∧ 778*b ≤ 390*v)
    (hc : 389*w + 390 ≤ 780*c ∧ 778*c ≤ 390*w)
    (hpa : 2*(p+1)*a = p*u+cp)
    (hqb : 2*(q+1)*b = q*v+cq)
    (hrc : 2*(r+1)*c = r*w+cr)
    (h : let d := 8*(p+1)*(q+1)*(r+1)
         let s := (p*u+cp)*(q*v+cq)*(r*w+cr)
         d^2*((u*v*w)^2-1) = k*s*(s-d)) : k = 64 := by
  let d := 8*(p+1)*(q+1)*(r+1)
  let s := (p*u+cp)*(q*v+cq)*(r*w+cr)
  let n := u*v*w
  let A := a*b*c
  change d^2*(n^2-1) = k*s*(s-d) at h
  have hd : d*A = s := calc
    _ = (2*(p+1)*a)*(2*(q+1)*b)*(2*(r+1)*c) := by
      change (2*2*2)*(p+1)*(q+1)*(r+1)*(a*b*c) = _
      ac_rfl
    _ = _ := by rw [hpa, hqb, hrc]
  have hsub : d*(A-1) = s-d := by rw [Nat.mul_sub_left_distrib, hd, Nat.mul_one]
  have hmul : d^2*(n*n-1) = d^2*(k*A*(A-1)) := calc
    _ = d^2*(n^2-1) := by simp [Nat.pow_succ]
    _ = k*s*(s-d) := h
    _ = _ := by
      rw [← hsub, ← hd]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
  have hDpos : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos p)) (Nat.succ_pos q)) (Nat.succ_pos r)
  have hD2pos : 0 < d^2 := Nat.pow_pos hDpos
  have hcancel : n*n-1 = k*A*(A-1) :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq hmul) hD2pos)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq hmul.symm) hD2pos)
  have hzero : 0 < 389 := by decide
  have hNpos : 0 < n :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.lt_of_lt_of_le hzero hu) (Nat.lt_of_lt_of_le hzero hv))
      (Nat.lt_of_lt_of_le hzero hw)
  have hN : 1 ≤ n*n := Nat.succ_le_of_lt (Nat.mul_pos hNpos hNpos)
  have heq : n*n = k*A*(A-1)+1 := calc
    _ = (n*n-1)+1 := (Nat.sub_add_cancel hN).symm
    _ = _ := by rw [hcancel]
  exact three_counts_quotient hu hv hw ha hb hc heq

/-- With largest exponent one, the first two prime powers both have repeated factors. -/
def H1 : Prop :=
  ∀ p q r e f k : Nat, p.Prime → q.Prime → r.Prime →
    3 ≤ p → p < q → q < r → p < 389 → 1 < e → 1 < f → (2<e ∨ 2<f) →
    25 < k → k < 214 → ¬IsSquare k →
    let d := 8*(p+1)*(q+1)*(r+1)
    let s := (p*p^e+(if Even e then p+2 else 2*p+1)) *
      (q*q^f+(if Even f then q+2 else 2*q+1)) *
      (r*r+(if Even (1 : Nat) then r+2 else 2*r+1))
    d^2*((p^e*q^f*r)^2-1) ≠ k*s*(s-d)

/-- With largest exponent greater than one, the third prime satisfies a different window bound. -/
def H2 : Prop :=
  ∀ p q r e f g k : Nat, p.Prime → q.Prime → r.Prime →
    3 ≤ p → p < q → q < r → p < 389 → 0 < e → 0 < f → 1 < g →
    ¬(f=1 ∧ g=1 ∨ e=1 ∧ g=1 ∨ e=1 ∧ f=1) → (2<e ∨ 2<f ∨ 2<g) →
    25 < k → k < 214 → ¬IsSquare k →
    let d := 8*(p+1)*(q+1)*(r+1)
    let s := (p*p^e+(if Even e then p+2 else 2*p+1)) *
      (q*q^f+(if Even f then q+2 else 2*q+1)) * (r*r^g+(if Even g then r+2 else 2*r+1))
    d^2*((p^e*q^f*r^g)^2-1) ≠ k*s*(s-d)

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro one repeated p q r e f g k hp hq hr hp3 hpq hqr _ he hf hg hRepeat hHigh hkLo hkHi hkNotSquare
  by_cases hpSmall : p < 389
  · by_cases hgOne : g = 1
    · subst g
      have he' : 1 < e := by
        by_contra h
        exact hRepeat (Or.inr (Or.inl ⟨by omega, rfl⟩))
      have hf' : 1 < f := by
        by_contra h
        exact hRepeat (Or.inl ⟨by omega, rfl⟩)
      have hHigh' : 2 < e ∨ 2 < f := by omega
      simpa only [pow_one] using
        one p q r e f k hp hq hr hp3 hpq hqr hpSmall he' hf' hHigh' hkLo hkHi hkNotSquare
    · exact repeated p q r e f g k hp hq hr hp3 hpq hqr hpSmall he hf (by omega)
        hRepeat hHigh hkLo hkHi hkNotSquare
  have hpLarge : 389 ≤ p := Nat.le_of_not_gt hpSmall
  have hqLarge : 389 ≤ q := Nat.le_trans hpLarge hpq.le
  have hrLarge : 389 ≤ r := Nat.le_trans hqLarge hqr.le
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hqOdd := hq.odd_of_ne_two (by omega)
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hpa := OMA.RoughSquares.cleared p e hp hpOdd
  have hqb := OMA.RoughSquares.cleared q f hq hqOdd
  have hrc := OMA.RoughSquares.cleared r g hr hrOdd
  let u := p^e
  let v := q^f
  let w := r^g
  let a := OeisA224.a u
  let b := OeisA224.a v
  let c := OeisA224.a w
  let cp := if Even e then p+2 else 2*p+1
  let cq := if Even f then q+2 else 2*q+1
  let cr := if Even g then r+2 else 2*r+1
  have hu : 389 ≤ u := Nat.le_trans hpLarge (Nat.le_pow he)
  have hv : 389 ≤ v := Nat.le_trans hqLarge (Nat.le_pow hf)
  have hw : 389 ≤ w := Nat.le_trans hrLarge (Nat.le_pow hg)
  have ha : 389*u + 390 ≤ 780*a ∧ 778*a ≤ 390*u :=
    ⟨OMA.A224QuotientBounds.factor_count_lower p e a 389 hpLarge hpa,
      OMA.A224QuotientBounds.factor_count_upper p e a 389 hp.pos he hpLarge hpa⟩
  have hb : 389*v + 390 ≤ 780*b ∧ 778*b ≤ 390*v :=
    ⟨OMA.A224QuotientBounds.factor_count_lower q f b 389 hqLarge hqb,
      OMA.A224QuotientBounds.factor_count_upper q f b 389 hq.pos hf hqLarge hqb⟩
  have hc : 389*w + 390 ≤ 780*c ∧ 778*c ≤ 390*w :=
    ⟨OMA.A224QuotientBounds.factor_count_lower r g c 389 hrLarge hrc,
      OMA.A224QuotientBounds.factor_count_upper r g c 389 hr.pos hg hrLarge hrc⟩
  intro hEq
  have hk : k = 64 :=
    large_base_cleared (p := p) (q := q) (r := r) (cp := cp) (cq := cq) (cr := cr)
      hu hv hw ha hb hc hpa hqb hrc hEq
  apply hkNotSquare
  rw [hk]
  exact ⟨8, by decide⟩

end OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
