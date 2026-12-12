import Mathlib

/-!
Strict log concavity of the solution of a finite tridiagonal chain.
Indices 0 and n + 1 are the boundary values of a chain of length n.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace MO253493

private theorem deriv_nonpos_at_min {f : ℝ → ℝ} {d x T : ℝ} (hx : 0 < x)
    (hxT : x ≤ T) (hm : IsMinOn f (Icc 0 T) x) (hd : HasDerivAt f d x) :
    d ≤ 0 := by
  have hseg : openSegment ℝ x 0 ⊆ Icc 0 T :=
    (openSegment_subset_segment ℝ x 0).trans ((convex_Icc (0 : ℝ) T).segment_subset
      ⟨hx.le, hxT⟩ ⟨le_rfl, hx.le.trans hxT⟩)
  have hcone := sub_mem_posTangentConeAt_of_openSegment_subset hseg
  have hh := hm.localize.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt hcone
  have hh' : 0 ≤ -x * d := by simpa using hh
  by_contra! hp
  exact (not_lt_of_ge hh') (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) hp)

private theorem exp_linear_deriv (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
  simpa using ((hasDerivAt_id' t).const_mul c).exp

/-- A nonnegative initial condition and boundaries give a nonnegative supersolution
on a finite chain with nonnegative couplings. -/
theorem chain_nonneg (n : ℕ) (u du L C R : ℝ → ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ s ∈ Icc 0 T, ∀ j ∈ Finset.Icc 1 n,
      HasDerivAt (fun t => u t j) (du s j) s)
    (hsuper : ∀ s ∈ Icc 0 T, ∀ j ∈ Finset.Icc 1 n,
      L s j * u s (j - 1) + C s j * u s j + R s j * u s (j + 1) ≤ du s j)
    (hcoeff : ∀ s ∈ Icc 0 T, ∀ j ∈ Finset.Icc 1 n, 0 ≤ L s j ∧ 0 ≤ R s j)
    (hcont : ∀ j ∈ Finset.Icc 1 n, ContinuousOn (fun s => L s j + C s j + R s j) (Icc 0 T))
    (hinit : ∀ j ∈ Finset.Icc 1 n, 0 ≤ u 0 j)
    (hboundary : ∀ s ∈ Icc 0 T, 0 ≤ u s 0 ∧ 0 ≤ u s (n + 1)) :
    ∀ t ∈ Icc 0 T, ∀ i ∈ Finset.Icc 1 n, 0 ≤ u t i := by
  classical
  intro t ht i hi
  by_contra! hneg
  have hinterval : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  have hmax (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      ∃ s ∈ Icc 0 T, IsMaxOn (fun r => L r j + C r j + R r j) (Icc 0 T) s :=
    isCompact_Icc.exists_isMaxOn hinterval (hcont j hj)
  choose top htop htop' using hmax
  let J : Finset ℕ := Finset.Icc 1 n
  let Z : Finset {j : ℕ // j ∈ J} := J.attach
  let vcap (j : {j : ℕ // j ∈ J}) : ℝ :=
    L (top j j.2) j + C (top j j.2) j + R (top j j.2) j
  obtain ⟨jmax, _, hjmax⟩ :=
    Finset.exists_max_image Z vcap ⟨⟨i,hi⟩, Finset.mem_attach _ _⟩
  let K := vcap jmax + 1
  have hrow (s : ℝ) (hs : s ∈ Icc 0 T) (j : ℕ) (hj : j ∈ J) :
      L s j + C s j + R s j < K := by
    have hh : L s j + C s j + R s j ≤ vcap ⟨j, hj⟩ := htop' j hj hs
    have hk := hjmax ⟨j, hj⟩ (Finset.mem_attach _ _)
    dsimp [K]
    linarith
  let v (s : ℝ) (j : ℕ) := Real.exp (-K * s) * u s j
  let dv (s : ℝ) (j : ℕ) := Real.exp (-K * s) * (du s j - K * u s j)
  have hDv (s : ℝ) (hs : s ∈ Icc 0 T) (j : ℕ) (hj : j ∈ J) :
      HasDerivAt (fun r => v r j) (dv s j) s := by
    have hh : HasDerivAt (fun r => Real.exp (-K * r) * u r j)
        ((Real.exp (-K * s) * -K) * u s j + Real.exp (-K * s) * du s j) s :=
      (exp_linear_deriv (-K) s).mul (hderiv s hs j hj)
    have heq : (Real.exp (-K * s) * -K) * u s j + Real.exp (-K * s) * du s j =
        dv s j := by
      change (Real.exp (-K * s) * -K) * u s j + Real.exp (-K * s) * du s j =
        Real.exp (-K * s) * (du s j - K * u s j)
      ring
    rw [heq] at hh
    exact hh
  have hmin (j : {j : ℕ // j ∈ J}) :
      ∃ s ∈ Icc 0 T, IsMinOn (fun r => v r j) (Icc 0 T) s :=
    isCompact_Icc.exists_isMinOn hinterval
      (fun s hs => (hDv s hs j j.2).continuousAt.continuousWithinAt)
  choose low hlow hlow' using hmin
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Z (fun k => v (low k) k)
    ⟨⟨i,hi⟩, Finset.mem_attach _ _⟩
  let s := low j
  have hs := hlow j
  have hglob (r : ℝ) (hr : r ∈ Icc 0 T) (k : ℕ) (hk : k ∈ J) :
      v s j ≤ v r k := (hj ⟨k, hk⟩ (Finset.mem_attach _ _)).trans (hlow' ⟨k, hk⟩ hr)
  have hvneg : v s j < 0 :=
    (hglob t ht i hi).trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)
  have hspos : 0 < s := by
    by_contra! hzero
    have heq : s = 0 := le_antisymm hzero hs.1
    have hv0 : 0 ≤ v s j := by simpa [v, heq] using hinit j j.2
    exact (not_lt_of_ge hv0) hvneg
  have hleft : v s j ≤ v s ((j : ℕ) - 1) := by
    have hj' := Finset.mem_Icc.mp j.2
    by_cases h : (j : ℕ) = 1
    · have hz : 0 ≤ v s 0 := mul_nonneg (Real.exp_nonneg _) (hboundary s hs).1
      simpa [h] using hvneg.le.trans hz
    · exact hglob s hs _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hright : v s j ≤ v s ((j : ℕ) + 1) := by
    have hj' := Finset.mem_Icc.mp j.2
    by_cases h : (j : ℕ) = n
    · have hz : 0 ≤ v s (n + 1) := mul_nonneg (Real.exp_nonneg _) (hboundary s hs).2
      simpa [h] using hvneg.le.trans hz
    · exact hglob s hs _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hscaled :
      L s j * v s ((j : ℕ) - 1) + (C s j - K) * v s j +
        R s j * v s ((j : ℕ) + 1) ≤ dv s j := by
    have hh := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hsuper s hs j j.2) (K * u s j)) (Real.exp_nonneg (-K * s))
    have hL : L s j * v s ((j : ℕ) - 1) + (C s j - K) * v s j +
        R s j * v s ((j : ℕ) + 1) =
      Real.exp (-K * s) *
        (L s j * u s ((j : ℕ) - 1) + C s j * u s j + R s j * u s ((j : ℕ) + 1) -
          K * u s j) := by
      dsimp only [v]
      ring
    rw [hL]
    exact hh
  have hcouple := hcoeff s hs j j.2
  have hleft' := mul_le_mul_of_nonneg_left hleft hcouple.1
  have hright' := mul_le_mul_of_nonneg_left hright hcouple.2
  have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr (hrow s hs j j.2)) hvneg
  have hnonpos : dv s j ≤ 0 :=
    deriv_nonpos_at_min hspos hs.2 (hlow' j) (hDv s hs j j.2)
  linarith

/-- With a strictly positive left boundary, a nonnegative chain has strictly
positive interior at each positive time if all left couplings are positive. -/
theorem chain_strict (n : ℕ) (u du L C R : ℝ → ℕ → ℝ)
    (hderiv : ∀ s > 0, ∀ j ∈ Finset.Icc 1 n,
      HasDerivAt (fun t => u t j) (du s j) s)
    (hsuper : ∀ s > 0, ∀ j ∈ Finset.Icc 1 n,
      L s j * u s (j - 1) + C s j * u s j + R s j * u s (j + 1) ≤ du s j)
    (hcoeff : ∀ s > 0, ∀ j ∈ Finset.Icc 1 n, 0 < L s j ∧ 0 ≤ R s j)
    (hnonneg : ∀ s > 0, ∀ j ∈ Finset.Icc 1 n, 0 ≤ u s j)
    (hboundary : ∀ s > 0, 0 < u s 0 ∧ 0 ≤ u s (n + 1)) :
    ∀ t > 0, ∀ j ∈ Finset.Icc 1 n, 0 < u t j := by
  intro t ht j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hji := Finset.mem_Icc.mp hj
    have hprev : 0 < u t j := by
      by_cases heq : j = 0
      · simpa [heq] using (hboundary t ht).1
      · exact ih (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hnext : 0 ≤ u t (j + 1 + 1) := by
      by_cases heq : j + 1 = n
      · simpa [heq] using (hboundary t ht).2
      · exact hnonneg t ht _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    by_contra! hbad
    have hz : u t (j + 1) = 0 := le_antisymm hbad (hnonneg t ht _ hj)
    have hmin : IsLocalMin (fun s => u s (j + 1)) t := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simpa [hz] using hnonneg s hs _ hj
    have hd := hmin.hasDerivAt_eq_zero (hderiv t ht _ hj)
    have hle := hsuper t ht _ hj
    rw [hd, hz, mul_zero, add_zero, Nat.add_sub_cancel] at hle
    have hp := mul_pos (hcoeff t ht _ hj).1 hprev
    have hq := mul_nonneg (hcoeff t ht _ hj).2 hnext
    linarith

def defect (x y z : ℝ) : ℝ := y ^ 2 - x * z

/-- The linear diagonal profile cancels when differentiating a log-concavity defect. -/
theorem defect_stencil (a b d x₀ x₁ x₂ x₃ x₄ : ℝ) (hx : x₂ ≠ 0) :
    2 * x₂ * (d * x₂ + b * (x₁ + x₃)) -
      (((d - a) * x₁ + b * (x₀ + x₂)) * x₃ + x₁ * ((d + a) * x₃ + b * (x₂ + x₄))) =
    (b * x₃ / x₂) * defect x₀ x₁ x₂ +
      (2 * d + b * (x₁ + x₃) / x₂) * defect x₁ x₂ x₃ +
      (b * x₁ / x₂) * defect x₂ x₃ x₄ := by
  unfold defect
  field_simp
  ring

def rate (a c : ℝ) (j : ℕ) : ℝ := a * (j : ℝ) + c

def chainSlope (a c b : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  rate a c j * f j + b * (f (j - 1) + f (j + 1))

structure IsChainSolution (n : ℕ) (a c b : ℝ) (y : ℝ → ℕ → ℝ) : Prop where
  initial : ∀ j ∈ Finset.Icc 1 n, y 0 j = 1
  boundary : ∀ t ≥ 0, y t 0 = 0 ∧ y t (n + 1) = 0
  deriv : ∀ t ≥ 0, ∀ j ∈ Finset.Icc 1 n,
    HasDerivAt (fun s => y s j) (chainSlope a c b (y t) j) t

private def truncatedExp (n : ℕ) (a c : ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if i ∈ Finset.Icc 1 n then Real.exp (rate a c i * t) else 0

/-- Each coordinate dominates the solution of its uncoupled diagonal equation. -/
theorem chain_exponential_lower {n : ℕ} {a c b : ℝ} {y : ℝ → ℕ → ℝ}
    (hy : IsChainSolution n a c b y) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 n) : Real.exp (rate a c i * t) ≤ y t i := by
  let P := truncatedExp n a c
  let u (s : ℝ) (j : ℕ) := y s j - P s j
  let du (s : ℝ) (j : ℕ) := chainSlope a c b (y s) j - rate a c j * P s j
  have hp (s : ℝ) (j : ℕ) : 0 ≤ P s j := by
    dsimp [P, truncatedExp]
    split_ifs <;> positivity
  have hderiv (s : ℝ) (hs : s ∈ Icc 0 t) (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      HasDerivAt (fun r => u r j) (du s j) s := by
    have hP : HasDerivAt (fun r => P r j) (rate a c j * P s j) s := by
      simpa [P, truncatedExp, hj, mul_comm] using exp_linear_deriv (rate a c j) s
    exact (hy.deriv s hs.1 j hj).sub hP
  have hs (s : ℝ) (_ : s ∈ Icc 0 t) (j : ℕ) (_ : j ∈ Finset.Icc 1 n) :
      b * u s (j - 1) + rate a c j * u s j + b * u s (j + 1) ≤ du s j := by
    dsimp [u, du, chainSlope]
    nlinarith only [mul_nonneg hb (hp s (j - 1)), mul_nonneg hb (hp s (j + 1))]
  have h0 (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : 0 ≤ u 0 j := by
    simp [u, P, truncatedExp, Finset.mem_Icc.mp hj, hy.initial j hj]
  have hEnds (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ u s 0 ∧ 0 ≤ u s (n + 1) := by
    have he := hy.boundary s hs.1
    simp [u, P, truncatedExp, Finset.mem_Icc, he.1, he.2]
  have h := chain_nonneg n u du (fun _ _ => b) (fun _ j => rate a c j) (fun _ _ => b)
    ht hderiv hs (fun _ _ _ _ => ⟨hb,hb⟩) (fun _ _ => continuousOn_const) h0 hEnds
    t ⟨ht,le_rfl⟩ i hi
  simpa [u, P, truncatedExp, Finset.mem_Icc.mp hi] using h

theorem chain_positive {n : ℕ} {a c b : ℝ} {y : ℝ → ℕ → ℝ}
    (hy : IsChainSolution n a c b y) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 n) : 0 < y t i :=
  (Real.exp_pos _).trans_le (chain_exponential_lower hy hb ht hi)

def sequenceDefect (y : ℝ → ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  defect (y t j) (y t (j + 1)) (y t (j + 2))

def leftCoupling (b : ℝ) (y : ℝ → ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  b * y t (j + 2) / y t (j + 1)

def centralCoupling (a c b : ℝ) (y : ℝ → ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  2 * rate a c (j + 1) + b * (y t j + y t (j + 2)) / y t (j + 1)

def rightCoupling (b : ℝ) (y : ℝ → ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  b * y t j / y t (j + 1)

def defectSlope (a c b : ℝ) (y : ℝ → ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  leftCoupling b y t j * sequenceDefect y t (j - 1) +
    centralCoupling a c b y t j * sequenceDefect y t j +
    rightCoupling b y t j * sequenceDefect y t (j + 1)

theorem sequenceDefect_deriv {n : ℕ} {a c b : ℝ} {y : ℝ → ℕ → ℝ}
    (hy : IsChainSolution (n + 2) a c b y) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    HasDerivAt (fun s => sequenceDefect y s j) (defectSlope a c b y t j) t := by
  let d := chainSlope a c b (y t)
  have hji := Finset.mem_Icc.mp hj
  have h0 : j ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 : j + 1 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : j + 2 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcalc : HasDerivAt (fun s => sequenceDefect y s j)
      (2 * y t (j + 1) * d (j + 1) - (d j * y t (j + 2) + y t j * d (j + 2))) t := by
    have hw : (fun s => sequenceDefect y s j) =
        ((fun s => y s (j + 1)) ^ 2 - (fun s => y s j) * (fun s => y s (j + 2))) := by
      funext s
      rfl
    rw [hw]
    simpa [d] using
      ((hy.deriv t ht _ h1).pow 2).sub ((hy.deriv t ht _ h0).mul (hy.deriv t ht _ h2))
  have hr0 : rate a c j = rate a c (j + 1) - a := by
    simp [rate, Nat.cast_add]
    ring
  have hr2 : rate a c (j + 2) = rate a c (j + 1) + a := by
    simp [rate, Nat.cast_add]
    ring
  have hprev1 : j - 1 + 1 = j := by omega
  have hprev2 : j - 1 + 2 = j + 1 := by omega
  have hDy : 2 * y t (j + 1) * d (j + 1) -
      (d j * y t (j + 2) + y t j * d (j + 2)) = defectSlope a c b y t j := by
    unfold d chainSlope
    rw [hr0, hr2]
    simpa [defectSlope, sequenceDefect, leftCoupling, centralCoupling, rightCoupling,
      hprev1, hprev2, Nat.add_assoc] using defect_stencil a b (rate a c (j + 1))
        (y t (j - 1)) (y t j) (y t (j + 1)) (y t (j + 2)) (y t (j + 3))
        (chain_positive hy hb ht h1).ne'
  rwa [hDy] at hcalc

/-- The solution is strictly log-concave at positive time. The affine slope
of the diagonal can have either sign. -/
theorem strict_positive_defects {n : ℕ} {a c b : ℝ} {y : ℝ → ℕ → ℝ}
    (hy : IsChainSolution (n + 2) a c b y) (hb : 0 < b) :
    ∀ t > 0, ∀ j ∈ Finset.Icc 1 n, 0 < sequenceDefect y t j := by
  let L := leftCoupling b y
  let C := centralCoupling a c b y
  let R := rightCoupling b y
  have hcoeff (s : ℝ) (hs : 0 ≤ s) (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      0 < L s j ∧ 0 < R s j := by
    have hh := Finset.mem_Icc.mp hj
    have hp (i : ℕ) (h₀ : 1 ≤ i) (h₁ : i ≤ n + 2) : 0 < y s i :=
      chain_positive hy hb.le hs (Finset.mem_Icc.mpr ⟨h₀,h₁⟩)
    exact ⟨div_pos (mul_pos hb (hp _ (by omega) (by omega))) (hp _ (by omega) (by omega)),
      div_pos (mul_pos hb (hp _ (by omega) (by omega))) (hp _ (by omega) (by omega))⟩
  have hboundary (s : ℝ) (hs : 0 ≤ s) :
      0 < sequenceDefect y s 0 ∧ 0 ≤ sequenceDefect y s (n + 1) := by
    have hleft : 0 < y s 1 :=
      chain_positive hy hb.le hs (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have he := hy.boundary s hs
    exact ⟨by simpa [sequenceDefect, defect, he.1] using pow_pos hleft 2,
      by simpa [sequenceDefect, defect, he.2] using sq_nonneg (y s (n + 2))⟩
  have hNonneg (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
      0 ≤ sequenceDefect y t i := by
    have hCont (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
        ContinuousOn (fun s => L s j + C s j + R s j) (Icc 0 t) := by
      have hh := Finset.mem_Icc.mp hj
      have hyc (i : ℕ) (h₀ : 1 ≤ i) (h₁ : i ≤ n + 2) :
          ContinuousOn (fun s => y s i) (Icc 0 t) := fun s hs =>
        (hy.deriv s hs.1 i (Finset.mem_Icc.mpr ⟨h₀,h₁⟩)).continuousAt.continuousWithinAt
      have h1 := hyc j (by omega) (by omega)
      have h2 := hyc (j + 1) (by omega) (by omega)
      have h3 := hyc (j + 2) (by omega) (by omega)
      have hnz (s : ℝ) (hs : s ∈ Icc 0 t) : y s (j + 1) ≠ 0 :=
        (chain_positive hy hb.le hs.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
      exact (((continuousOn_const.mul h3).div h2 hnz).add
        (continuousOn_const.add ((continuousOn_const.mul (h1.add h3)).div h2 hnz))).add
        ((continuousOn_const.mul h1).div h2 hnz)
    have h0 (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : 0 ≤ sequenceDefect y 0 j := by
      have hh := Finset.mem_Icc.mp hj
      have h1 := hy.initial j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h2 := hy.initial (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h3 := hy.initial (j + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [sequenceDefect, defect, h1, h2, h3]
    exact chain_nonneg n (sequenceDefect y) (defectSlope a c b y) L C R ht
      (fun s hs j hj => sequenceDefect_deriv hy hb.le hs.1 hj) (fun _ _ _ _ => le_rfl)
      (fun s hs j hj => ⟨(hcoeff s hs.1 j hj).1.le, (hcoeff s hs.1 j hj).2.le⟩)
      hCont h0 (fun s hs => ⟨(hboundary s hs.1).1.le, (hboundary s hs.1).2⟩)
      t ⟨ht, le_rfl⟩ i hi
  exact chain_strict n (sequenceDefect y) (defectSlope a c b y) L C R
    (fun _ hs _ hj => sequenceDefect_deriv hy hb.le hs.le hj) (fun _ _ _ _ => le_rfl)
    (fun s hs j hj => ⟨(hcoeff s hs.le j hj).1, (hcoeff s hs.le j hj).2.le⟩)
    (fun s hs j hj => hNonneg s hs.le j hj) (fun s hs => hboundary s hs.le)

theorem strictly_decreasing_ratios {n : ℕ} {a c b : ℝ} {y : ℝ → ℕ → ℝ}
    (hy : IsChainSolution (n + 2) a c b y) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    y t (j + 2) / y t (j + 1) < y t (j + 1) / y t j := by
  have hh := Finset.mem_Icc.mp hj
  have h1 : 0 < y t j := chain_positive hy hb.le ht.le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h2 : 0 < y t (j + 1) :=
    chain_positive hy hb.le ht.le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hD := strict_positive_defects hy hb t ht j hj
  apply (div_lt_div_iff₀ h2 h1).mpr
  unfold sequenceDefect defect at hD
  nlinarith

open scoped Matrix.Norms.Operator

/-- A tridiagonal matrix with a constant common subdiagonal and superdiagonal. -/
def tridiagonal (n : ℕ) (a c b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j =>
    (if i = j then rate a c (i.val + 1) else 0) +
    (if j.val + 1 = i.val then b else 0) +
    (if i.val + 1 = j.val then b else 0))

def padded {n : ℕ} (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j ∈ Finset.Icc 1 n then
    v ⟨j - 1, by have hj := Finset.mem_Icc.mp h; omega⟩
  else 0

@[simp] theorem padded_at {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    padded v (i.val + 1) = v i := by
  have hi : i.val + 1 ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  simp [padded, hi]

theorem tridiagonal_mulVec {n : ℕ} (a c b : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (tridiagonal n a c b).mulVec v i = chainSlope a c b (padded v) (i.val + 1) := by
  classical
  have hi := i.isLt
  have hleft : (∑ j : Fin n, if j.val + 1 = i.val then b * v j else 0) =
      b * padded v i.val := by
    by_cases hz : i.val = 0
    · simp [padded, hz, Finset.mem_Icc]
    · let k : Fin n := ⟨i.val - 1, by omega⟩
      have hk : i.val ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have he (j : Fin n) : j.val + 1 = i.val ↔ j = k := by
        constructor
        · intro h
          apply Fin.ext
          dsimp [k]
          omega
        · rintro rfl
          dsimp [k]
          omega
      simp [he, padded, hk, k]
  have hright : (∑ j : Fin n, if i.val + 1 = j.val then b * v j else 0) =
      b * padded v (i.val + 2) := by
    by_cases h : i.val + 1 < n
    · let k : Fin n := ⟨i.val + 1, h⟩
      have hk : i.val + 2 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have he (j : Fin n) : i.val + 1 = j.val ↔ k = j := by
        constructor
        · intro hh
          exact Fin.ext hh
        · rintro rfl
          rfl
      simp [he, padded, hk, k]
    · have hk : i.val + 2 ∉ Finset.Icc 1 n := by
        intro hm
        have hh := Finset.mem_Icc.mp hm
        omega
      have he (j : Fin n) : i.val + 1 ≠ j.val := by
        have hj := j.isLt
        omega
      simp [padded, hk, he]
  simp only [tridiagonal, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [hleft, hright]
  simp [chainSlope, padded_at, Nat.add_assoc]
  ring

private def entryCLM {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

theorem exp_mulVec_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A)).mulVec v i)
      (A.mulVec ((NormedSpace.exp (t • A)).mulVec v) i) t := by
  have h (j : ι) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_exp_smul_const' A t)
  rw [Matrix.mulVec_mulVec]
  exact HasDerivAt.fun_sum (fun j _ => (h j).mul_const (v j))

def expVector (n : ℕ) (a c b t : ℝ) : Fin n → ℝ :=
  (NormedSpace.exp (t • tridiagonal n a c b)).mulVec (fun _ => 1)

def paddedSolution (n : ℕ) (a c b : ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  padded (expVector n a c b t) j

theorem padded_is_chain_solution (n : ℕ) (a c b : ℝ) :
    IsChainSolution n a c b (paddedSolution n a c b) := by
  constructor
  · intro j hj
    simp [paddedSolution, padded, hj, expVector, NormedSpace.exp_zero]
  · intro t _
    simp [paddedSolution, padded, Finset.mem_Icc]
  · intro t _ j hj
    let i : Fin n := ⟨j - 1, by have hh := Finset.mem_Icc.mp hj; omega⟩
    have hj' : i.val + 1 = j := by
      have hh := Finset.mem_Icc.mp hj
      dsimp [i]
      omega
    have h := exp_mulVec_deriv (tridiagonal n a c b) (fun _ => 1) t i
    change HasDerivAt (fun s => expVector n a c b s i)
      ((tridiagonal n a c b).mulVec (expVector n a c b t) i) t at h
    rw [tridiagonal_mulVec, hj'] at h
    change HasDerivAt (fun s => padded (expVector n a c b s) j)
      (chainSlope a c b (padded (expVector n a c b t)) j) t
    simpa [padded, hj, i] using h

/-- For each triple of consecutive coordinates of the tridiagonal matrix
exponential applied to the all-ones vector, the second quotient is smaller. -/
theorem matrix_strictly_decreasing_ratios (n : ℕ) {a c b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) (j : ℕ) (hj : j < n) :
    expVector (n + 2) a c b t ⟨j + 2, by omega⟩ /
      expVector (n + 2) a c b t ⟨j + 1, by omega⟩ <
    expVector (n + 2) a c b t ⟨j + 1, by omega⟩ /
      expVector (n + 2) a c b t ⟨j, by omega⟩ := by
  have hm : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h := strictly_decreasing_ratios (padded_is_chain_solution (n + 2) a c b) hb ht hm
  have h1 : j + 1 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : j + 1 + 1 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h3 : j + 1 + 2 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simpa [paddedSolution, padded, h1, h2, h3] using h

end MO253493

#print axioms MO253493.chain_nonneg
#print axioms MO253493.chain_strict
#print axioms MO253493.defect_stencil
#print axioms MO253493.chain_exponential_lower
#print axioms MO253493.sequenceDefect_deriv
#print axioms MO253493.strict_positive_defects
#print axioms MO253493.strictly_decreasing_ratios
#print axioms MO253493.padded_is_chain_solution
#print axioms MO253493.matrix_strictly_decreasing_ratios
