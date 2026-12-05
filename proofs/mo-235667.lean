import OMAStatements.S_mo_235667
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Real

/-!
Disproof of `OMA.S_mo_235667.main` (MathOverflow 235667 — Getting an a priori energy estimate
from PDE weak formulation).

Take `T = 1`, `c₁ = 1`, `c₂ = 1`, and FIXED smooth initial data
  `u₀(x) = (1/2) cos(π x)`, `v₀(x) = cos(π x)` on `Ω = (0, 1)`.
For any integer frequency `k ≥ 2`, set `α = π² k² / 192`,
  `b(t) = exp(α t³ - (π² / 2) t)`,
  `v(t, x) = b(t) cos(π x)`,
  `u(t, x) = (1/2) b(t) cos(π x) + (t / 4) b(t) cos(k π x)`.
1. `u, v` are `C^∞`, have fixed initial data `u(0, x) = u₀(x)` and `v(0, x) = v₀(x)`, and
   `∫_0^1 v(t, x) dx = 0` for all `t`.
2. For every `t ∈ [0, 1]`, the second inequality holds identically:
     `(d/dt) ∫ v² + ∫ v_x² = 3 α t² b(t)² = (k² π² t² / 64) b(t)² ≤ (1/2) ∫ u_x²`.
3. For every `t ∈ [0, 1]`, `∫ u v - ∫ u² = ((4 - t²) / 32) b(t)² ≥ (3/32) b(t)²`, while
   `(d/dt) ∫ u² + ∫ u_x² ≤ C(k) b(t)²`, so choosing `n ∈ ℕ` sufficiently large makes the first
   inequality hold for all `t ∈ [0, 1]`.
4. Yet on `[1/2, 1]`, `b(t)² = exp(2 α t³ - π² t) ≥ exp(α/4 - π²) ≥ α/4 - π²`, so both
   `∫_0^1 ∫_0^1 u² dx dt` and `∫_0^1 ∫_0^1 v² dx dt` are at least `π² k² / 12288 - π² / 16`,
   which exceeds any proposed uniform bound `M` for sufficiently large `k`.
-/

namespace OMA.P_mo_235667

open OMA.S_mo_235667
open scoped ContDiff

private noncomputable def u₀Fun (x : ℝ) : ℝ := (1 / 2 : ℝ) * cos (π * x)

private noncomputable def v₀Fun (x : ℝ) : ℝ := cos (π * x)

private noncomputable def αVal (k : ℕ) : ℝ := π ^ 2 * (k : ℝ) ^ 2 / 192

private noncomputable def bFun (k : ℕ) (t : ℝ) : ℝ :=
  exp (αVal k * t ^ 3 - π ^ 2 / 2 * t)

private noncomputable def vFun (k : ℕ) (t x : ℝ) : ℝ :=
  bFun k t * cos (π * x)

private noncomputable def uFun (k : ℕ) (t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * bFun k t * cos (π * x) +
  (t / 4) * bFun k t * cos ((k : ℝ) * π * x)

private lemma int_cos_nat {m : ℕ} (hm : 0 < m) :
    ∫ x in (0 : ℝ)..1, cos ((m : ℝ) * π * x) = 0 := by
  have hm_ne : ((m : ℝ) * π) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') pi_ne_zero
  let F : ℝ → ℝ := fun x => sin ((m : ℝ) * π * x) / ((m : ℝ) * π)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (cos ((m : ℝ) * π * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => (m : ℝ) * π * s) ((m : ℝ) * π) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * π)
    have h2 := (h1.sin).div_const ((m : ℝ) * π)
    refine h2.congr_deriv ?_
    field_simp [hm_ne]
  have hcont : Continuous (fun x : ℝ => cos ((m : ℝ) * π * x)) :=
    continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  simp [F, sin_nat_mul_pi]

private lemma int_cos_sq_nat {m : ℕ} (hm : 0 < m) :
    ∫ x in (0 : ℝ)..1, (cos ((m : ℝ) * π * x)) ^ 2 = 1 / 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, (cos ((m : ℝ) * π * x)) ^ 2 =
      ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) + (1 / 2 : ℝ) * cos (((2 * m : ℕ) : ℝ) * π * x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have h2 : ((2 * m : ℕ) : ℝ) * π * x = 2 * ((m : ℝ) * π * x) := by
      push_cast; ring
    rw [h2, cos_two_mul]
    ring
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, int_cos_nat (by omega)]
  simp

private lemma int_sin_sq_nat {m : ℕ} (hm : 0 < m) :
    ∫ x in (0 : ℝ)..1, (sin ((m : ℝ) * π * x)) ^ 2 = 1 / 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, (sin ((m : ℝ) * π * x)) ^ 2 =
      ∫ x in (0 : ℝ)..1, (1 - (cos ((m : ℝ) * π * x)) ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    linarith [sin_sq_add_cos_sq ((m : ℝ) * π * x)]
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    int_cos_sq_nat hm]
  simp
  norm_num

private lemma int_cos_mul_cos {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in (0 : ℝ)..1, cos (π * x) * cos ((k : ℝ) * π * x) = 0 := by
  have hcongr : ∫ x in (0 : ℝ)..1, cos (π * x) * cos ((k : ℝ) * π * x) =
      ∫ x in (0 : ℝ)..1,
        ((1 / 2 : ℝ) * cos (((k + 1 : ℕ) : ℝ) * π * x) +
         (1 / 2 : ℝ) * cos (((k - 1 : ℕ) : ℝ) * π * x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have hp : ((k + 1 : ℕ) : ℝ) * π * x = (k : ℝ) * π * x + π * x := by
      push_cast; ring
    have hm : ((k - 1 : ℕ) : ℝ) * π * x = (k : ℝ) * π * x - π * x := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hp, hm, cos_add, cos_sub]
    ring
  rw [hcongr, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_cos_nat (by omega), int_cos_nat (by omega)]
  ring

private lemma int_sin_mul_sin {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in (0 : ℝ)..1, sin (π * x) * sin ((k : ℝ) * π * x) = 0 := by
  have hcongr : ∫ x in (0 : ℝ)..1, sin (π * x) * sin ((k : ℝ) * π * x) =
      ∫ x in (0 : ℝ)..1,
        ((1 / 2 : ℝ) * cos (((k - 1 : ℕ) : ℝ) * π * x) -
         (1 / 2 : ℝ) * cos (((k + 1 : ℕ) : ℝ) * π * x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have hp : ((k + 1 : ℕ) : ℝ) * π * x = (k : ℝ) * π * x + π * x := by
      push_cast; ring
    have hm : ((k - 1 : ℕ) : ℝ) * π * x = (k : ℝ) * π * x - π * x := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hp, hm, cos_add, cos_sub]
    ring
  rw [hcongr, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_cos_nat (by omega), int_cos_nat (by omega)]
  ring

private lemma int_v_eq_zero (k : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, vFun k t x = 0 := by
  unfold vFun
  rw [intervalIntegral.integral_const_mul]
  have h1 := int_cos_nat (m := 1) Nat.zero_lt_one
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1, mul_zero]

private lemma int_v_sq (k : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (vFun k t x) ^ 2 = (1 / 2 : ℝ) * (bFun k t) ^ 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, (vFun k t x) ^ 2 =
      ∫ x in (0 : ℝ)..1, (bFun k t) ^ 2 * (cos (π * x)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _; unfold vFun; ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have h1 := int_cos_sq_nat (m := 1) Nat.zero_lt_one
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1]
  ring

private lemma int_u_sq {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (uFun k t x) ^ 2 = ((4 + t ^ 2) / 32) * (bFun k t) ^ 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, (uFun k t x) ^ 2 =
      ∫ x in (0 : ℝ)..1,
        (((1 / 4 : ℝ) * (bFun k t) ^ 2) * (cos (π * x)) ^ 2 +
         ((t / 4) * (bFun k t) ^ 2) * (cos (π * x) * cos ((k : ℝ) * π * x)) +
         ((t ^ 2 / 16) * (bFun k t) ^ 2) * (cos ((k : ℝ) * π * x)) ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _; unfold uFun; ring
  rw [hcongr,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h1 := int_cos_sq_nat (m := 1) Nat.zero_lt_one
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1, int_cos_mul_cos hk, int_cos_sq_nat (by omega)]
  ring

private lemma int_u_mul_v {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, uFun k t x * vFun k t x = (1 / 4 : ℝ) * (bFun k t) ^ 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, uFun k t x * vFun k t x =
      ∫ x in (0 : ℝ)..1,
        (((1 / 2 : ℝ) * (bFun k t) ^ 2) * (cos (π * x)) ^ 2 +
         ((t / 4) * (bFun k t) ^ 2) * (cos (π * x) * cos ((k : ℝ) * π * x))) := by
    apply intervalIntegral.integral_congr
    intro x _; unfold uFun vFun; ring
  rw [hcongr,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 := int_cos_sq_nat (m := 1) Nat.zero_lt_one
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1, int_cos_mul_cos hk]
  ring

private lemma deriv_vFun (k : ℕ) (t x : ℝ) :
    deriv (vFun k t) x = -(π * bFun k t * sin (π * x)) := by
  have h1 : HasDerivAt (fun s : ℝ => π * s) π x := by
    simpa using (hasDerivAt_id x).const_mul π
  have h2 := (h1.cos).const_mul (bFun k t)
  have h3 : HasDerivAt (vFun k t) (-(π * bFun k t * sin (π * x))) x := by
    refine h2.congr_deriv ?_
    ring
  exact h3.deriv

private lemma deriv_uFun (k : ℕ) (t x : ℝ) :
    deriv (uFun k t) x =
      -((π / 2) * bFun k t * sin (π * x)) -
       (((k : ℝ) * π * t / 4) * bFun k t * sin ((k : ℝ) * π * x)) := by
  have h1 : HasDerivAt (fun s : ℝ => π * s) π x := by
    simpa using (hasDerivAt_id x).const_mul π
  have hk1 : HasDerivAt (fun s : ℝ => (k : ℝ) * π * s) ((k : ℝ) * π) x := by
    simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * π)
  have ha := (h1.cos).const_mul ((1 / 2 : ℝ) * bFun k t)
  have hb := (hk1.cos).const_mul ((t / 4) * bFun k t)
  have hsum := ha.add hb
  have h3 : HasDerivAt (uFun k t)
      (-((π / 2) * bFun k t * sin (π * x)) -
       (((k : ℝ) * π * t / 4) * bFun k t * sin ((k : ℝ) * π * x))) x := by
    refine hsum.congr_deriv ?_
    ring
  exact h3.deriv

private lemma int_dv_sq (k : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (deriv (vFun k t) x) ^ 2 = (π ^ 2 / 2) * (bFun k t) ^ 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, (deriv (vFun k t) x) ^ 2 =
      ∫ x in (0 : ℝ)..1, (π ^ 2 * (bFun k t) ^ 2) * (sin (π * x)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _; dsimp only; rw [deriv_vFun]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have h1 := int_sin_sq_nat (m := 1) Nat.zero_lt_one
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1]
  ring

private lemma int_du_sq {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (deriv (uFun k t) x) ^ 2 =
      (π ^ 2 / 8 + (k : ℝ) ^ 2 * π ^ 2 * t ^ 2 / 32) * (bFun k t) ^ 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, (deriv (uFun k t) x) ^ 2 =
      ∫ x in (0 : ℝ)..1,
        (((π ^ 2 / 4) * (bFun k t) ^ 2) * (sin (π * x)) ^ 2 +
         (((k : ℝ) * π ^ 2 * t / 4) * (bFun k t) ^ 2) *
           (sin (π * x) * sin ((k : ℝ) * π * x)) +
         (((k : ℝ) ^ 2 * π ^ 2 * t ^ 2 / 16) * (bFun k t) ^ 2) *
           (sin ((k : ℝ) * π * x)) ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _; dsimp only; rw [deriv_uFun]; ring
  rw [hcongr,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h1 := int_sin_sq_nat (m := 1) Nat.zero_lt_one
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1, int_sin_mul_sin hk, int_sin_sq_nat (by omega)]
  ring

private lemma hasDerivAt_bFun_sq (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (bFun k s) ^ 2)
      ((6 * αVal k * t ^ 2 - π ^ 2) * (bFun k t) ^ 2) t := by
  have heq : (fun s => (bFun k s) ^ 2) = fun s => exp (2 * αVal k * s ^ 3 - π ^ 2 * s) := by
    ext s
    unfold bFun
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [heq]
  have hexp_d : HasDerivAt (fun s : ℝ => 2 * αVal k * s ^ 3 - π ^ 2 * s)
      (6 * αVal k * t ^ 2 - π ^ 2) t := by
    have h1 := ((hasDerivAt_pow 3 t).const_mul (2 * αVal k)).sub
      ((hasDerivAt_id t).const_mul (π ^ 2))
    refine h1.congr_deriv ?_
    simp
    ring
  have h := hexp_d.exp
  refine h.congr_deriv ?_
  rw [← congrFun heq t]
  ring

private lemma contDiff_bFun (k : ℕ) : ContDiff ℝ ∞ (bFun k) :=
  contDiff_exp.comp
    ((contDiff_const.mul (contDiff_id.pow 3)).sub (contDiff_const.mul contDiff_id))

private lemma contDiff_uFun (k : ℕ) : ContDiff ℝ ∞ (Function.uncurry (uFun k)) := by
  have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bFun k p.1) := (contDiff_bFun k).comp contDiff_fst
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cos (π * p.2)) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hck : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cos ((k : ℝ) * π * p.2)) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  exact ((contDiff_const.mul hb).mul hc1).add (((contDiff_fst.div_const 4).mul hb).mul hck)

private lemma contDiff_vFun (k : ℕ) : ContDiff ℝ ∞ (Function.uncurry (vFun k)) :=
  ((contDiff_bFun k).comp contDiff_fst).mul
    (contDiff_cos.comp (contDiff_const.mul contDiff_snd))

private lemma int_bFun_sq_lower {k : ℕ} :
    αVal k / 8 - π ^ 2 / 2 ≤ ∫ t in (0 : ℝ)..1, (bFun k t) ^ 2 := by
  have hcont : Continuous (fun t => (bFun k t) ^ 2) := (contDiff_bFun k).continuous.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (bFun k t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  have hmono : ∫ t in (1 / 2 : ℝ)..1, (αVal k / 4 - π ^ 2) ≤
      ∫ t in (1 / 2 : ℝ)..1, (bFun k t) ^ 2 := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hcont.intervalIntegrable (1 / 2) 1)
    intro t ht
    have hsq_eq : (bFun k t) ^ 2 = exp (2 * αVal k * t ^ 3 - π ^ 2 * t) := by
      unfold bFun; rw [sq, ← exp_add]; congr 1; ring
    rw [hsq_eq]
    have hα_nn : 0 ≤ αVal k := by unfold αVal; positivity
    have hcube : (1 / 8 : ℝ) ≤ t ^ 3 := by nlinarith [ht.1, sq_nonneg t]
    have hexp_ge : αVal k / 4 - π ^ 2 ≤ 2 * αVal k * t ^ 3 - π ^ 2 * t := by
      nlinarith [ht.1, ht.2, sq_nonneg π]
    linarith [add_one_le_exp (2 * αVal k * t ^ 3 - π ^ 2 * t)]
  have hconst_int : ∫ _ in (1 / 2 : ℝ)..1, (αVal k / 4 - π ^ 2) =
      αVal k / 8 - π ^ 2 / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

end OMA.P_mo_235667

open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235667.main) := by
  open OMA.S_mo_235667 OMA.P_mo_235667 in
  intro hmain
  have hu₀ : ContDiff ℝ ∞ u₀Fun :=
    contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hv₀ : ContDiff ℝ ∞ v₀Fun :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  obtain ⟨M, hM⟩ := hmain 1 1 1 zero_lt_one zero_lt_one zero_lt_one u₀Fun v₀Fun hu₀ hv₀
  obtain ⟨k0, hk0⟩ := exists_nat_gt (12288 * (max M 0 + π ^ 2 / 16) / π ^ 2)
  let k : ℕ := max k0 2
  have hk2 : 2 ≤ k := le_max_right _ _
  have hk_ge : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (le_max_left _ _)
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hpi_sq_pos : 0 < π ^ 2 := sq_pos_of_pos pi_pos
  have hM_lt : M < (1 / 8 : ℝ) * (αVal k / 8 - π ^ 2 / 2) := by
    have h1 : 12288 * (max M 0 + π ^ 2 / 16) < (k0 : ℝ) * π ^ 2 :=
      (div_lt_iff₀ hpi_sq_pos).1 hk0
    have h2 : (k0 : ℝ) * π ^ 2 ≤ (k : ℝ) ^ 2 * π ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans hk_ge hk_sq) (le_of_lt hpi_sq_pos)
    have h3 : max M 0 + π ^ 2 / 16 < (1 / 8 : ℝ) * (αVal k / 8) := by
      unfold αVal
      linarith
    linarith [le_max_left M 0]
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((32 / 3 : ℝ) * (1 / 16 + (15 / 16 : ℝ) * αVal k + π ^ 2 / 8 +
      (k : ℝ) ^ 2 * π ^ 2 / 32))
  have hsat : SatisfiesEnergySystem 1 1 1 n u₀Fun v₀Fun (uFun k) (vFun k) := by
    refine ⟨contDiff_uFun k, contDiff_vFun k, ?_, ?_, ?_, ?_⟩
    · intro x _
      simp [uFun, vFun, bFun, u₀Fun, v₀Fun]
    · intro t _
      rw [int_v_eq_zero, int_v_eq_zero]
    · intro t ht
      have heq_u : (fun s => ∫ x in (0 : ℝ)..1, (uFun k s x) ^ 2) =
          fun s => ((4 + s ^ 2) / 32) * (bFun k s) ^ 2 := funext (int_u_sq hk2)
      rw [heq_u, int_du_sq hk2 t, int_u_sq hk2 t, int_u_mul_v hk2 t]
      have hdu : HasDerivAt (fun s => ((4 + s ^ 2) / 32) * (bFun k s) ^ 2)
          (((2 * t / 32) + ((4 + t ^ 2) / 32) * (6 * αVal k * t ^ 2 - π ^ 2)) *
            (bFun k t) ^ 2) t := by
        have hp : HasDerivAt (fun s : ℝ => (4 + s ^ 2) / 32) (2 * t / 32) t := by
          have h := ((hasDerivAt_const t (4 : ℝ)).add (hasDerivAt_pow 2 t)).div_const 32
          refine h.congr_deriv ?_
          simp
        have hm := hp.mul (hasDerivAt_bFun_sq k t)
        refine hm.congr_deriv ?_
        ring
      rw [hdu.deriv]
      have hb_nn : 0 ≤ (bFun k t) ^ 2 := sq_nonneg _
      have hα_nn : 0 ≤ αVal k := by unfold αVal; positivity
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have ht_sq_le : t ^ 2 ≤ 1 := by nlinarith
      have ht_sq_nn : 0 ≤ t ^ 2 := sq_nonneg t
      have hcoeff :
          (2 * t / 32 + (4 + t ^ 2) / 32 * (6 * αVal k * t ^ 2 - π ^ 2)) +
          1 * (π ^ 2 / 8 + (k : ℝ) ^ 2 * π ^ 2 * t ^ 2 / 32) +
          (n : ℝ) * ((4 + t ^ 2) / 32) ≤ (n : ℝ) * (1 / 4) := by
        have hpart1 : 2 * t / 32 + (4 + t ^ 2) / 32 * (6 * αVal k * t ^ 2 - π ^ 2) ≤
            1 / 16 + (15 / 16 : ℝ) * αVal k := by
          have h1 : 6 * αVal k * t ^ 2 - π ^ 2 ≤ 6 * αVal k := by
            nlinarith [sq_nonneg π]
          have h2 : (4 + t ^ 2) / 32 * (6 * αVal k * t ^ 2 - π ^ 2) ≤
              (5 / 32 : ℝ) * (6 * αVal k) := by
            have h4t : 0 ≤ (4 + t ^ 2) / 32 := by positivity
            have h5 : (4 + t ^ 2) / 32 ≤ 5 / 32 := by linarith
            calc
              (4 + t ^ 2) / 32 * (6 * αVal k * t ^ 2 - π ^ 2)
                  ≤ (4 + t ^ 2) / 32 * (6 * αVal k) :=
                    mul_le_mul_of_nonneg_left h1 h4t
              _ ≤ (5 / 32 : ℝ) * (6 * αVal k) :=
                    mul_le_mul_of_nonneg_right h5 (by positivity)
          linarith
        have hpart2 : π ^ 2 / 8 + (k : ℝ) ^ 2 * π ^ 2 * t ^ 2 / 32 ≤
            π ^ 2 / 8 + (k : ℝ) ^ 2 * π ^ 2 / 32 := by
          have hm : (k : ℝ) ^ 2 * π ^ 2 * t ^ 2 ≤ (k : ℝ) ^ 2 * π ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left ht_sq_le (by positivity)
          linarith
        have hpart3 : (3 / 32 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (1 / 4 - (4 + t ^ 2) / 32) := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        linarith
      nlinarith
    · intro t _
      have heq_v : (fun s => ∫ x in (0 : ℝ)..1, (vFun k s x) ^ 2) =
          fun s => (1 / 2 : ℝ) * (bFun k s) ^ 2 := funext (int_v_sq k)
      rw [heq_v, int_dv_sq k t, int_du_sq hk2 t]
      have hdv : HasDerivAt (fun s => (1 / 2 : ℝ) * (bFun k s) ^ 2)
          ((3 * αVal k * t ^ 2 - π ^ 2 / 2) * (bFun k t) ^ 2) t := by
        have h := (hasDerivAt_bFun_sq k t).const_mul (1 / 2 : ℝ)
        refine h.congr_deriv ?_
        ring
      rw [hdv.deriv]
      have hα_def : 3 * αVal k = (k : ℝ) ^ 2 * π ^ 2 / 64 := by
        unfold αVal; ring
      have hnonneg_extra : 0 ≤ (π ^ 2 / 16) * (bFun k t) ^ 2 := by positivity
      have hlhs : (3 * αVal k * t ^ 2 - π ^ 2 / 2) * (bFun k t) ^ 2 +
          1 * (π ^ 2 / 2 * (bFun k t) ^ 2) =
          ((k : ℝ) ^ 2 * π ^ 2 * t ^ 2 / 64) * (bFun k t) ^ 2 := by
        linear_combination (t ^ 2 * (bFun k t) ^ 2) * hα_def
      rw [hlhs]
      linarith
  have hbound := hM n (uFun k) (vFun k) hsat
  have hcont_b : Continuous (fun t => (bFun k t) ^ 2) := (contDiff_bFun k).continuous.pow 2
  have hu_ge : (1 / 8 : ℝ) * (αVal k / 8 - π ^ 2 / 2) ≤
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (uFun k t x) ^ 2 := by
    simp_rw [int_u_sq hk2]
    have hmono : ∫ t in (0 : ℝ)..1, (1 / 8 : ℝ) * (bFun k t) ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ((4 + t ^ 2) / 32) * (bFun k t) ^ 2 := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      intro t _
      nlinarith [sq_nonneg t, sq_nonneg (bFun k t)]
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [int_bFun_sq_lower (k := k)]
  have hv_ge : (1 / 8 : ℝ) * (αVal k / 8 - π ^ 2 / 2) ≤
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (vFun k t x) ^ 2 := by
    simp_rw [int_v_sq k]
    rw [intervalIntegral.integral_const_mul]
    have hb_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (bFun k t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
    linarith [int_bFun_sq_lower (k := k)]
  rcases hbound with hu_le | hv_le <;> linarith
