-- Credit: @zhibuzhibu
import OMAStatements.S_mo_316055
open Real

open Filter MeasureTheory
open scoped Topology

namespace OMA.Work

lemma scaled_square {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    lam * (u / √ lam) ^ 2 = u ^ 2 := by
  rw [div_pow, sq_sqrt hlam.le]
  exact mul_div_cancel₀ _ hlam.ne'

lemma kernel_integrable (M : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (hM : Integrable (fun u : ℝ => M (-u ^ 2))) :
    Integrable (fun u : ℝ => M (-a * u ^ 2)) := by
  simpa only [mul_pow, sq_sqrt ha.le, neg_mul] using
    hM.comp_mul_left' (sqrt_pos.2 ha).ne'

lemma kernel_integral (M : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, M (-a * u ^ 2)) =
      (√ a)⁻¹ * ∫ u : ℝ, M (-u ^ 2) := by
  have h := Measure.integral_comp_mul_left (fun u : ℝ => M (-u ^ 2)) (√ a)
  change (∫ u : ℝ, M (-(√ a * u) ^ 2)) = _ at h
  simpa only [mul_pow, sq_sqrt ha.le, neg_mul, abs_inv,
    abs_of_pos (sqrt_pos.2 ha), smul_eq_mul] using h

lemma argument_limit (g : ℝ → ℝ) (c : ℝ)
    (hg : Tendsto (fun x => g x / x ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 (-c)))
    (u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun lam : ℝ => lam * g (u / √ lam)) atTop (𝓝 (-c * u ^ 2)) := by
  have hx : Tendsto (fun lam : ℝ => u / √ lam) atTop (𝓝 0) :=
    tendsto_sqrt_atTop.const_div_atTop u
  have hx' : Tendsto (fun lam : ℝ => u / √ lam)
      atTop (nhdsWithin 0 {0}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      div_ne_zero hu (sqrt_pos.2 hlam).ne'
  apply ((hg.comp hx').mul_const (u ^ 2)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hn : (u / √ lam) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero hu (sqrt_pos.2 hlam).ne')
  calc
    g (u / √ lam) / (u / √ lam) ^ 2 * u ^ 2 =
        g (u / √ lam) / (u / √ lam) ^ 2 *
          (lam * (u / √ lam) ^ 2) := by rw [scaled_square hlam u]
    _ = lam * (g (u / √ lam) / (u / √ lam) ^ 2 *
          (u / √ lam) ^ 2) := by ring
    _ = lam * g (u / √ lam) := by rw [div_mul_cancel₀ _ hn]

lemma rescaled_bound (f g M : ℝ → ℝ) (B c₀ : ℝ)
    (hc₀ : 0 < c₀) (hf : ∀ x, |f x| ≤ B)
    (hg : ∀ x, g x ≤ -c₀ * x ^ 2) (hM : ∀ t, 0 ≤ M t)
    (hmono : ∀ x y, x ≤ y → y ≤ 0 → M x ≤ M y)
    {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    ‖f (u / √ lam) * M (lam * g (u / √ lam))‖ ≤
      B * M (-c₀ * u ^ 2) := by
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf 0)
  have harg : lam * g (u / √ lam) ≤ -c₀ * u ^ 2 := by
    calc
      lam * g (u / √ lam) ≤
          lam * (-c₀ * (u / √ lam) ^ 2) :=
        mul_le_mul_of_nonneg_left (hg _) hlam.le
      _ = -c₀ * (lam * (u / √ lam) ^ 2) := by ring
      _ = -c₀ * u ^ 2 := by rw [scaled_square hlam u]
  have hkernel : M (lam * g (u / √ lam)) ≤ M (-c₀ * u ^ 2) :=
    hmono _ _ harg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (sq_nonneg u))
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (hM _)]
  exact mul_le_mul (hf _) hkernel (hM _) hB

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_316055.main := by
  intro f g M B c₀ c hc₀ hc hf hf0 hfB hg hgB hg0 hM hMpos hMmono hMint
  let F : ℝ → ℝ → ℝ := fun lam u =>
    f (u / √ lam) * M (lam * g (u / √ lam))
  have hmeas : ∀ lam : ℝ, AEStronglyMeasurable (F lam) := by
    intro lam
    have hx : Measurable (fun u : ℝ => u / √ lam) :=
      measurable_id.div_const _
    exact ((hf.comp hx).mul
      (hM.measurable.comp ((hg.comp hx).const_mul lam))).aestronglyMeasurable
  have hbound : ∀ᶠ lam : ℝ in atTop, ∀ᵐ u : ℝ,
      ‖F lam u‖ ≤ B * M (-c₀ * u ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact Filter.Eventually.of_forall
      (OMA.Work.rescaled_bound f g M B c₀ hc₀ hfB hgB hMpos hMmono hlam)
  have hboundint : Integrable (fun u : ℝ => B * M (-c₀ * u ^ 2)) :=
    (OMA.Work.kernel_integrable M hc₀ hMint).const_mul B
  have hpoint : ∀ᵐ u : ℝ,
      Tendsto (fun lam : ℝ => F lam u) atTop (𝓝 (f 0 * M (-c * u ^ 2))) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with u hu
    have hx : Tendsto (fun lam : ℝ => u / √ lam) atTop (𝓝 0) :=
      tendsto_sqrt_atTop.const_div_atTop u
    exact (hf0.tendsto.comp hx).mul
      ((hM.continuousAt).tendsto.comp (OMA.Work.argument_limit g c hg0 u hu))
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => B * M (-c₀ * u ^ 2))
    (Filter.Eventually.of_forall hmeas) hbound hboundint hpoint
  have hvalue : (∫ u : ℝ, f 0 * M (-c * u ^ 2)) =
      (f 0 / √ c) * ∫ u : ℝ, M (-u ^ 2) := by
    rw [integral_const_mul, OMA.Work.kernel_integral M hc]
    simp only [div_eq_mul_inv, mul_assoc]
  rw [hvalue] at hconv
  apply hconv.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  simpa only [F, abs_of_pos (sqrt_pos.2 hlam), smul_eq_mul] using
    Measure.integral_comp_div (fun x : ℝ => f x * M (lam * g x)) (√ lam)
