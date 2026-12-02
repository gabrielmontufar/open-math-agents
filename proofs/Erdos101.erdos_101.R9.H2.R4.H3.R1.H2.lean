import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1

/-! Ordered-block extraction adapts @sn31122 (#76355) to the slope–intercept target of #79870. -/
open Finset
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H2 := by
  intro δ hδ
  let m : ℕ := Nat.ceil (8 / δ) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : (8 : ℝ) / δ ≤ (m : ℝ) := by
    have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / δ) : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact h1.trans h2
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have h8_le : (8 : ℝ) ≤ δ * (m : ℝ) := by
    have h := (div_le_iff₀ hδ).1 hm_ge
    linarith
  let ε : ℝ := δ / (2 * (2 : ℝ) ^ m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε/2, by positivity, 4 * m, ?_⟩
  intro P A hN hu h4 hdense'
  let I (l p : ℝ × ℝ) := p.2 = l.1*p.1+l.2
  let u (p : ℝ × ℝ) := p.1
  let V := P
  have hdense := hdense'.le
  have hlin (p : ℝ × ℝ) (hp : p ∈ V) (q : ℝ × ℝ) (hq : q ∈ V) (hne : p ≠ q)
      (L : ℝ × ℝ) (_ : L ∈ A) (M : ℝ × ℝ) (_ : M ∈ A)
      (h1 : I L p) (h2 : I L q) (h3 : I M p) (h4 : I M q) : L = M := by
    have hdiff : p.1 ≠ q.1 := fun h => hne (hu hp hq h)
    dsimp [I] at h1 h2 h3 h4
    have eq : (L.1-M.1)*(p.1-q.1) = 0 := by nlinarith only [h1,h2,h3,h4]
    have he := sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_right (sub_ne_zero.2 hdiff))
    exact Prod.ext he (by rw [he] at h1; linarith)
  set n : ℕ := V.card with hn_def
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  let rk : (ℝ × ℝ) → ℕ := fun p => (V.filter (fun q => u q < u p)).card
  have hrk_lt : ∀ p ∈ V, rk p < n := by
    intro p hp
    dsimp only [rk]
    rw [hn_def]
    refine card_lt_card ?_
    rw [ssubset_iff_subset_ne]
    refine ⟨filter_subset _ V, ?_⟩
    intro heq
    have : p ∈ V.filter (fun q => u q < u p) := by rw [heq]; exact hp
    exact lt_irrefl (u p) (mem_filter.1 this).2
  have hrk_mono : ∀ p ∈ V, ∀ q ∈ V, u p < u q → rk p < rk q := by
    intro p hp q hq hpq
    dsimp only [rk]
    refine card_lt_card ?_
    rw [ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hxf := mem_filter.1 hx
      exact mem_filter.2 ⟨hxf.1, hxf.2.trans hpq⟩
    · intro heq
      have hpmem : p ∈ V.filter (fun x => u x < u q) := mem_filter.2 ⟨hp, hpq⟩
      rw [← heq] at hpmem
      exact lt_irrefl (u p) (mem_filter.1 hpmem).2
  have hrk_lt_iff : ∀ p ∈ V, ∀ q ∈ V, rk p < rk q ↔ u p < u q := by
    intro p hp q hq
    refine ⟨fun hlt => ?_, hrk_mono p hp q hq⟩
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact h
    · exfalso
      have hpq : p = q := hu hp hq h
      subst hpq
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hrk_mono q hq p hp h)
  have hrk_inj : Set.InjOn rk (V : Set (ℝ × ℝ)) := by
    intro p hp q hq heq
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact absurd heq (ne_of_lt (hrk_mono p hp q hq h))
    · exact hu hp hq h
    · exact absurd heq (ne_of_gt (hrk_mono q hq p hp h))
  let blk : (ℝ × ℝ) → Fin m := fun p =>
    if hp : p ∈ V then
      ⟨(rk p * m) / n, (Nat.div_lt_iff_lt_mul hn_pos).2
        (by rw [Nat.mul_comm m n]; exact Nat.mul_lt_mul_of_pos_right (hrk_lt p hp) hm_pos)⟩
    else ⟨0, hm_pos⟩
  have hblk_val : ∀ p ∈ V, (blk p).val = (rk p * m) / n := by
    intro p hp
    simp [blk, hp]
  have hblk_lt_u : ∀ p ∈ V, ∀ q ∈ V, blk p < blk q → u p < u q := by
    intro p hp q hq hlt
    rw [← hrk_lt_iff p hp q hq]
    have hv : (rk p * m) / n < (rk q * m) / n := by
      simpa [Fin.lt_def, hblk_val p hp, hblk_val q hq] using hlt
    by_contra hge
    push Not at hge
    have hdiv : (rk q * m) / n ≤ (rk p * m) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right m hge)
    omega
  let blkSet : Fin m → Finset (ℝ × ℝ) := fun r => V.filter (fun p => blk p = r)
  have hblk_card : ∀ r : Fin m, (blkSet r).card ≤ n / m + 1 := by
    intro r
    by_cases hne : (blkSet r).Nonempty
    · have himg_ne : ((blkSet r).image rk).Nonempty := hne.image rk
      let k0 : ℕ := ((blkSet r).image rk).min' himg_ne
      have hk0_mem : k0 ∈ (blkSet r).image rk := min'_mem _ himg_ne
      obtain ⟨p0, hp0, hrk0⟩ := mem_image.1 hk0_mem
      have hp0V : p0 ∈ V := (mem_filter.1 hp0).1
      have hp0b : (rk p0 * m) / n = r.val := by
        rw [← hblk_val p0 hp0V, (mem_filter.1 hp0).2]
      have hsub : (blkSet r).image rk ⊆ Finset.Icc k0 (k0 + n / m) := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
        have hpV : p ∈ V := (mem_filter.1 hp).1
        have hpb : (rk p * m) / n = r.val := by
          rw [← hblk_val p hpV, (mem_filter.1 hp).2]
        have hle : k0 ≤ rk p := min'_le _ _ hk
        have hlo : r.val * n ≤ k0 * m := by
          rw [← hrk0]
          have := Nat.div_mul_le_self (rk p0 * m) n
          rw [hp0b] at this
          exact this
        have hhi : rk p * m < (r.val + 1) * n := by
          have := Nat.lt_mul_div_succ (rk p * m) hn_pos
          rw [hpb] at this
          linarith
        have hdiff : (rk p - k0) * m < n := by
          have h1 : rk p * m - k0 * m < n := by
            have : (r.val + 1) * n = r.val * n + n := by ring
            omega
          rwa [Nat.sub_mul]
        have hquot : rk p - k0 ≤ n / m := by
          have hlt' : rk p - k0 < n / m + 1 := by
            by_contra hge
            push Not at hge
            have hmul : (n / m + 1) * m ≤ (rk p - k0) * m := Nat.mul_le_mul_right m hge
            have hlt2 : n < (n / m + 1) * m := by
              have := Nat.lt_mul_div_succ n hm_pos
              linarith
            omega
          omega
        exact mem_Icc.2 ⟨hle, by omega⟩
      have hinj_r : Set.InjOn rk (blkSet r : Set (ℝ × ℝ)) :=
        hrk_inj.mono (coe_subset.2 (filter_subset _ V))
      calc
        (blkSet r).card = ((blkSet r).image rk).card := (card_image_of_injOn hinj_r).symm
        _ ≤ (Finset.Icc k0 (k0 + n / m)).card := card_le_card hsub
        _ = n / m + 1 := by rw [Nat.card_Icc, Nat.add_assoc]; exact Nat.add_sub_cancel_left k0 (n / m + 1)
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]
      exact Nat.zero_le _
  let pairs : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := (V ×ˢ V).filter (fun z => z.1 ≠ z.2 ∧ blk z.1 = blk z.2)
  have hpairs_le : pairs.card ≤ m * (n / m + 1) ^ 2 := by
    have hsub : pairs ⊆ univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r) := by
      intro z hz
      have hzf := mem_filter.1 hz
      have hzp := mem_product.1 hzf.1
      refine mem_biUnion.2 ⟨blk z.1, mem_univ _, mem_product.2 ⟨?_, ?_⟩⟩
      · exact mem_filter.2 ⟨hzp.1, rfl⟩
      · exact mem_filter.2 ⟨hzp.2, hzf.2.2.symm⟩
    calc
      pairs.card ≤ (univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r)).card :=
        card_le_card hsub
      _ ≤ ∑ r : Fin m, (blkSet r ×ˢ blkSet r).card := card_biUnion_le
      _ = ∑ r : Fin m, (blkSet r).card * (blkSet r).card := by
        refine sum_congr rfl fun r _ => card_product _ _
      _ ≤ ∑ _r : Fin m, (n / m + 1) ^ 2 := by
        refine sum_le_sum fun r _ => ?_
        rw [sq]
        exact Nat.mul_le_mul (hblk_card r) (hblk_card r)
      _ = m * (n / m + 1) ^ 2 := by simp
  let φ : (ℝ × ℝ) → Finset (Fin m) := fun L => (V.filter (I L)).image blk
  let good : Finset (ℝ × ℝ) := A.filter (fun L => (φ L).card = 4)
  let bad : Finset (ℝ × ℝ) := A.filter (fun L => (φ L).card ≠ 4)
  have hbad_exists : ∀ L ∈ bad, ∃ z ∈ pairs, I L z.1 ∧ I L z.2 := by
    intro L hL
    have hLf := mem_filter.1 hL
    have hLA : L ∈ A := hLf.1
    have hne4 : ((V.filter (I L)).image blk).card ≠ 4 := hLf.2
    have hnotinj : ¬ Set.InjOn blk (V.filter (I L) : Set (ℝ × ℝ)) := by
      intro hinj
      apply hne4
      rw [card_image_of_injOn hinj, h4 L hLA]
    unfold Set.InjOn at hnotinj
    push Not at hnotinj
    obtain ⟨p, hp, q, hq, hblk_eq, hpq⟩ := hnotinj
    have hpf := mem_filter.1 (mem_coe.1 hp)
    have hqf := mem_filter.1 (mem_coe.1 hq)
    exact ⟨(p, q), mem_filter.2 ⟨mem_product.2 ⟨hpf.1, hqf.1⟩, hpq, hblk_eq⟩,
      hpf.2, hqf.2⟩
  have hbad_le_pairs : bad.card ≤ pairs.card := by
    obtain ⟨p_def, _⟩ := card_pos.1 hn_pos
    let wit : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun L =>
      if h : L ∈ bad then Classical.choose (hbad_exists L h) else (p_def, p_def)
    have hwit_maps : ∀ L ∈ bad, wit L ∈ pairs := by
      intro L hL
      simp only [wit, dif_pos hL]
      exact (Classical.choose_spec (hbad_exists L hL)).1
    have hwit_inj : Set.InjOn wit (bad : Set (ℝ × ℝ)) := by
      intro L hL M hM heq
      have hLb : L ∈ bad := mem_coe.1 hL
      have hMb : M ∈ bad := mem_coe.1 hM
      have hLA : L ∈ A := (mem_filter.1 hLb).1
      have hMA : M ∈ A := (mem_filter.1 hMb).1
      have hspecL := Classical.choose_spec (hbad_exists L hLb)
      have hspecM := Classical.choose_spec (hbad_exists M hMb)
      have heq' : Classical.choose (hbad_exists L hLb) = Classical.choose (hbad_exists M hMb) := by
        simpa [wit, dif_pos hLb, dif_pos hMb] using heq
      set z := Classical.choose (hbad_exists L hLb)
      have hz_mem : z ∈ pairs := hspecL.1
      have hzf := mem_filter.1 hz_mem
      have hzp := mem_product.1 hzf.1
      have hIM : I M z.1 ∧ I M z.2 := heq' ▸ hspecM.2
      exact hlin z.1 hzp.1 z.2 hzp.2 hzf.2.1 L hLA M hMA hspecL.2.1 hspecL.2.2 hIM.1 hIM.2
    exact card_le_card_of_injOn wit hwit_maps hwit_inj
  have hbad_real : (bad.card : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
    have h1 : (bad.card : ℝ) ≤ (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 := by
      have hnat : bad.card ≤ m * (n / m + 1) ^ 2 := hbad_le_pairs.trans hpairs_le
      exact_mod_cast hnat
    have hdiv_le : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_real_pos]
      exact_mod_cast Nat.div_mul_le_self n m
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (4 * (m : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hN
    have hsum_le : ((n / m : ℕ) + 1 : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by
      have : (n : ℝ) / (4 * (m : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by ring
      linarith
    have hsq_le : ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((n / m : ℕ) + 1 : ℝ) := by positivity
      have hsq := pow_le_pow_left₀ hnn hsum_le 2
      have hring : ((5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ))) ^ 2 =
          (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by ring
      linarith
    have h2 : (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le hm_real_pos.le
      have hsimp : (m : ℝ) * ((25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2) =
          (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by
        field_simp [hm_real_pos.ne']
      have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (m : ℝ) := by positivity
      have : (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
        have : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) = (2 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by ring
        nlinarith
      linarith
    have h3 : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hm_real_pos]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact h1.trans (h2.trans h3)
  have hgood_real : (δ / 2) * (n : ℝ) ^ 2 ≤ (good.card : ℝ) := by
    have hsplit : good.card + bad.card = A.card := card_filter_add_card_filter_not _
    have hsplitR : (good.card : ℝ) + (bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hex_S : ∃ S ∈ (univ : Finset (Fin m)).powerset,
      ε * (n : ℝ) ^ 2 ≤ ((good.filter (fun L => φ L = S)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ S ∈ (univ : Finset (Fin m)).powerset,
        (good.filter (fun L => φ L = S)).card = good.card :=
      sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
        rw [filter_true_of_mem]
        intro L _
        exact mem_powerset.2 (subset_univ _))
    have hsumR : ∑ S ∈ (univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) = (good.card : ℝ) := by
      exact_mod_cast hsum_eq
    have hneP : ((univ : Finset (Fin m)).powerset).Nonempty :=
      ⟨∅, mem_powerset.2 (empty_subset _)⟩
    have hlt : ∑ S ∈ (univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) <
        ∑ _S ∈ (univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 :=
      sum_lt_sum_of_nonempty hneP hall
    have hcardP : ((univ : Finset (Fin m)).powerset.card : ℝ) = (2 : ℝ) ^ m := by
      rw [card_powerset, card_univ, Fintype.card_fin]
      push_cast; rfl
    have hrhs : ∑ _S ∈ (univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 =
        (δ / 2) * (n : ℝ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, hcardP]
      dsimp only [ε]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    linarith
  obtain ⟨S, _, hS_card_ge⟩ := hex_S
  have hfib_pos : 0 < (good.filter (fun L => φ L = S)).card := by
    have hposR : (0 : ℝ) < ((good.filter (fun L => φ L = S)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hS_card_ge
    exact_mod_cast hposR
  obtain ⟨L0, hL0⟩ := card_pos.1 hfib_pos
  have hL0f := mem_filter.1 hL0
  have hS_card4 : S.card = 4 := by
    rw [← hL0f.2]
    exact (mem_filter.1 hL0f.1).2
  let r : Fin 4 ↪o Fin m := S.orderEmbOfFin hS_card4
  have hr_mem : ∀ i : Fin 4, r i ∈ S := fun i => orderEmbOfFin_mem S hS_card4 i
  refine ⟨fun i => blkSet (r i),fun _ => filter_subset ..,?_,?_⟩
  · intro i j hij p hp q hq
    apply hblk_lt_u _ (mem_filter.1 hp).1 _ (mem_filter.1 hq).1
    rw [(mem_filter.1 hp).2,(mem_filter.1 hq).2]
    exact r.strictMono hij
  · have pos : ε/2*(n:ℝ)^2 < ε*(n:ℝ)^2 := by nlinarith [mul_pos hε_pos (sq_pos_of_pos hn_real_pos)]
    apply (pos.trans_le hS_card_ge).trans_le
    apply Nat.cast_le.2
    apply card_le_card
    intro l hl
    obtain ⟨hg,he⟩ := mem_filter.1 hl
    refine mem_filter.2 ⟨(mem_filter.1 hg).1,?_⟩
    intro i
    have hi : r i ∈ φ l := he.symm ▸ hr_mem i
    obtain ⟨p,hp,hb⟩ := mem_image.1 hi
    exact ⟨p,mem_filter.2 ⟨(mem_filter.1 hp).1,hb⟩,(mem_filter.1 hp).2⟩
