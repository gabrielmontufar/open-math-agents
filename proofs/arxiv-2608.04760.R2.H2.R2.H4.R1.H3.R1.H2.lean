import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1

/-!
The size-nine branch is separated by equalities of pair sums. In the
non-proportional cases, twenty pairs certify the lower bound. In the
proportional cases, the common adjacent gap divides all nine entries
and the diameter is too small after normalization.

Source: https://arxiv.org/abs/2608.04760
-/
-- Credit: @gabrielmontufar

open OMA.S_arxiv_2608_04760

/-- Verify a list of twenty sum indices. Monotonicity covers comparable
index pairs; the certificate supplies the disagreements among crossing pairs. -/
set_option maxHeartbeats 650000 in
private theorem twenty_sums {a : ℕ → ℕ} (ha : StrictMonoOn a (Set.Iio 9))
    (w : List (ℕ × ℕ)) (cross : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hsize : w.length = 20)
    (hrange : w.all (fun p => decide (p.1 < p.2 ∧ p.2 < 9)) = true)
    (hlex : w.Pairwise (fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))
    (hcross : (w.flatMap fun p => (w.filter fun q => decide (p.1 < q.1 ∧ q.2 < p.2)).map
      (fun q => (p, q))) = cross)
    (hneq : ∀ e ∈ cross, a e.1.1 + a e.1.2 ≠ a e.2.1 + a e.2.2) :
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  let f : ℕ × ℕ → ℕ := fun p => a p.1 + a p.2
  have good (p : ℕ × ℕ) (hp : p ∈ w) : p.1 < p.2 ∧ p.2 < 9 :=
    of_decide_eq_true ((List.all_eq_true.mp hrange) p hp)
  have le9 (p : ℕ × ℕ) (hp : p ∈ w) : p.1 < 9 ∧ p.2 < 9 :=
    ⟨lt_trans (good p hp).1 (good p hp).2, (good p hp).2⟩
  have sep : w.Pairwise (fun p q => f p ≠ f q) := by
    apply hlex.imp_of_mem
    intro p q hp hq hlo
    have hp1 := Set.mem_Iio.mpr (le9 p hp).1
    have hp2 := Set.mem_Iio.mpr (le9 p hp).2
    have hq1 := Set.mem_Iio.mpr (le9 q hq).1
    have hq2 := Set.mem_Iio.mpr (le9 q hq).2
    rcases hlo with h | ⟨h, h'⟩
    · by_cases he : p.2 ≤ q.2
      · exact (Nat.add_lt_add_of_lt_of_le (ha hp1 hq1 h) (ha.monotoneOn hp2 hq2 he)).ne
      · have hi : (p, q) ∈ cross := by
          rw [← hcross]
          exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q,
            List.mem_filter.mpr ⟨hq, decide_eq_true ⟨h, Nat.lt_of_not_le he⟩⟩, rfl⟩⟩
        exact hneq _ hi
    · have hsame : a p.1 = a q.1 := congrArg a h
      exact (Nat.add_lt_add_of_le_of_lt hsame.le (ha hp2 hq2 h')).ne
  have hnodup : (w.map f).Nodup := List.pairwise_map.mpr sep
  have hcards : (w.map f).toFinset.card = 20 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hsize]
  have hsub : (w.map f).toFinset ⊆ restrictedSumset ((Finset.range 9).image a) := by
    intro z hz
    have hz' : z ∈ w.map f := List.mem_toFinset.mp hz
    obtain ⟨p, hp, hpz⟩ := List.mem_map.mp hz'
    rw [← hpz]
    unfold restrictedSumset
    refine Finset.mem_image.mpr ⟨(a p.1, a p.2), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (le9 p hp).1, rfl⟩
    · exact Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr (le9 p hp).2, rfl⟩
    · exact (ha (Set.mem_Iio.mpr (le9 p hp).1) (Set.mem_Iio.mpr (le9 p hp).2) (good p hp).1).ne
  simpa only [hcards] using Finset.card_le_card hsub

/-- A common scale for the nine entries would contradict the two
normalization conditions if it bounds the diameter by fifteen times itself. -/
private theorem impossible_scale {a : ℕ → ℕ} {d : ℕ}
    (hgcd : (Finset.range 9).gcd a = 1) (hbig : 16 ≤ a 8)
    (hdiv : ∀ i : Fin 9, d ∣ a i.val) (hspan : a 8 ≤ 15 * d) : False := by
  have hd : d ∣ (Finset.range 9).gcd a :=
    Finset.dvd_gcd (fun i hi => hdiv ⟨i, Finset.mem_range.mp hi⟩)
  rw [hgcd] at hd
  have hd1 : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hd
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1.H2 := by
  intro a ha hzero hgcd hbig h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hstep0 : a 0 < a 1 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep1 : a 1 < a 2 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep2 : a 2 < a 3 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep3 : a 3 < a 4 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep4 : a 4 < a 5 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep5 : a 5 < a 6 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep6 : a 6 < a 7 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep7 : a 7 < a 8 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  by_cases hb0 : a 3 + a 8 = a 4 + a 7
  · by_cases hb1 : a 4 + a 8 = a 5 + a 7
    · by_cases hb2 : a 5 + a 8 = a 6 + a 7
      · by_cases hb3 : a 0 + a 4 = a 1 + a 2
        · by_cases hb4 : a 1 + a 6 = a 2 + a 4
          · by_cases hb5 : a 1 + a 8 = a 2 + a 6
            · exfalso
              apply impossible_scale (d := a 3 - a 2) hgcd hbig
              · intro i
                fin_cases i
                · refine ⟨0, ?_⟩
                  change a 0 = (a 3 - a 2) * 0
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb5
                  omega
                · refine ⟨2, ?_⟩
                  change a 1 = (a 3 - a 2) * 2
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb5
                  omega
                · refine ⟨4, ?_⟩
                  change a 2 = (a 3 - a 2) * 4
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                  omega
                · refine ⟨5, ?_⟩
                  change a 3 = (a 3 - a 2) * 5
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                  omega
                · refine ⟨6, ?_⟩
                  change a 4 = (a 3 - a 2) * 6
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                  omega
                · refine ⟨7, ?_⟩
                  change a 5 = (a 3 - a 2) * 7
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                  omega
                · refine ⟨8, ?_⟩
                  change a 6 = (a 3 - a 2) * 8
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                  omega
                · refine ⟨9, ?_⟩
                  change a 7 = (a 3 - a 2) * 9
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8
                  omega
                · refine ⟨10, ?_⟩
                  change a 8 = (a 3 - a 2) * 10
                  clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8
                  omega
              · change a 8 ≤ 15 * (a 3 - a 2)
                clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8
                omega
            · by_cases hb6 : a 1 + a 8 = a 4 + a 6
              · exfalso
                apply impossible_scale (d := a 3 - a 2) hgcd hbig
                · intro i
                  fin_cases i
                  · refine ⟨0, ?_⟩
                    change a 0 = (a 3 - a 2) * 0
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb5 hb6
                    omega
                  · refine ⟨2, ?_⟩
                    change a 1 = (a 3 - a 2) * 2
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb5 hb6
                    omega
                  · refine ⟨4, ?_⟩
                    change a 2 = (a 3 - a 2) * 4
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5 hb6
                    omega
                  · refine ⟨5, ?_⟩
                    change a 3 = (a 3 - a 2) * 5
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5 hb6
                    omega
                  · refine ⟨6, ?_⟩
                    change a 4 = (a 3 - a 2) * 6
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5 hb6
                    omega
                  · refine ⟨7, ?_⟩
                    change a 5 = (a 3 - a 2) * 7
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5 hb6
                    omega
                  · refine ⟨8, ?_⟩
                    change a 6 = (a 3 - a 2) * 8
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5 hb6
                    omega
                  · refine ⟨11, ?_⟩
                    change a 7 = (a 3 - a 2) * 11
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                    omega
                  · refine ⟨12, ?_⟩
                    change a 8 = (a 3 - a 2) * 12
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                    omega
                · change a 8 ≤ 15 * (a 3 - a 2)
                  clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5
                  omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (1, 8),
                  (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 6), (1, 5)), ((0, 6), (2, 5)), ((1, 6), (2, 5)), ((1, 8), (2, 5)),
                  ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 6)), ((1, 8), (4, 6)),
                  ((2, 7), (3, 6)), ((2, 7), (4, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 6)),
                  ((3, 8), (4, 6))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 6 ≠ a 1 + a 5
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb5 hb6
                  omega
                · change a 0 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5 hb6
                  omega
                · change a 1 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb5 hb6
                  omega
                · change a 1 + a 8 ≠ a 2 + a 5
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb2 hb3 hb5 hb6
                  omega
                · change a 1 + a 8 ≠ a 2 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb6
                  omega
                · change a 1 + a 8 ≠ a 2 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb2 hb3 hb4 hb5 hb6
                  omega
                · change a 1 + a 8 ≠ a 3 + a 6
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb5 hb6
                  omega
                · change a 1 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb5
                  omega
                · change a 2 + a 7 ≠ a 3 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb2 hb3 hb6
                  omega
                · change a 2 + a 7 ≠ a 4 + a 6
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb4 hb5 hb6
                  omega
                · change a 2 + a 8 ≠ a 3 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb3 hb4 hb5 hb6
                  omega
                · change a 2 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2 hb3 hb6
                  omega
                · change a 3 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2 hb3 hb4 hb5 hb6
                  omega
          · by_cases hb7 : a 1 + a 6 = a 2 + a 3
            · by_cases hb8 : a 2 + a 8 = a 4 + a 6
              · exfalso
                apply impossible_scale (d := a 3 - a 2) hgcd hbig
                · intro i
                  fin_cases i
                  · refine ⟨0, ?_⟩
                    change a 0 = (a 3 - a 2) * 0
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb8
                    omega
                  · refine ⟨2, ?_⟩
                    change a 1 = (a 3 - a 2) * 2
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb7 hb8
                    omega
                  · refine ⟨5, ?_⟩
                    change a 2 = (a 3 - a 2) * 5
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb8
                    omega
                  · refine ⟨6, ?_⟩
                    change a 3 = (a 3 - a 2) * 6
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb8
                    omega
                  · refine ⟨7, ?_⟩
                    change a 4 = (a 3 - a 2) * 7
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb8
                    omega
                  · refine ⟨8, ?_⟩
                    change a 5 = (a 3 - a 2) * 8
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb8
                    omega
                  · refine ⟨9, ?_⟩
                    change a 6 = (a 3 - a 2) * 9
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb8
                    omega
                  · refine ⟨10, ?_⟩
                    change a 7 = (a 3 - a 2) * 10
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4
                    omega
                  · refine ⟨11, ?_⟩
                    change a 8 = (a 3 - a 2) * 11
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4
                    omega
                · change a 8 ≤ 15 * (a 3 - a 2)
                  clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4
                  omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 4),
                  (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 4)), ((0, 6), (2, 5)),
                  ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 7), (3, 6)),
                  ((2, 7), (4, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb2 hb4 hb8
                  omega
                · change a 0 + a 6 ≠ a 1 + a 5
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb8
                  omega
                · change a 0 + a 6 ≠ a 2 + a 4
                  clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb8
                  omega
                · change a 0 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb4 hb8
                  omega
                · change a 1 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb2 hb4 hb8
                  omega
                · change a 1 + a 6 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb7 hb8
                  omega
                · change a 1 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb4 hb8
                  omega
                · change a 2 + a 7 ≠ a 3 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2 hb3 hb4 hb7
                  omega
                · change a 2 + a 7 ≠ a 4 + a 6
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb4 hb7 hb8
                  omega
                · change a 2 + a 8 ≠ a 3 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb3 hb4 hb7 hb8
                  omega
                · change a 2 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7
                  omega
                · change a 3 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2 hb3 hb4 hb7 hb8
                  omega
            · by_cases hb9 : a 2 + a 8 = a 4 + a 6
              · by_cases hb10 : a 1 + a 8 = a 2 + a 4
                · exfalso
                  apply impossible_scale (d := a 3 - a 2) hgcd hbig
                  · intro i
                    fin_cases i
                    · refine ⟨0, ?_⟩
                      change a 0 = (a 3 - a 2) * 0
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9 hb10
                      omega
                    · refine ⟨2, ?_⟩
                      change a 1 = (a 3 - a 2) * 2
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb7 hb9 hb10
                      omega
                    · refine ⟨6, ?_⟩
                      change a 2 = (a 3 - a 2) * 6
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                      omega
                    · refine ⟨7, ?_⟩
                      change a 3 = (a 3 - a 2) * 7
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                      omega
                    · refine ⟨8, ?_⟩
                      change a 4 = (a 3 - a 2) * 8
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                      omega
                    · refine ⟨9, ?_⟩
                      change a 5 = (a 3 - a 2) * 9
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                      omega
                    · refine ⟨10, ?_⟩
                      change a 6 = (a 3 - a 2) * 10
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                      omega
                    · refine ⟨11, ?_⟩
                      change a 7 = (a 3 - a 2) * 11
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                      omega
                    · refine ⟨12, ?_⟩
                      change a 8 = (a 3 - a 2) * 12
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                      omega
                  · change a 8 ≤ 15 * (a 3 - a 2)
                    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7
                    omega
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1,
                    7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8),
                    (5, 8), (6, 8), (7, 8)]
                    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (2,
                    4)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 8), (1, 7)), ((0, 8),
                    (2, 4)), ((0, 8), (2, 5)), ((0, 8), (2, 6)), ((0, 8), (2, 7)), ((1,
                    7), (2, 4)), ((1, 7), (2, 5)), ((1, 7), (2, 6)), ((1, 8), (2, 4)),
                    ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 5 ≠ a 2 + a 4
                    clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7 hb9 hb10
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2 hb4 hb7 hb9 hb10
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb7 hb9 hb10
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb4 hb7 hb10
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb4 hb7 hb10
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb4 hb7 hb10
                    omega
                  · change a 0 + a 8 ≠ a 1 + a 7
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9 hb10
                    omega
                  · change a 0 + a 8 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb7 hb10
                    omega
                  · change a 0 + a 8 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb4 hb7 hb10
                    omega
                  · change a 0 + a 8 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb4 hb7 hb10
                    omega
                  · change a 0 + a 8 ≠ a 2 + a 7
                    clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb7 hb9 hb10
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb3 hb4 hb10
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb7 hb10
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 hb1 hb3 hb4 hb7 hb10
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb3 hb4 hb10
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2 hb3 hb7 hb10
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9 hb10
                    omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 3),
                  (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 6), (1, 5)),
                  ((0, 6), (2, 3)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((1, 5), (2, 3)),
                  ((1, 5), (2, 4)), ((1, 6), (2, 3)), ((1, 6), (2, 4)), ((1, 6), (2, 5)),
                  ((2, 7), (4, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 4 ≠ a 2 + a 3
                  clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb7 hb9
                  omega
                · change a 0 + a 5 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb4 hb7 hb9
                  omega
                · change a 0 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb4 hb7 hb9
                  omega
                · change a 0 + a 6 ≠ a 1 + a 5
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9
                  omega
                · change a 0 + a 6 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 hb2 hb4 hb7 hb9
                  omega
                · change a 0 + a 6 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2 hb4 hb7 hb9
                  omega
                · change a 0 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb4 hb7 hb9
                  omega
                · change a 1 + a 5 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb3 hb7 hb9
                  omega
                · change a 1 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb2 hb3 hb4 hb7 hb9
                  omega
                · change a 1 + a 6 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb9
                  omega
                · change a 1 + a 6 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb7 hb9
                  omega
                · change a 1 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb3 hb4 hb7 hb9
                  omega
                · change a 2 + a 7 ≠ a 4 + a 6
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb4 hb7 hb9
                  omega
                · change a 2 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7
                  omega
                · change a 3 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2 hb3 hb4 hb7 hb9
                  omega
        · by_cases hb11 : a 1 + a 6 = a 2 + a 4
          · by_cases hb12 : a 0 + a 5 = a 1 + a 2
            · by_cases hb13 : a 2 + a 7 = a 3 + a 6
              · exfalso
                apply impossible_scale (d := a 3 - a 2) hgcd hbig
                · intro i
                  fin_cases i
                  · refine ⟨0, ?_⟩
                    change a 0 = (a 3 - a 2) * 0
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb13
                    omega
                  · refine ⟨3, ?_⟩
                    change a 1 = (a 3 - a 2) * 3
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb13
                    omega
                  · refine ⟨5, ?_⟩
                    change a 2 = (a 3 - a 2) * 5
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                    omega
                  · refine ⟨6, ?_⟩
                    change a 3 = (a 3 - a 2) * 6
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                    omega
                  · refine ⟨7, ?_⟩
                    change a 4 = (a 3 - a 2) * 7
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                    omega
                  · refine ⟨8, ?_⟩
                    change a 5 = (a 3 - a 2) * 8
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                    omega
                  · refine ⟨9, ?_⟩
                    change a 6 = (a 3 - a 2) * 9
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                    omega
                  · refine ⟨10, ?_⟩
                    change a 7 = (a 3 - a 2) * 10
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3
                    omega
                  · refine ⟨11, ?_⟩
                    change a 8 = (a 3 - a 2) * 11
                    clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3
                    omega
                · change a 8 ≤ 15 * (a 3 - a 2)
                  clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3
                  omega
              · by_cases hb14 : a 2 + a 7 = a 4 + a 6
                · exfalso
                  apply impossible_scale (d := a 3 - a 2) hgcd hbig
                  · intro i
                    fin_cases i
                    · refine ⟨0, ?_⟩
                      change a 0 = (a 3 - a 2) * 0
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb13 hb14
                      omega
                    · refine ⟨3, ?_⟩
                      change a 1 = (a 3 - a 2) * 3
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb13 hb14
                      omega
                    · refine ⟨5, ?_⟩
                      change a 2 = (a 3 - a 2) * 5
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13 hb14
                      omega
                    · refine ⟨6, ?_⟩
                      change a 3 = (a 3 - a 2) * 6
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13 hb14
                      omega
                    · refine ⟨7, ?_⟩
                      change a 4 = (a 3 - a 2) * 7
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13 hb14
                      omega
                    · refine ⟨8, ?_⟩
                      change a 5 = (a 3 - a 2) * 8
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13 hb14
                      omega
                    · refine ⟨9, ?_⟩
                      change a 6 = (a 3 - a 2) * 9
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13 hb14
                      omega
                    · refine ⟨11, ?_⟩
                      change a 7 = (a 3 - a 2) * 11
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                      omega
                    · refine ⟨12, ?_⟩
                      change a 8 = (a 3 - a 2) * 12
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                      omega
                  · change a 8 ≤ 15 * (a 3 - a 2)
                    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13
                    omega
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1,
                    6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 8),
                    (5, 8), (6, 8), (7, 8)]
                    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2,
                    5)), ((1, 6), (2, 5)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8),
                    (2, 7)), ((1, 8), (4, 6)), ((2, 7), (4, 6)), ((2, 8), (4, 6)), ((3,
                    8), (4, 6))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 5 ≠ a 1 + a 4
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb13 hb14
                    omega
                  · change a 0 + a 6 ≠ a 1 + a 4
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb13 hb14
                    omega
                  · change a 0 + a 6 ≠ a 1 + a 5
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb13 hb14
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13 hb14
                    omega
                  · change a 1 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb13 hb14
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb2 hb3 hb12 hb13 hb14
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb2 hb3 hb12 hb14
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb13 hb14
                    omega
                  · change a 1 + a 8 ≠ a 4 + a 6
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb1 hb3 hb13 hb14
                    omega
                  · change a 2 + a 7 ≠ a 4 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb13
                    omega
                  · change a 2 + a 8 ≠ a 4 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2 hb3 hb11 hb12 hb14
                    omega
                  · change a 3 + a 8 ≠ a 4 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2 hb3 hb11 hb12 hb13 hb14
                    omega
            · by_cases hb15 : a 0 + a 6 = a 1 + a 2
              · by_cases hb16 : a 1 + a 8 = a 2 + a 6
                · exfalso
                  apply impossible_scale (d := a 3 - a 2) hgcd hbig
                  · intro i
                    fin_cases i
                    · refine ⟨0, ?_⟩
                      change a 0 = (a 3 - a 2) * 0
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15 hb16
                      omega
                    · refine ⟨4, ?_⟩
                      change a 1 = (a 3 - a 2) * 4
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb12 hb16
                      omega
                    · refine ⟨6, ?_⟩
                      change a 2 = (a 3 - a 2) * 6
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12 hb16
                      omega
                    · refine ⟨7, ?_⟩
                      change a 3 = (a 3 - a 2) * 7
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12 hb16
                      omega
                    · refine ⟨8, ?_⟩
                      change a 4 = (a 3 - a 2) * 8
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12 hb16
                      omega
                    · refine ⟨9, ?_⟩
                      change a 5 = (a 3 - a 2) * 9
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12 hb16
                      omega
                    · refine ⟨10, ?_⟩
                      change a 6 = (a 3 - a 2) * 10
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12 hb16
                      omega
                    · refine ⟨11, ?_⟩
                      change a 7 = (a 3 - a 2) * 11
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12
                      omega
                    · refine ⟨12, ?_⟩
                      change a 8 = (a 3 - a 2) * 12
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12
                      omega
                  · change a 8 ≤ 15 * (a 3 - a 2)
                    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12
                    omega
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1,
                    5), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8),
                    (5, 8), (6, 8), (7, 8)]
                    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1,
                    3)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((1, 6),
                    (2, 5)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 4 ≠ a 1 + a 3
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15 hb16
                    omega
                  · change a 0 + a 5 ≠ a 1 + a 3
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb12 hb16
                    omega
                  · change a 0 + a 5 ≠ a 1 + a 4
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15 hb16
                    omega
                  · change a 0 + a 6 ≠ a 1 + a 3
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb12 hb16
                    omega
                  · change a 0 + a 6 ≠ a 1 + a 4
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2 hb3 hb11 hb12 hb16
                    omega
                  · change a 0 + a 6 ≠ a 1 + a 5
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15 hb16
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12 hb16
                    omega
                  · change a 1 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb12 hb16
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb2 hb3 hb12 hb15 hb16
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15 hb16
                    omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4),
                  (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)),
                  ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 2)), ((0, 6), (1, 3)),
                  ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((1, 6), (2, 5))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 3 ≠ a 1 + a 2
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
                  omega
                · change a 0 + a 4 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb11 hb12 hb15
                  omega
                · change a 0 + a 4 ≠ a 1 + a 3
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
                  omega
                · change a 0 + a 5 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb15
                  omega
                · change a 0 + a 5 ≠ a 1 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb11 hb12 hb15
                  omega
                · change a 0 + a 5 ≠ a 1 + a 4
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
                  omega
                · change a 0 + a 6 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12
                  omega
                · change a 0 + a 6 ≠ a 1 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb2 hb3 hb11 hb15
                  omega
                · change a 0 + a 6 ≠ a 1 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2 hb11 hb12 hb15
                  omega
                · change a 0 + a 6 ≠ a 1 + a 5
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
                  omega
                · change a 0 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb3 hb12 hb15
                  omega
                · change a 1 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb3 hb12 hb15
                  omega
          · by_cases hb17 : a 2 + a 8 = a 4 + a 6
            · by_cases hb18 : a 1 + a 7 = a 2 + a 4
              · by_cases hb19 : a 0 + a 5 = a 1 + a 2
                · exfalso
                  apply impossible_scale (d := a 3 - a 2) hgcd hbig
                  · intro i
                    fin_cases i
                    · refine ⟨0, ?_⟩
                      change a 0 = (a 3 - a 2) * 0
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18 hb19
                      omega
                    · refine ⟨3, ?_⟩
                      change a 1 = (a 3 - a 2) * 3
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb17 hb18
                      omega
                    · refine ⟨6, ?_⟩
                      change a 2 = (a 3 - a 2) * 6
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                      omega
                    · refine ⟨7, ?_⟩
                      change a 3 = (a 3 - a 2) * 7
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                      omega
                    · refine ⟨8, ?_⟩
                      change a 4 = (a 3 - a 2) * 8
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                      omega
                    · refine ⟨9, ?_⟩
                      change a 5 = (a 3 - a 2) * 9
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                      omega
                    · refine ⟨10, ?_⟩
                      change a 6 = (a 3 - a 2) * 10
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                      omega
                    · refine ⟨11, ?_⟩
                      change a 7 = (a 3 - a 2) * 11
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                      omega
                    · refine ⟨12, ?_⟩
                      change a 8 = (a 3 - a 2) * 12
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                      omega
                  · change a 8 ≤ 15 * (a 3 - a 2)
                    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11
                    omega
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1,
                    5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8),
                    (5, 8), (6, 8), (7, 8)]
                    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1,
                    2)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 7), (2, 6)), ((1, 8),
                    (2, 6)), ((1, 8), (2, 7))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 3 ≠ a 1 + a 2
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18 hb19
                    omega
                  · change a 0 + a 4 ≠ a 1 + a 2
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb11 hb17 hb18 hb19
                    omega
                  · change a 0 + a 4 ≠ a 1 + a 3
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18 hb19
                    omega
                  · change a 0 + a 5 ≠ a 1 + a 2
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18
                    omega
                  · change a 0 + a 5 ≠ a 1 + a 3
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb11 hb17 hb18 hb19
                    omega
                  · change a 0 + a 5 ≠ a 1 + a 4
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18 hb19
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb11 hb19
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2 hb3 hb11 hb19
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18 hb19
                    omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
                  (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)),
                  ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((1, 7), (2, 4)), ((1, 7), (2, 5)),
                  ((1, 7), (2, 6))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 3 ≠ a 1 + a 2
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18
                  omega
                · change a 0 + a 4 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb11 hb17 hb18
                  omega
                · change a 0 + a 4 ≠ a 1 + a 3
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18
                  omega
                · change a 1 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb2 hb3 hb11 hb17 hb18
                  omega
                · change a 1 + a 6 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb17 hb18
                  omega
                · change a 1 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb3 hb11 hb17 hb18
                  omega
                · change a 1 + a 7 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17
                  omega
                · change a 1 + a 7 ≠ a 2 + a 5
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb18
                  omega
                · change a 1 + a 7 ≠ a 2 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 hb1 hb3 hb11 hb18
                  omega
            · refine twenty_sums ha
                [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
                (2, 4), (2, 5), (2, 6), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8),
                (6, 8), (7, 8)]
                [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)),
                ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 6)),
                ((3, 8), (4, 6))]
                (by decide) (by decide) (by decide) (by decide) ?_
              intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · change a 0 + a 3 ≠ a 1 + a 2
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17
                omega
              · change a 0 + a 4 ≠ a 1 + a 2
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb11 hb17
                omega
              · change a 0 + a 4 ≠ a 1 + a 3
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17
                omega
              · change a 1 + a 5 ≠ a 2 + a 4
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb2 hb3 hb11 hb17
                omega
              · change a 1 + a 6 ≠ a 2 + a 4
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb17
                omega
              · change a 1 + a 6 ≠ a 2 + a 5
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb3 hb11 hb17
                omega
              · change a 2 + a 8 ≠ a 3 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb3 hb11 hb17
                omega
              · change a 2 + a 8 ≠ a 4 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2 hb3 hb11
                omega
              · change a 3 + a 8 ≠ a 4 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2 hb3 hb11 hb17
                omega
      · refine twenty_sums ha
          [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6),
          (3, 4), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
          [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2,
          6), (4, 5)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (6,
          7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
          (by decide) (by decide) (by decide) (by decide) ?_
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · change a 0 + a 3 ≠ a 1 + a 2
          clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb2
          omega
        · change a 1 + a 4 ≠ a 2 + a 3
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb1 hb2
          omega
        · change a 2 + a 5 ≠ a 3 + a 4
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0
          omega
        · change a 2 + a 6 ≠ a 3 + a 4
          clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb2
          omega
        · change a 2 + a 6 ≠ a 4 + a 5
          clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb2
          omega
        · change a 3 + a 6 ≠ a 4 + a 5
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1
          omega
        · change a 3 + a 8 ≠ a 4 + a 5
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2
          omega
        · change a 3 + a 8 ≠ a 4 + a 6
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb2
          omega
        · change a 3 + a 8 ≠ a 6 + a 7
          clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb2
          omega
        · change a 4 + a 8 ≠ a 6 + a 7
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb2
          omega
        · change a 5 + a 8 ≠ a 6 + a 7
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1
          omega
    · by_cases hb20 : a 2 + a 8 = a 4 + a 6
      · by_cases hb21 : a 2 + a 8 = a 3 + a 7
        · by_cases hb22 : a 4 + a 8 = a 5 + a 6
          · by_cases hb23 : a 1 + a 5 = a 2 + a 4
            · refine twenty_sums ha
                [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
                (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 8), (4, 8), (5, 7), (5, 8),
                (6, 8), (7, 8)]
                [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)),
                ((1, 4), (2, 3)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((1, 7), (2, 3)),
                ((1, 8), (2, 3)), ((1, 8), (2, 7)), ((1, 8), (5, 7)), ((2, 8), (5, 7)),
                ((3, 8), (5, 7)), ((4, 8), (5, 7))]
                (by decide) (by decide) (by decide) (by decide) ?_
              intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · change a 0 + a 3 ≠ a 1 + a 2
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
                omega
              · change a 0 + a 4 ≠ a 1 + a 2
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb1 hb21 hb23
                omega
              · change a 0 + a 4 ≠ a 1 + a 3
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
                omega
              · change a 0 + a 4 ≠ a 2 + a 3
                clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1
                omega
              · change a 1 + a 4 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
                omega
              · change a 1 + a 5 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1
                omega
              · change a 1 + a 6 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb21
                omega
              · change a 1 + a 7 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1
                omega
              · change a 1 + a 8 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb21
                omega
              · change a 1 + a 8 ≠ a 2 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb20 hb21 hb22 hb23
                omega
              · change a 1 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1
                omega
              · change a 2 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1
                omega
              · change a 3 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb22
                omega
              · change a 4 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb21 hb22 hb23
                omega
            · refine twenty_sums ha
                [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4),
                (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 8), (4, 8), (5, 7), (5, 8),
                (6, 8), (7, 8)]
                [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)),
                ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 7), (3, 4)),
                ((2, 8), (3, 4)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
                (by decide) (by decide) (by decide) (by decide) ?_
              intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · change a 0 + a 3 ≠ a 1 + a 2
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
                omega
              · change a 0 + a 4 ≠ a 1 + a 2
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb1 hb21 hb23
                omega
              · change a 0 + a 4 ≠ a 1 + a 3
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
                omega
              · change a 1 + a 5 ≠ a 2 + a 4
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb22
                omega
              · change a 1 + a 5 ≠ a 3 + a 4
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb1 hb21 hb23
                omega
              · change a 2 + a 5 ≠ a 3 + a 4
                clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb23
                omega
              · change a 2 + a 6 ≠ a 3 + a 4
                clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb23
                omega
              · change a 2 + a 7 ≠ a 3 + a 4
                clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb23
                omega
              · change a 2 + a 8 ≠ a 3 + a 4
                clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb23
                omega
              · change a 2 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb23
                omega
              · change a 3 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb23
                omega
              · change a 4 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb21 hb22 hb23
                omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2,
              6), (2, 7), (2, 8), (3, 4), (3, 8), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8),
              (7, 8)]
              [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)),
              ((2, 7), (3, 4)), ((2, 7), (5, 6)), ((2, 8), (3, 4)), ((2, 8), (5, 6)), ((2,
              8), (5, 7)), ((3, 8), (5, 6)), ((3, 8), (5, 7)), ((4, 8), (5, 6)), ((4, 8),
              (5, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 3 ≠ a 1 + a 2
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb22
              omega
            · change a 1 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb1 hb20 hb21 hb22
              omega
            · change a 2 + a 5 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb22
              omega
            · change a 2 + a 6 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb20 hb21 hb22
              omega
            · change a 2 + a 7 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb20 hb21 hb22
              omega
            · change a 2 + a 7 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb22
              omega
            · change a 2 + a 8 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb22
              omega
            · change a 2 + a 8 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb21 hb22
              omega
            · change a 2 + a 8 ≠ a 5 + a 7
              clear hzero hbig hstep0 hstep1 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb22
              omega
            · change a 3 + a 8 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb22
              omega
            · change a 3 + a 8 ≠ a 5 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb22
              omega
            · change a 4 + a 8 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21
              omega
            · change a 4 + a 8 ≠ a 5 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb21 hb22
              omega
        · by_cases hb24 : a 4 + a 8 = a 6 + a 7
          · by_cases hb25 : a 3 + a 8 = a 5 + a 6
            · by_cases hb26 : a 1 + a 7 = a 2 + a 6
              · by_cases hb27 : a 0 + a 4 = a 1 + a 2
                · exfalso
                  apply impossible_scale (d := a 3 - a 2) hgcd hbig
                  · intro i
                    fin_cases i
                    · refine ⟨0, ?_⟩
                      change a 0 = (a 3 - a 2) * 0
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26 hb27
                      omega
                    · refine ⟨3, ?_⟩
                      change a 1 = (a 3 - a 2) * 3
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21 hb26
                      omega
                    · refine ⟨4, ?_⟩
                      change a 2 = (a 3 - a 2) * 4
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                      omega
                    · refine ⟨5, ?_⟩
                      change a 3 = (a 3 - a 2) * 5
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                      omega
                    · refine ⟨7, ?_⟩
                      change a 4 = (a 3 - a 2) * 7
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                      omega
                    · refine ⟨8, ?_⟩
                      change a 5 = (a 3 - a 2) * 8
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                      omega
                    · refine ⟨9, ?_⟩
                      change a 6 = (a 3 - a 2) * 9
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                      omega
                    · refine ⟨10, ?_⟩
                      change a 7 = (a 3 - a 2) * 10
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                      omega
                    · refine ⟨12, ?_⟩
                      change a 8 = (a 3 - a 2) * 12
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                      omega
                  · change a 8 ≤ 15 * (a 3 - a 2)
                    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21
                    omega
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1,
                    6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 8), (4, 8), (5, 7),
                    (5, 8), (6, 8), (7, 8)]
                    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2,
                    3)), ((1, 4), (2, 3)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((1, 7),
                    (2, 3)), ((1, 8), (2, 3)), ((1, 8), (2, 7)), ((1, 8), (5, 7)), ((2,
                    8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 3 ≠ a 1 + a 2
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26 hb27
                    omega
                  · change a 0 + a 4 ≠ a 1 + a 2
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26
                    omega
                  · change a 0 + a 4 ≠ a 1 + a 3
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26 hb27
                    omega
                  · change a 0 + a 4 ≠ a 2 + a 3
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb27
                    omega
                  · change a 1 + a 4 ≠ a 2 + a 3
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26 hb27
                    omega
                  · change a 1 + a 5 ≠ a 2 + a 3
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21 hb27
                    omega
                  · change a 1 + a 6 ≠ a 2 + a 3
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21 hb27
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 3
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21 hb27
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 3
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21 hb27
                    omega
                  · change a 1 + a 8 ≠ a 2 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26 hb27
                    omega
                  · change a 1 + a 8 ≠ a 5 + a 7
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb21 hb24 hb27
                    omega
                  · change a 2 + a 8 ≠ a 5 + a 7
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb21 hb24 hb27
                    omega
                  · change a 3 + a 8 ≠ a 5 + a 7
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24 hb27
                    omega
                  · change a 4 + a 8 ≠ a 5 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb21 hb24 hb25 hb26 hb27
                    omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4),
                  (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 3), (1, 2)), ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)),
                  ((2, 8), (3, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 3 ≠ a 1 + a 2
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26
                  omega
                · change a 1 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24
                  omega
                · change a 1 + a 6 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb1 hb20 hb21 hb25 hb26
                  omega
                · change a 1 + a 6 ≠ a 2 + a 5
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb21 hb24 hb25
                  omega
                · change a 2 + a 8 ≠ a 3 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb24 hb25 hb26
                  omega
                · change a 2 + a 8 ≠ a 5 + a 7
                  clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb21 hb24 hb26
                  omega
                · change a 3 + a 8 ≠ a 5 + a 7
                  clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb21 hb24 hb26
                  omega
                · change a 4 + a 8 ≠ a 5 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb21 hb24 hb25 hb26
                  omega
            · refine twenty_sums ha
                [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6),
                (2, 7), (2, 8), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (5, 7), (5, 8),
                (6, 8), (7, 8)]
                [((0, 3), (1, 2)), ((2, 6), (4, 5)), ((2, 7), (4, 5)), ((2, 7), (5, 6)),
                ((2, 8), (3, 7)), ((2, 8), (4, 5)), ((2, 8), (5, 6)), ((2, 8), (5, 7)),
                ((3, 7), (4, 5)), ((3, 7), (5, 6)), ((3, 8), (4, 5)), ((3, 8), (5, 6)),
                ((3, 8), (5, 7)), ((4, 8), (5, 6)), ((4, 8), (5, 7))]
                (by decide) (by decide) (by decide) (by decide) ?_
              intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · change a 0 + a 3 ≠ a 1 + a 2
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25
                omega
              · change a 2 + a 6 ≠ a 4 + a 5
                clear hzero hbig hstep0 hstep1 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb25
                omega
              · change a 2 + a 7 ≠ a 4 + a 5
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb21 hb25
                omega
              · change a 2 + a 7 ≠ a 5 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb21 hb24 hb25
                omega
              · change a 2 + a 8 ≠ a 3 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb24 hb25
                omega
              · change a 2 + a 8 ≠ a 4 + a 5
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb20 hb21 hb24 hb25
                omega
              · change a 2 + a 8 ≠ a 5 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb21 hb24 hb25
                omega
              · change a 2 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24 hb25
                omega
              · change a 3 + a 7 ≠ a 4 + a 5
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21
                omega
              · change a 3 + a 7 ≠ a 5 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb21 hb25
                omega
              · change a 3 + a 8 ≠ a 4 + a 5
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24 hb25
                omega
              · change a 3 + a 8 ≠ a 5 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24
                omega
              · change a 3 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24 hb25
                omega
              · change a 4 + a 8 ≠ a 5 + a 6
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb25
                omega
              · change a 4 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb21 hb24 hb25
                omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2,
              6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8),
              (7, 8)]
              [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 8), (3, 7)), ((2, 8), (5, 7)),
              ((2, 8), (6, 7)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((4, 8), (5, 7)), ((4,
              8), (6, 7)), ((5, 8), (6, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 3 ≠ a 1 + a 2
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21 hb24
              omega
            · change a 1 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb1 hb20 hb21 hb24
              omega
            · change a 2 + a 8 ≠ a 3 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb24
              omega
            · change a 2 + a 8 ≠ a 5 + a 7
              clear hzero hbig hstep0 hstep1 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24
              omega
            · change a 2 + a 8 ≠ a 6 + a 7
              clear hzero hbig hstep0 hstep1 hstep3 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24
              omega
            · change a 3 + a 8 ≠ a 5 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24
              omega
            · change a 3 + a 8 ≠ a 6 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb21 hb24
              omega
            · change a 4 + a 8 ≠ a 5 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb21 hb24
              omega
            · change a 4 + a 8 ≠ a 6 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb21
              omega
            · change a 5 + a 8 ≠ a 6 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb20 hb24
              omega
      · by_cases hb28 : a 2 + a 5 = a 3 + a 4
        · refine twenty_sums ha
            [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2,
            6), (3, 6), (3, 8), (4, 5), (4, 6), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8),
            (7, 8)]
            [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 6), (4, 5)), ((3, 6), (4, 5)), ((3,
            8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((3, 8), (5, 7)), ((3, 8),
            (6, 7)), ((5, 8), (6, 7))]
            (by decide) (by decide) (by decide) (by decide) ?_
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · change a 0 + a 3 ≠ a 1 + a 2
            clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb28
            omega
          · change a 1 + a 4 ≠ a 2 + a 3
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb1 hb20 hb28
            omega
          · change a 2 + a 6 ≠ a 4 + a 5
            clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb20 hb28
            omega
          · change a 3 + a 6 ≠ a 4 + a 5
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb20
            omega
          · change a 3 + a 8 ≠ a 4 + a 5
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 3 + a 8 ≠ a 4 + a 6
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 3 + a 8 ≠ a 5 + a 6
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1
            omega
          · change a 3 + a 8 ≠ a 5 + a 7
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 3 + a 8 ≠ a 6 + a 7
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 5 + a 8 ≠ a 6 + a 7
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb20
            omega
        · refine twenty_sums ha
            [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2,
            6), (2, 8), (3, 4), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8),
            (7, 8)]
            [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2,
            6), (4, 5)), ((2, 8), (3, 4)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2, 8),
            (5, 7)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (5, 7)), ((4, 8), (5,
            7))]
            (by decide) (by decide) (by decide) (by decide) ?_
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · change a 0 + a 3 ≠ a 1 + a 2
            clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20 hb28
            omega
          · change a 1 + a 4 ≠ a 2 + a 3
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb1 hb20 hb28
            omega
          · change a 2 + a 5 ≠ a 3 + a 4
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb20
            omega
          · change a 2 + a 6 ≠ a 3 + a 4
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb20 hb28
            omega
          · change a 2 + a 6 ≠ a 4 + a 5
            clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb1 hb20 hb28
            omega
          · change a 2 + a 8 ≠ a 3 + a 4
            clear hzero hbig hstep0 hstep1 hstep2 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb20 hb28
            omega
          · change a 2 + a 8 ≠ a 4 + a 5
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb20 hb28
            omega
          · change a 2 + a 8 ≠ a 4 + a 6
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb1 hb28
            omega
          · change a 2 + a 8 ≠ a 5 + a 7
            clear hzero hbig hstep0 hstep1 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 3 + a 8 ≠ a 4 + a 5
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 3 + a 8 ≠ a 4 + a 6
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 3 + a 8 ≠ a 5 + a 7
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb1 hb20 hb28
            omega
          · change a 4 + a 8 ≠ a 5 + a 7
            clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb20 hb28
            omega
  · by_cases hb29 : a 2 + a 7 = a 3 + a 6
    · by_cases hb30 : a 0 + a 4 = a 1 + a 2
      · by_cases hb31 : a 2 + a 8 = a 3 + a 7
        · by_cases hb32 : a 3 + a 8 = a 4 + a 6
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1,
              7), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8),
              (7, 8)]
              [((0, 4), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (2, 5)), ((0, 7), (1, 3)),
              ((0, 7), (1, 6)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 8), (1, 3)), ((0,
              8), (1, 6)), ((0, 8), (1, 7)), ((0, 8), (2, 5)), ((0, 8), (2, 6)), ((0, 8),
              (2, 7)), ((0, 8), (4, 7)), ((1, 6), (2, 5)), ((1, 7), (2, 5)), ((1, 7), (2,
              6)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
              omega
            · change a 0 + a 6 ≠ a 1 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb31 hb32
              omega
            · change a 0 + a 6 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29
              omega
            · change a 0 + a 7 ≠ a 1 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb31 hb32
              omega
            · change a 0 + a 7 ≠ a 1 + a 6
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
              omega
            · change a 0 + a 7 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29
              omega
            · change a 0 + a 7 ≠ a 2 + a 6
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29
              omega
            · change a 0 + a 8 ≠ a 1 + a 3
              clear hzero hbig hstep0 hstep1 hstep3 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb32
              omega
            · change a 0 + a 8 ≠ a 1 + a 6
              clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31
              omega
            · change a 0 + a 8 ≠ a 1 + a 7
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
              omega
            · change a 0 + a 8 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb31
              omega
            · change a 0 + a 8 ≠ a 2 + a 6
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31
              omega
            · change a 0 + a 8 ≠ a 2 + a 7
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb31
              omega
            · change a 0 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29
              omega
            · change a 1 + a 6 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 hb0 hb29 hb30 hb32
              omega
            · change a 1 + a 7 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 hb0 hb29 hb30
              omega
            · change a 1 + a 7 ≠ a 2 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb30 hb32
              omega
            · change a 2 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31
              omega
            · change a 3 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb31 hb32
              omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1,
              7), (2, 6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8),
              (7, 8)]
              [((0, 4), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (1, 5)), ((0, 7), (1, 3)),
              ((0, 7), (1, 5)), ((0, 7), (1, 6)), ((0, 7), (2, 6)), ((0, 7), (4, 6)), ((1,
              7), (2, 6)), ((1, 7), (4, 6)), ((2, 7), (4, 6)), ((2, 8), (4, 6)), ((2, 8),
              (4, 7)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
              omega
            · change a 0 + a 6 ≠ a 1 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb31 hb32
              omega
            · change a 0 + a 6 ≠ a 1 + a 5
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
              omega
            · change a 0 + a 7 ≠ a 1 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb31 hb32
              omega
            · change a 0 + a 7 ≠ a 1 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb32
              omega
            · change a 0 + a 7 ≠ a 1 + a 6
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
              omega
            · change a 0 + a 7 ≠ a 2 + a 6
              clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb31 hb32
              omega
            · change a 0 + a 7 ≠ a 4 + a 6
              clear hzero hbig hstep0 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb31 hb32
              omega
            · change a 1 + a 7 ≠ a 2 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb30 hb32
              omega
            · change a 1 + a 7 ≠ a 4 + a 6
              clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb31 hb32
              omega
            · change a 2 + a 7 ≠ a 4 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb31 hb32
              omega
            · change a 2 + a 8 ≠ a 4 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb30 hb31 hb32
              omega
            · change a 2 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb32
              omega
            · change a 3 + a 8 ≠ a 4 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31
              omega
            · change a 3 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb31 hb32
              omega
        · by_cases hb33 : a 2 + a 5 = a 3 + a 4
          · by_cases hb34 : a 2 + a 8 = a 5 + a 7
            · by_cases hb35 : a 3 + a 7 = a 4 + a 6
              · by_cases hb36 : a 1 + a 6 = a 2 + a 4
                · exfalso
                  apply impossible_scale (d := a 3 - a 2) hgcd hbig
                  · intro i
                    fin_cases i
                    · refine ⟨0, ?_⟩
                      change a 0 = (a 3 - a 2) * 0
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35 hb36
                      omega
                    · refine ⟨2, ?_⟩
                      change a 1 = (a 3 - a 2) * 2
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb31 hb33 hb34 hb36
                      omega
                    · refine ⟨4, ?_⟩
                      change a 2 = (a 3 - a 2) * 4
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31 hb34
                      omega
                    · refine ⟨5, ?_⟩
                      change a 3 = (a 3 - a 2) * 5
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31 hb34
                      omega
                    · refine ⟨6, ?_⟩
                      change a 4 = (a 3 - a 2) * 6
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31 hb34
                      omega
                    · refine ⟨7, ?_⟩
                      change a 5 = (a 3 - a 2) * 7
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31 hb34
                      omega
                    · refine ⟨8, ?_⟩
                      change a 6 = (a 3 - a 2) * 8
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31 hb34
                      omega
                    · refine ⟨9, ?_⟩
                      change a 7 = (a 3 - a 2) * 9
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31 hb34
                      omega
                    · refine ⟨12, ?_⟩
                      change a 8 = (a 3 - a 2) * 12
                      clear hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31
                      omega
                  · change a 8 ≤ 15 * (a 3 - a 2)
                    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31
                    omega
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1,
                    7), (2, 4), (2, 5), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8),
                    (5, 8), (6, 8), (7, 8)]
                    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1,
                    6)), ((0, 7), (2, 4)), ((0, 7), (2, 5)), ((1, 6), (2, 4)), ((1, 6),
                    (2, 5)), ((1, 7), (2, 4)), ((1, 7), (2, 5)), ((2, 8), (3, 7)), ((2,
                    8), (4, 7)), ((3, 8), (4, 7))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 5 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb34 hb35 hb36
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb31 hb34 hb36
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb31 hb33 hb34 hb35 hb36
                    omega
                  · change a 0 + a 7 ≠ a 1 + a 6
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35 hb36
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 hb0 hb31 hb34 hb36
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb31 hb33 hb34 hb36
                    omega
                  · change a 1 + a 6 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35
                    omega
                  · change a 1 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 hb0 hb30 hb31 hb33 hb34 hb36
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 hb0 hb29 hb30 hb31 hb33 hb36
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb31 hb34 hb35
                    omega
                  · change a 2 + a 8 ≠ a 3 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb33 hb34 hb35 hb36
                    omega
                  · change a 2 + a 8 ≠ a 4 + a 7
                    clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb35 hb36
                    omega
                  · change a 3 + a 8 ≠ a 4 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb31 hb33 hb34 hb35 hb36
                    omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5),
                  (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)),
                  ((1, 4), (2, 3)), ((2, 7), (4, 6)), ((2, 8), (3, 7)), ((2, 8), (4, 6)),
                  ((2, 8), (4, 7)), ((3, 7), (4, 6)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 4 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb33 hb34 hb35
                  omega
                · change a 0 + a 5 ≠ a 1 + a 4
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35
                  omega
                · change a 0 + a 5 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb34 hb35
                  omega
                · change a 0 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb34 hb35
                  omega
                · change a 1 + a 4 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35
                  omega
                · change a 2 + a 7 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb31 hb33 hb34 hb35
                  omega
                · change a 2 + a 8 ≠ a 3 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb33 hb34 hb35
                  omega
                · change a 2 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb35
                  omega
                · change a 2 + a 8 ≠ a 4 + a 7
                  clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb35
                  omega
                · change a 3 + a 7 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34
                  omega
                · change a 3 + a 8 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb35
                  omega
                · change a 3 + a 8 ≠ a 4 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb31 hb33 hb34 hb35
                  omega
            · refine twenty_sums ha
                [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5),
                (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8),
                (6, 8), (7, 8)]
                [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)),
                ((1, 4), (2, 3)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((2, 8), (5, 7)),
                ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
                (by decide) (by decide) (by decide) (by decide) ?_
              intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · change a 0 + a 4 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb33 hb34
                omega
              · change a 0 + a 5 ≠ a 1 + a 4
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34
                omega
              · change a 0 + a 5 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb34
                omega
              · change a 0 + a 5 ≠ a 2 + a 4
                clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb34
                omega
              · change a 1 + a 4 ≠ a 2 + a 3
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34
                omega
              · change a 2 + a 8 ≠ a 3 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb33 hb34
                omega
              · change a 2 + a 8 ≠ a 4 + a 7
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h7 h8 h9 hb0 hb29 hb31 hb33 hb34
                omega
              · change a 2 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33
                omega
              · change a 3 + a 8 ≠ a 4 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb31 hb33 hb34
                omega
              · change a 3 + a 8 ≠ a 5 + a 7
                clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h7 h8 h9 hb0 hb29 hb31 hb34
                omega
              · change a 4 + a 8 ≠ a 5 + a 7
                clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb34
                omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2,
              6), (3, 4), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8),
              (7, 8)]
              [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2, 3)), ((2, 5), (3, 4)),
              ((2, 6), (3, 4)), ((2, 6), (4, 5)), ((4, 7), (5, 6)), ((5, 8), (6, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb33
              omega
            · change a 0 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb31 hb33
              omega
            · change a 1 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb30 hb31 hb33
              omega
            · change a 2 + a 5 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb31
              omega
            · change a 2 + a 6 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb31 hb33
              omega
            · change a 2 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb31 hb33
              omega
            · change a 4 + a 7 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb31
              omega
            · change a 5 + a 8 ≠ a 6 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb33
              omega
      · by_cases hb37 : a 0 + a 4 = a 2 + a 3
        · by_cases hb38 : a 1 + a 6 = a 2 + a 5
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1,
              6), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8),
              (7, 8)]
              [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)),
              ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (4, 5)), ((1, 7), (4, 5)), ((1,
              7), (4, 6)), ((2, 7), (4, 5)), ((2, 7), (4, 6)), ((3, 7), (4, 5)), ((3, 7),
              (4, 6)), ((5, 8), (6, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 3 ≠ a 1 + a 2
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb38
              omega
            · change a 0 + a 4 ≠ a 1 + a 2
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb37 hb38
              omega
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb38
              omega
            · change a 0 + a 5 ≠ a 1 + a 2
              clear hzero hbig hstep0 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb38
              omega
            · change a 0 + a 5 ≠ a 1 + a 3
              clear hzero hbig hstep0 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb38
              omega
            · change a 0 + a 5 ≠ a 1 + a 4
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb38
              omega
            · change a 1 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb38
              omega
            · change a 1 + a 7 ≠ a 4 + a 5
              clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30
              omega
            · change a 1 + a 7 ≠ a 4 + a 6
              clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb38
              omega
            · change a 2 + a 7 ≠ a 4 + a 5
              clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30
              omega
            · change a 2 + a 7 ≠ a 4 + a 6
              clear hzero hbig hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb38
              omega
            · change a 3 + a 7 ≠ a 4 + a 5
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 hb0 hb30
              omega
            · change a 3 + a 7 ≠ a 4 + a 6
              clear hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb30
              omega
            · change a 5 + a 8 ≠ a 6 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb29 hb30 hb37
              omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1,
              6), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8),
              (7, 8)]
              [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)),
              ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((3, 8), (4, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 3 ≠ a 1 + a 2
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb38
              omega
            · change a 0 + a 4 ≠ a 1 + a 2
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb37 hb38
              omega
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb38
              omega
            · change a 0 + a 5 ≠ a 1 + a 2
              clear hzero hbig hstep0 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb38
              omega
            · change a 0 + a 5 ≠ a 1 + a 3
              clear hzero hbig hstep0 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb38
              omega
            · change a 0 + a 5 ≠ a 1 + a 4
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb38
              omega
            · change a 1 + a 6 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37
              omega
            · change a 3 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb37 hb38
              omega
        · by_cases hb39 : a 2 + a 5 = a 3 + a 4
          · by_cases hb40 : a 1 + a 5 = a 2 + a 3
            · by_cases hb41 : a 0 + a 5 = a 1 + a 2
              · by_cases hb42 : a 0 + a 7 = a 1 + a 4
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (1,
                    6), (1, 7), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8),
                    (6, 7), (6, 8), (7, 8)]
                    [((0, 6), (1, 5)), ((0, 7), (1, 5)), ((0, 7), (1, 6)), ((0, 7), (2,
                    6)), ((1, 7), (2, 6)), ((3, 8), (4, 7)), ((3, 8), (6, 7)), ((4, 8),
                    (6, 7)), ((5, 8), (6, 7))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 6 ≠ a 1 + a 5
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41 hb42
                    omega
                  · change a 0 + a 7 ≠ a 1 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb30 hb37 hb39 hb41
                    omega
                  · change a 0 + a 7 ≠ a 1 + a 6
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41 hb42
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb39 hb41
                    omega
                  · change a 1 + a 7 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb39
                    omega
                  · change a 3 + a 8 ≠ a 4 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb37 hb39 hb40 hb41 hb42
                    omega
                  · change a 3 + a 8 ≠ a 6 + a 7
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h7 h8 hb0 hb29 hb30 hb37 hb39 hb40 hb42
                    omega
                  · change a 4 + a 8 ≠ a 6 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h9 hb0 hb30 hb37 hb39
                    omega
                  · change a 5 + a 8 ≠ a 6 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb30 hb37 hb39 hb40
                    omega
                · refine twenty_sums ha
                    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1,
                    5), (1, 6), (2, 4), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7),
                    (5, 8), (6, 8), (7, 8)]
                    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 6), (1, 4)), ((0, 6), (1,
                    5)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1, 4)), ((0, 7),
                    (1, 5)), ((0, 7), (1, 6)), ((0, 7), (2, 4)), ((0, 7), (2, 5)), ((0,
                    7), (2, 6)), ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)),
                    ((3, 8), (4, 7))]
                    (by decide) (by decide) (by decide) (by decide) ?_
                  intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change a 0 + a 5 ≠ a 1 + a 4
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41 hb42
                    omega
                  · change a 0 + a 5 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb42
                    omega
                  · change a 0 + a 6 ≠ a 1 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb39 hb40 hb42
                    omega
                  · change a 0 + a 6 ≠ a 1 + a 5
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41 hb42
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb39 hb42
                    omega
                  · change a 0 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb41 hb42
                    omega
                  · change a 0 + a 7 ≠ a 1 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41
                    omega
                  · change a 0 + a 7 ≠ a 1 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb30 hb37 hb40 hb42
                    omega
                  · change a 0 + a 7 ≠ a 1 + a 6
                    clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41 hb42
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb30 hb37 hb42
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb30 hb37 hb42
                    omega
                  · change a 0 + a 7 ≠ a 2 + a 6
                    clear hzero hbig hstep0 hstep1 hstep2 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb37 hb39 hb42
                    omega
                  · change a 1 + a 5 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb41 hb42
                    omega
                  · change a 1 + a 6 ≠ a 2 + a 4
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb37 hb39
                    omega
                  · change a 1 + a 6 ≠ a 2 + a 5
                    clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb41 hb42
                    omega
                  · change a 3 + a 8 ≠ a 4 + a 7
                    clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb37 hb39 hb40 hb41 hb42
                    omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
                  (2, 4), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)),
                  ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2, 4)),
                  ((3, 8), (4, 7))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 3 ≠ a 1 + a 2
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41
                  omega
                · change a 0 + a 4 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb37 hb39 hb40 hb41
                  omega
                · change a 0 + a 4 ≠ a 1 + a 3
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41
                  omega
                · change a 0 + a 5 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40
                  omega
                · change a 0 + a 5 ≠ a 1 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb37 hb40 hb41
                  omega
                · change a 0 + a 5 ≠ a 1 + a 4
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb41
                  omega
                · change a 0 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb41
                  omega
                · change a 1 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb41
                  omega
                · change a 3 + a 8 ≠ a 4 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb37 hb39 hb40 hb41
                  omega
            · by_cases hb43 : a 1 + a 5 = a 2 + a 4
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
                  (1, 7), (2, 3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7),
                  (6, 8), (7, 8)]
                  [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)),
                  ((1, 4), (2, 3)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((1, 7), (2, 3)),
                  ((1, 7), (4, 6)), ((2, 7), (4, 6)), ((3, 7), (4, 6)), ((5, 8), (6, 7))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 3 ≠ a 1 + a 2
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 0 + a 4 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb37 hb39 hb40 hb43
                  omega
                · change a 0 + a 4 ≠ a 1 + a 3
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 0 + a 4 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb39 hb40 hb43
                  omega
                · change a 1 + a 4 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 1 + a 5 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb43
                  omega
                · change a 1 + a 6 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40
                  omega
                · change a 1 + a 7 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40
                  omega
                · change a 1 + a 7 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 2 + a 7 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 3 + a 7 ≠ a 4 + a 6
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb30 hb37 hb40
                  omega
                · change a 5 + a 8 ≠ a 6 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 hb0 hb29 hb30 hb37 hb40
                  omega
              · refine twenty_sums ha
                  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3),
                  (2, 4), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8),
                  (6, 8), (7, 8)]
                  [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)),
                  ((1, 4), (2, 3)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((3, 8), (4, 7))]
                  (by decide) (by decide) (by decide) (by decide) ?_
                intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change a 0 + a 3 ≠ a 1 + a 2
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 0 + a 4 ≠ a 1 + a 2
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb37 hb39 hb40 hb43
                  omega
                · change a 0 + a 4 ≠ a 1 + a 3
                  clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 0 + a 4 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb39 hb40 hb43
                  omega
                · change a 1 + a 4 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40 hb43
                  omega
                · change a 1 + a 5 ≠ a 2 + a 3
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb43
                  omega
                · change a 1 + a 5 ≠ a 2 + a 4
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39 hb40
                  omega
                · change a 3 + a 8 ≠ a 4 + a 7
                  clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb30 hb37 hb39 hb40 hb43
                  omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2,
              5), (2, 6), (3, 4), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 8),
              (7, 8)]
              [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)),
              ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 6), (4, 5)), ((4,
              7), (5, 6))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 3 ≠ a 1 + a 2
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39
              omega
            · change a 0 + a 4 ≠ a 1 + a 2
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb37 hb39
              omega
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37 hb39
              omega
            · change a 0 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb39
              omega
            · change a 1 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb30 hb37 hb39
              omega
            · change a 2 + a 5 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb30 hb37
              omega
            · change a 2 + a 6 ≠ a 3 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb39
              omega
            · change a 2 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb30 hb37 hb39
              omega
            · change a 4 + a 7 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb30 hb37
              omega
    · by_cases hb44 : a 2 + a 5 = a 3 + a 4
      · by_cases hb45 : a 0 + a 4 = a 1 + a 2
        · by_cases hb46 : a 4 + a 8 = a 5 + a 7
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2,
              5), (2, 6), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8),
              (7, 8)]
              [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)),
              ((0, 6), (4, 5)), ((1, 6), (2, 5)), ((1, 6), (4, 5)), ((2, 6), (4, 5)), ((3,
              6), (4, 5)), ((4, 7), (5, 6)), ((4, 8), (5, 6))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 5 ≠ a 1 + a 4
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45 hb46
              omega
            · change a 0 + a 6 ≠ a 1 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb29 hb44
              omega
            · change a 0 + a 6 ≠ a 1 + a 5
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h6 h7 h8 h9 hb0 hb29 hb44 hb45 hb46
              omega
            · change a 0 + a 6 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44 hb46
              omega
            · change a 0 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44 hb46
              omega
            · change a 1 + a 6 ≠ a 2 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 hb0 hb29 hb45
              omega
            · change a 1 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44 hb45 hb46
              omega
            · change a 2 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44 hb45 hb46
              omega
            · change a 3 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb29 hb45
              omega
            · change a 4 + a 7 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb45 hb46
              omega
            · change a 4 + a 8 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45
              omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (2,
              6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8),
              (7, 8)]
              [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)),
              ((1, 4), (2, 3)), ((2, 7), (3, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4,
              8), (5, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb46
              omega
            · change a 0 + a 5 ≠ a 1 + a 4
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45 hb46
              omega
            · change a 0 + a 5 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb46
              omega
            · change a 0 + a 5 ≠ a 2 + a 4
              clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb46
              omega
            · change a 1 + a 4 ≠ a 2 + a 3
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb44 hb45 hb46
              omega
            · change a 2 + a 7 ≠ a 3 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb44 hb45 hb46
              omega
            · change a 3 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb44 hb45 hb46
              omega
            · change a 3 + a 8 ≠ a 5 + a 7
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h7 h8 h9 hb0 hb29 hb46
              omega
            · change a 4 + a 8 ≠ a 5 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45
              omega
        · by_cases hb47 : a 1 + a 5 = a 2 + a 4
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2,
              6), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8),
              (7, 8)]
              [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 6), (4, 5)),
              ((2, 6), (4, 5)), ((3, 6), (4, 5)), ((4, 7), (5, 6)), ((5, 8), (6, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 3 ≠ a 1 + a 2
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45 hb47
              omega
            · change a 0 + a 4 ≠ a 1 + a 2
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb47
              omega
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45 hb47
              omega
            · change a 1 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44 hb45 hb47
              omega
            · change a 2 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44 hb45 hb47
              omega
            · change a 3 + a 6 ≠ a 4 + a 5
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 hb0 hb29 hb45
              omega
            · change a 4 + a 7 ≠ a 5 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb45 hb47
              omega
            · change a 5 + a 8 ≠ a 6 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 hb0 hb29 hb45
              omega
          · refine twenty_sums ha
              [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2,
              5), (2, 6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8),
              (7, 8)]
              [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)),
              ((2, 7), (3, 6)), ((3, 8), (4, 7))]
              (by decide) (by decide) (by decide) (by decide) ?_
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl
            · change a 0 + a 3 ≠ a 1 + a 2
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45 hb47
              omega
            · change a 0 + a 4 ≠ a 1 + a 2
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb47
              omega
            · change a 0 + a 4 ≠ a 1 + a 3
              clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45 hb47
              omega
            · change a 1 + a 5 ≠ a 2 + a 4
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44 hb45
              omega
            · change a 2 + a 7 ≠ a 3 + a 6
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb44 hb45 hb47
              omega
            · change a 3 + a 8 ≠ a 4 + a 7
              clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb44 hb45 hb47
              omega
      · refine twenty_sums ha
          [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6),
          (2, 7), (3, 4), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
          [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2,
          7), (3, 4)), ((2, 7), (3, 6)), ((3, 8), (4, 7))]
          (by decide) (by decide) (by decide) (by decide) ?_
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · change a 0 + a 3 ≠ a 1 + a 2
          clear hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29 hb44
          omega
        · change a 1 + a 4 ≠ a 2 + a 3
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h8 h9 hb0 hb29 hb44
          omega
        · change a 2 + a 5 ≠ a 3 + a 4
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb29
          omega
        · change a 2 + a 6 ≠ a 3 + a 4
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44
          omega
        · change a 2 + a 7 ≠ a 3 + a 4
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep5 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 hb0 hb29 hb44
          omega
        · change a 2 + a 7 ≠ a 3 + a 6
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb0 hb44
          omega
        · change a 3 + a 8 ≠ a 4 + a 7
          clear hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb29 hb44
          omega
