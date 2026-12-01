import OMAReductions.R_oeis_a362631_R1
import Mathlib.NumberTheory.Bertrand

namespace A362631PrimeOrder

open OMA.S_oeis_a362631

private theorem early {n : ℕ} (hn : n ≤ 3) : a n = n := by simp [a, hn]

private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

private theorem head_at (k : ℕ) : (terms k).headD 0 = a (k + 3) := by
  cases k with
  | zero => rfl
  | succ k =>
      unfold a
      rw [if_neg (by omega : ¬ k.succ + 3 ≤ 3), show k.succ + 3 - 3 = k.succ by omega]

private theorem next_at (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [show k + 4 = (k + 1) + 3 by omega, ← head_at, terms_succ]
  rfl

private theorem pair_at (k : ℕ) : ∃ l, terms k = a (k + 3) :: a (k + 2) :: l := by
  cases k with
  | zero => exact ⟨[1], rfl⟩
  | succ k =>
      have hn : terms k ≠ [] := by cases k <;> simp [terms]
      obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil hn
      refine ⟨l, ?_⟩
      rw [show k.succ + 3 = k + 4 by omega, show k.succ + 2 = k + 3 by omega,
        next_at k, ← head_at k, terms_succ, hl]
      rfl

private theorem mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ i : ℕ, 0 < i ∧ i ≤ k + 3 ∧ a i = m := by
  induction k with
  | zero =>
      change m ∈ [3, 2, 1] ↔ ∃ i : ℕ, 0 < i ∧ i ≤ 3 ∧ a i = m
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl)
        · exact ⟨3, by decide, by decide, rfl⟩
        · exact ⟨2, by decide, by decide, rfl⟩
        · exact ⟨1, by decide, by decide, rfl⟩
      · rintro ⟨i, hi, hi', rfl⟩
        obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals decide
  | succ k ih =>
      rw [terms_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hik, hm⟩)
        · exact ⟨k + 4, by omega, by omega, next_at k⟩
        · exact ⟨i, hi, by omega, hm⟩
      · rintro ⟨i, hi, hik, hm⟩
        by_cases h : i ≤ k + 3
        · exact Or.inr ⟨i, hi, h, hm⟩
        · have he : i = k + 4 := by omega
          rw [he, next_at] at hm
          exact Or.inl hm.symm

private theorem min_exists {d : ℕ} (hd : 0 < d) (l : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ d ∣ m}.Nonempty := by
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {m : ℕ | m ∈ l}) (by simp))
  have hle : B + 1 ≤ d * (B + 1) := Nat.le_mul_of_pos_left _ hd
  refine ⟨d * (B + 1), by omega, ?_, dvd_mul_right _ _⟩
  intro hm
  have h := hB hm
  change d * (B + 1) ≤ B at h
  omega

/-- The greedy rule expressed using the indices of the two preceding terms. -/
private theorem step {n : ℕ} (hn : 4 ≤ n) :
    ∃ r : ℕ, 0 < r ∧ (r = 1 ∨ r.Prime ∧ r ∣ a (n - 2)) ∧
      0 < a n ∧ r ∣ a n ∧ (∀ i, 0 < i → i < n → a i ≠ a n) ∧
      (∀ m, 0 < m → (∀ i, 0 < i → i < n → a i ≠ m) → r ∣ m → a n ≤ m) ∧
      (∀ p, p.Prime → 0 < a (n - 2) → p ∣ a (n - 2) → ¬ p ∣ a (n - 1) →
        (∀ q, q.Prime → q ∣ a (n - 2) → q ≤ p) → r = p) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨l, hl⟩ := pair_at k
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega]
  let choices := (a (k + 2)).primeFactors.filter fun p => ¬ p ∣ a (k + 3)
  have hchoice (p : ℕ) : p ∈ choices ↔
      p.Prime ∧ p ∣ a (k + 2) ∧ a (k + 2) ≠ 0 ∧ ¬p ∣ a (k + 3) := by
    simp only [choices, Finset.mem_filter, Nat.mem_primeFactors, and_assoc]
  have hspec (r : ℕ) (hr : 0 < r) (he : a (k + 4) =
      sInf {m : ℕ | 0 < m ∧ m ∉ terms k ∧ r ∣ m}) :
      0 < a (k + 4) ∧ r ∣ a (k + 4) ∧
        (∀ i, 0 < i → i < k + 4 → a i ≠ a (k + 4)) ∧
        (∀ m, 0 < m → (∀ i, 0 < i → i < k + 4 → a i ≠ m) → r ∣ m → a (k + 4) ≤ m) := by
    have hh : a (k + 4) ∈ {m : ℕ | 0 < m ∧ m ∉ terms k ∧ r ∣ m} := by
      rw [he]
      exact Nat.sInf_mem (min_exists hr (terms k))
    refine ⟨hh.1, hh.2.2, ?_, ?_⟩
    · intro i hi hik heq
      exact hh.2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, heq⟩)
    · intro m hm hm' hdvd
      rw [he]
      apply Nat.sInf_le
      refine ⟨hm, ?_, hdvd⟩
      intro hx
      obtain ⟨i, hi, hik, heq⟩ := (mem_terms k m).mp hx
      exact hm' i hi (by omega) heq
  have hnext : a (k + 4) = if h : choices.Nonempty then
      sInf {m : ℕ | 0 < m ∧ m ∉ terms k ∧ choices.max' h ∣ m}
      else sInf {m : ℕ | 0 < m ∧ m ∉ terms k} := by
    rw [next_at, hl]
    rfl
  by_cases h : choices.Nonempty
  · let r := choices.max' h
    have hr := (hchoice r).mp (Finset.max'_mem choices h)
    have hmin := hspec r hr.1.pos (by simpa only [dif_pos h] using hnext)
    refine ⟨r, hr.1.pos, Or.inr ⟨hr.1, hr.2.1⟩,
      hmin.1, hmin.2.1, hmin.2.2.1, hmin.2.2.2, ?_⟩
    intro p hp hpos hpdiv hnot hmax
    have hmem := (hchoice p).mpr ⟨hp, hpdiv, hpos.ne', hnot⟩
    exact le_antisymm (hmax r hr.1 hr.2.1) (Finset.le_max' _ _ hmem)
  · have hmin := hspec 1 (by decide) (by simpa only [dif_neg h, one_dvd, and_true] using hnext)
    refine ⟨1, by decide, Or.inl rfl, hmin.1, hmin.2.1, hmin.2.2.1, hmin.2.2.2, ?_⟩
    intro p hp hpos hpdiv hnot _
    exact (h ⟨p, (hchoice p).mpr ⟨hp, hpdiv, hpos.ne', hnot⟩⟩).elim

private theorem a_pos {i : ℕ} (hi : 0 < i) : 0 < a i := by
  by_cases h : i ≤ 3
  · rwa [early h]
  · obtain ⟨_, _, _, ha, _⟩ := step (show 4 ≤ i by omega)
    exact ha

private theorem earlier_ne_later {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    a i ≠ a j := by
  by_cases hj3 : j ≤ 3
  · rw [early (by omega : i ≤ 3), early hj3]
    exact ne_of_lt hij
  · obtain ⟨_, _, _, _, _, fresh, _⟩ := step (by omega : 4 ≤ j)
    exact fresh i hi hij

private theorem a_injective_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) :
    i = j := by
  by_contra different
  rcases lt_or_gt_of_ne different with hij | hji
  · exact earlier_ne_later hi hij h
  · exact earlier_ne_later hj hji h.symm

private theorem larger_prime_factor_by (B Q : ℕ) (hB : 3 ≤ B)
    (hQ : Q.Prime) (hBQ : B < Q) :
    ∃ i q : ℕ, 0 < i ∧ i ≤ B * (Q - 1) + 1 ∧ q.Prime ∧ B < q ∧ q ∣ a i := by
  by_contra absent
  let limit := B * (Q - 1) + 1
  have avoids (i : ℕ) (hi : 0 < i) (within : i ≤ limit) : ¬ Q ∣ a i := by
    intro hd
    exact absent ⟨i, Q, hi, within, hQ, hBQ, hd⟩
  have small (i : ℕ) (within : i < limit) : a (i + 1) < B * Q := by
    by_cases hi3 : i + 1 ≤ 3
    · rw [early hi3]
      have product : B < B * Q := by
        simpa only [Nat.mul_one] using
          Nat.mul_lt_mul_of_pos_left (show 1 < Q by omega) (show 0 < B by omega)
      exact (hi3.trans hB).trans_lt product
    · obtain ⟨r, hr, kind, _, _, _, choose, _⟩ := step (show 4 ≤ i + 1 by omega)
      have hR : r ≤ B := by
        rcases kind with one | ⟨prime, divides⟩
        · omega
        · by_contra! h
          exact absent ⟨i + 1 - 2, r, by omega, by omega, prime, h, divides⟩
      have fresh (j : ℕ) (hj : 0 < j) (hj' : j < i + 1) : a j ≠ r * Q := by
        intro he
        apply avoids j hj (by omega)
        simpa only [he] using dvd_mul_left Q r
      have chooseLe := choose (r * Q) (Nat.mul_pos hr hQ.pos) fresh (dvd_mul_right _ _)
      have chooseNe : a (i + 1) ≠ r * Q := by
        intro he
        apply avoids (i + 1) (by omega) (by omega)
        simpa only [he] using dvd_mul_left Q r
      exact (lt_of_le_of_ne chooseLe chooseNe).trans_le (Nat.mul_le_mul_right Q hR)
  let multiples := (Finset.range (B - 1)).image (fun i => (i + 1) * Q)
  let interval := Finset.Ico 1 (B * Q)
  have inInterval : multiples ⊆ interval := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_Ico.mpr ⟨Nat.mul_pos (by omega) hQ.pos,
      Nat.mul_lt_mul_of_pos_right (by omega) hQ.pos⟩
  have distinctMultiples : Function.Injective (fun i : ℕ => (i + 1) * Q) := by
    intro i j eq
    have equalSucc := Nat.eq_of_mul_eq_mul_right hQ.pos eq
    omega
  have cardMultiples : multiples.card = B - 1 := by
    dsimp only [multiples]
    rw [Finset.card_image_of_injective _ distinctMultiples, Finset.card_range]
  have cardTarget : (interval \ multiples).card = B * (Q - 1) := by
    rw [Finset.card_sdiff_of_subset inInterval, cardMultiples]
    rw [show interval.card = B * Q - 1 by exact Nat.card_Ico _ _]
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have count : (Finset.range limit).card ≤ (interval \ multiples).card := by
    refine Finset.card_le_card_of_injOn (fun i : ℕ => a (i + 1)) ?_ ?_
    · intro i hi
      change i ∈ Finset.range limit at hi
      have within := Finset.mem_range.mp hi
      change a (i + 1) ∈ interval \ multiples
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨a_pos (by omega), small i within⟩, ?_⟩
      intro hx
      obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hx
      apply avoids (i + 1) (by omega) (by omega)
      rw [← eq]
      exact dvd_mul_left Q (j + 1)
    · intro i _ j _ eq
      have he := a_injective_pos (show 0 < i + 1 by omega) (show 0 < j + 1 by omega) eq
      omega
  rw [Finset.card_range, cardTarget] at count
  dsimp only [limit] at count
  omega

/-- A larger prime factor forces the appearance of `p` by the following step.
If the boundary term is prime, that term cannot delay the appearance. -/
private theorem prime_appears_by {j p ceiling : ℕ} (hj : 0 < j) (hp : p.Prime)
    (more : ∃ s : ℕ, s.Prime ∧ p < s ∧ s ∣ a j) (jle : j ≤ ceiling)
    (atBoundary : j = ceiling → (a j).Prime) :
    ∃ i, 0 < i ∧ i ≤ ceiling ∧ a i = p := by
  classical
  by_cases hp3 : p ≤ 3
  · refine ⟨p, hp.pos, ?_, early hp3⟩
    by_contra! h
    obtain ⟨s, _, hps, hs⟩ := more
    have hsa := Nat.le_of_dvd (a_pos hj) hs
    have hx := early (show j ≤ 3 by omega)
    omega
  have hp4 : 4 ≤ p := by omega
  by_contra habsent
  have hpabs (i : ℕ) (hi : 0 < i) (hceil : i ≤ ceiling) : a i ≠ p :=
    fun h => habsent ⟨i, hi, hceil, h⟩
  let above (i : ℕ) := 0 < i ∧ ∃ s : ℕ, s.Prime ∧ p < s ∧ s ∣ a i
  have hjabove : above j := ⟨hj, more⟩
  have hex : ∃ i, above i := ⟨j, hjabove⟩
  let w := Nat.find hex
  obtain ⟨hwpos, s, hs, hps, hsw⟩ : above w := Nat.find_spec hex
  have wle : w ≤ j := Nat.find_min' hex hjabove
  have wceiling : w ≤ ceiling := wle.trans jle
  have no_above {i : ℕ} (hi : i < w) : ¬above i := Nat.find_min hex hi
  have hw4 : 4 ≤ w := by
    by_contra! h
    have h1 := Nat.le_of_dvd (a_pos hwpos) hsw
    have h2 := early (show w ≤ 3 by omega)
    omega
  obtain ⟨r, hr, hkind, haw, hrd, _, hmin, _⟩ := step hw4
  have hrle : r ≤ p := by
    rcases hkind with rfl | ⟨hrp, hrdiv⟩
    · omega
    · by_contra! h
      exact no_above (show w - 2 < w by omega) ⟨by omega, r, hrp, h, hrdiv⟩
  have hnone (i : ℕ) (hi : 0 < i) (hiw : i < w) : a i ≠ r * s := by
    intro h
    apply no_above hiw
    exact ⟨hi, s, hs, hps, by rw [h]; exact dvd_mul_left s r⟩
  have hprod : a w = r * s := by
    apply le_antisymm (hmin (r * s) (Nat.mul_pos hr hs.pos) hnone (dvd_mul_right _ _))
    have hdiv : r * s ∣ a w := by
      rcases hkind with rfl | ⟨hrp, _⟩
      · simpa using hsw
      · exact (hrp.coprime_iff_not_dvd.mpr (by
          intro h
          rcases (Nat.dvd_prime hs).mp h with h | h
          · exact hrp.ne_one h
          · omega)).mul_dvd_of_dvd_of_dvd hrd hsw
    exact Nat.le_of_dvd haw hdiv
  have hearlier : ∃ t, 0 < t ∧ t < w ∧ p ∣ a t := by
    by_contra h
    have hfresh (i : ℕ) (hi : 0 < i) (hiw : i < w) : a i ≠ r * p := by
      intro he
      exact h ⟨i, hi, hiw, by rw [he]; exact dvd_mul_left p r⟩
    have hle := hmin (r * p) (Nat.mul_pos hr hp.pos) hfresh (dvd_mul_right _ _)
    rw [hprod] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hps hr)) hle
  have hrne : r ≠ p := by
    intro he
    have hle := hmin p hp.pos (fun i hi hlt => hpabs i hi (hlt.le.trans wceiling))
      (by simpa only [he] using dvd_refl p)
    have hpdiv : p ∣ a w := by simpa only [he] using hrd
    exact hpabs w hwpos wceiling (le_antisymm hle (Nat.le_of_dvd haw hpdiv))
  have hnw : ¬p ∣ a w := by
    rw [hprod, Nat.Prime.dvd_mul hp]
    rintro (h | h)
    · exact hrne (le_antisymm hrle (Nat.le_of_dvd hr h))
    · rcases (Nat.dvd_prime hs).mp h with h | h
      · exact hp.ne_one h
      · omega
  have hwl : w < ceiling := by
    by_contra! h
    have we : w = j := by omega
    have hwprime : (a w).Prime := by
      rw [we]
      exact atBoundary (by omega)
    have hsle := Nat.le_of_dvd haw hsw
    have hr1 : r = 1 := by
      rcases (Nat.dvd_prime hwprime).mp hrd with one | same
      · exact one
      · omega
    have hh := hmin p hp.pos (fun i hi hlt => hpabs i hi (hlt.le.trans wceiling))
      (by rw [hr1]; exact one_dvd p)
    omega
  obtain ⟨t, ht, htw, htd⟩ := hearlier
  have hb : ∃ i, t < i ∧ ¬ p ∣ a i := ⟨w, htw, hnw⟩
  let u := Nat.find hb
  obtain ⟨htu, hnu⟩ : t < u ∧ ¬ p ∣ a u := Nat.find_spec hb
  have huw : u ≤ w := Nat.find_min' hb ⟨htw, hnw⟩
  have hud : p ∣ a (u - 1) := by
    by_cases he : u - 1 = t
    · rwa [he]
    · by_contra hn
      exact Nat.find_min hb (show u - 1 < u by omega) ⟨by omega, hn⟩
  have hu4 : 4 ≤ u + 1 := by
    have htp := Nat.le_of_dvd (a_pos ht) htd
    by_contra! h
    have he := early (show t ≤ 3 by omega)
    omega
  obtain ⟨d, _, _, ha, hdiv, _, hu_min, hu_gate⟩ := step hu4
  have hselect : d = p := by
    apply hu_gate p hp
    · rw [show u + 1 - 2 = u - 1 by omega]
      exact a_pos (by omega)
    · rwa [show u + 1 - 2 = u - 1 by omega]
    · rwa [show u + 1 - 1 = u by omega]
    · intro z hz hzd
      by_contra! he
      exact no_above (show u + 1 - 2 < w by omega) ⟨by omega, z, hz, he, hzd⟩
  have hle := hu_min p hp.pos (fun i hi hlt => hpabs i hi (by omega))
    (by simpa only [hselect] using dvd_refl p)
  have hdiv' : p ∣ a (u + 1) := by simpa only [hselect] using hdiv
  have hge := Nat.le_of_dvd ha hdiv'
  exact hpabs (u + 1) (by omega) (by omega) (le_antisymm hle hge)

theorem prime_order : OMA.R_oeis_a362631_R1.H2 := by
  intro i j hi hj hpi hpj hlt
  obtain ⟨k, hk, hkj, he⟩ := prime_appears_by hj hpi ⟨a j, hpj, hlt, dvd_refl _⟩
    (show j ≤ j by rfl) (fun _ => hpj)
  have eq := a_injective_pos hk hi he
  exact lt_of_le_of_ne (by simpa only [eq] using hkj)
    (fun same => (ne_of_lt hlt) (congrArg a same))

theorem prime_index_bound (p Q : ℕ) (hp : p.Prime) (hQ : Q.Prime) (hPQ : p < Q) :
    ∃ i : ℕ, 0 < i ∧ i ≤ p * (Q - 1) + 2 ∧ a i = p := by
  by_cases hp3 : p ≤ 3
  · have h := Nat.le_mul_of_pos_right p (show 0 < Q - 1 by have := hp.pos; omega)
    exact ⟨p, hp.pos, by omega, early hp3⟩
  · obtain ⟨j, s, hj, jBound, hprime, hbig, divides⟩ :=
      larger_prime_factor_by p Q (by omega) hQ hPQ
    obtain ⟨i, hi, iBound, eq⟩ := prime_appears_by hj hp ⟨s, hprime, hbig, divides⟩
      (show j ≤ j + 1 by omega) (fun h => (by omega : False).elim)
    exact ⟨i, hi, by omega, eq⟩

theorem primes_in_order_and_complete :
    (∀ p Q : ℕ, p.Prime → Q.Prime → p < Q →
      ∃ i : ℕ, 0 < i ∧ i ≤ p * (Q - 1) + 2 ∧ a i = p) ∧ OMA.R_oeis_a362631_R1.H2 :=
  ⟨prime_index_bound, prime_order⟩

theorem every_prime_occurs (p : ℕ) (hp : p.Prime) :
    ∃ i : ℕ, 0 < i ∧ a i = p := by
  obtain ⟨Q, hPQ, hQ⟩ := Nat.exists_infinite_primes (p + 1)
  obtain ⟨i, hi, _, eq⟩ := prime_index_bound p Q hp hQ (by omega)
  exact ⟨i, hi, eq⟩

/-- Before the first prime factor larger than `B`, a single director has already
selected all of its first `B` multiples. -/
theorem common_multiple_prefix (B Q : ℕ) (hB : 3 ≤ B) (hQ : Q.Prime) (hBQ : B < Q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ B ∧ ∀ k : ℕ, 0 < k → k ≤ B →
      ∃ i : ℕ, 0 < i ∧ i ≤ B * (Q - 1) ∧ a i = r * k := by
  classical
  obtain ⟨j, q, hj, hjle, hq, hBq, hqd⟩ := larger_prime_factor_by B Q hB hQ hBQ
  let above (i : ℕ) := 0 < i ∧ ∃ s : ℕ, s.Prime ∧ B < s ∧ s ∣ a i
  have candidate : above j := ⟨hj, q, hq, hBq, hqd⟩
  have existsAbove : ∃ i, above i := ⟨j, candidate⟩
  let w := Nat.find existsAbove
  obtain ⟨hw, s, hs, hBs, hsw⟩ : above w := Nat.find_spec existsAbove
  have hbound : w ≤ B * (Q - 1) + 1 := (Nat.find_min' existsAbove candidate).trans hjle
  have before {i : ℕ} (hi : i < w) : ¬ above i := Nat.find_min existsAbove hi
  have hw4 : 4 ≤ w := by
    by_contra! h
    have hle := Nat.le_of_dvd (a_pos hw) hsw
    have hsmall := early (show w ≤ 3 by omega)
    omega
  obtain ⟨r, hr, kind, haw, hrw, _, minimal, _⟩ := step hw4
  have hrB : r ≤ B := by
    rcases kind with rfl | ⟨hp, hpr⟩
    · omega
    · by_contra! h
      exact before (show w - 2 < w by omega) ⟨by omega, r, hp, h, hpr⟩
  have unused (i : ℕ) (hi : 0 < i) (hiw : i < w) : a i ≠ r * s := by
    intro he
    exact before hiw ⟨hi, s, hs, hBs, by rw [he]; exact dvd_mul_left s r⟩
  have product : a w = r * s := by
    apply le_antisymm (minimal (r * s) (Nat.mul_pos hr hs.pos) unused (dvd_mul_right r s))
    have hd : r * s ∣ a w := by
      rcases kind with rfl | ⟨hp, _⟩
      · simpa using hsw
      · refine (hp.coprime_iff_not_dvd.mpr ?_).mul_dvd_of_dvd_of_dvd hrw hsw
        intro divides
        rcases (Nat.dvd_prime hs).mp divides with h | h
        · exact hp.ne_one h
        · omega
    exact Nat.le_of_dvd haw hd
  refine ⟨r, hr, hrB, ?_⟩
  intro k hk hkB
  by_contra absent
  have missing (i : ℕ) (hi : 0 < i) (hiw : i < w) : a i ≠ r * k :=
    fun he => absent ⟨i, hi, by omega, he⟩
  have hmin := minimal (r * k) (Nat.mul_pos hr hk) missing (dvd_mul_right r k)
  rw [product] at hmin
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (hkB.trans_lt hBs) hr)) hmin

/-- The prefix of length `2 * (m*M)^2` contains the `M` distinct terms `r*m*k`. -/
theorem multiples_by (m M : ℕ) (hm : 0 < m) (hM : 0 < M) :
    ∃ r : ℕ, 0 < r ∧ ∀ k : ℕ, 0 < k → k ≤ M →
      ∃ i : ℕ, 0 < i ∧ i ≤ 2 * (m * M) ^ 2 ∧ a i = r * m * k := by
  have hBpos : 0 < m * M := Nat.mul_pos hm hM
  by_cases hB : 3 ≤ m * M
  · obtain ⟨Q, hQ, hBQ, hQle⟩ := Nat.exists_prime_lt_and_le_two_mul (m * M) hBpos.ne'
    obtain ⟨r, hr, _, present⟩ := common_multiple_prefix (m * M) Q hB hQ hBQ
    refine ⟨r, hr, ?_⟩
    intro k hk hkM
    obtain ⟨i, hi, hiBound, eq⟩ :=
      present (m * k) (Nat.mul_pos hm hk) (Nat.mul_le_mul_left m hkM)
    have bound : i ≤ 2 * (m * M) ^ 2 := calc
      i ≤ (m * M) * (Q - 1) := hiBound
      _ ≤ (m * M) * (2 * (m * M)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (m * M) ^ 2 := by ring
    exact ⟨i, hi, bound, by simpa only [Nat.mul_assoc] using eq⟩
  · refine ⟨1, by decide, ?_⟩
    intro k hk hkM
    have z : m * k ≤ m * M := Nat.mul_le_mul_left m hkM
    have hsmall : m * k ≤ 3 := by omega
    have bound : m * k ≤ 2 * (m * M) ^ 2 := calc
      m * k ≤ m * M := z
      _ = (m * M) * 1 := by simp
      _ ≤ (m * M) * (2 * (m * M)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (m * M) ^ 2 := by ring
    exact ⟨m * k, Nat.mul_pos hm hk, bound, by simpa only [one_mul] using early hsmall⟩

end A362631PrimeOrder

theorem OMA.solution : OMA.R_oeis_a362631_R1.H2 := A362631PrimeOrder.primes_in_order_and_complete.2
