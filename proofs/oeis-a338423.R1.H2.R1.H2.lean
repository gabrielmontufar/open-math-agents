import OMAReductions.R_oeis_a338423_R1_H2_R1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The coordinates and chord directions for the four sources of A338423. -/

namespace A338423Endpoints

open OMA.S_oeis_a338423

private noncomputable def phase (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private noncomputable def rayAngle {n : ℕ} (k : Fin n) : ℝ :=
  2 * Real.pi * (k.val : ℝ) / (n : ℝ)

private theorem phase_re (θ : ℝ) : (phase θ).re = Real.cos θ := by
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem phase_im (θ : ℝ) : (phase θ).im = Real.sin θ := by
  simp [phase, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private theorem phase_inj {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 2 * Real.pi)
    (hb₀ : 0 ≤ b) (hb₁ : b < 2 * Real.pi) (h : phase a = phase b) : a = b := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [phase_re] at hre
  simp only [phase_im] at him
  have hcos : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hre, him]
    simpa only [pow_two] using Real.cos_sq_add_sin_sq b
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (a - b)).mp hcos
  have hp : 0 < 2 * Real.pi := by positivity
  have h₀ : m ≤ 0 := by
    by_contra! hpos
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have bound := mul_le_mul_of_nonneg_right hm' hp.le
    linarith
  have h₁ : 0 ≤ m := by
    by_contra! hneg
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ (-1 : ℤ) by omega)
    have bound := mul_le_mul_of_nonneg_right hm' hp.le
    linarith
  have hzero : m = 0 := by omega
  simp [hzero] at hm
  linarith

private theorem rayAngle_bounds {n : ℕ} (k : Fin n) :
    0 ≤ rayAngle k ∧ rayAngle k < 2 * Real.pi := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · unfold rayAngle
    positivity
  · apply (div_lt_iff₀ hn).mpr
    exact mul_lt_mul_of_pos_left hk hp

private theorem source_injective : Function.Injective source := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [source, Complex.ext_iff] at h

private theorem source_normSq (j : Fin 4) : Complex.normSq (source j) = 1 := by
  fin_cases j <;> norm_num [source, Complex.normSq_apply]

private theorem source_ne_zero (j : Fin 4) : source j ≠ 0 := by
  intro h
  simpa [h] using source_normSq j

private theorem direction_phase {n : ℕ} (j : Fin 4) (k : Fin n) :
    direction j k = source j * phase (rayAngle k) := by
  simp only [direction, phase, rayAngle, mul_comm Complex.I]

private theorem direction_normSq {n : ℕ} (j : Fin 4) (k : Fin n) :
    Complex.normSq (direction j k) = 1 := by
  rw [direction_phase, Complex.normSq_mul, source_normSq, one_mul, Complex.normSq_apply,
    phase_re, phase_im]
  simpa only [pow_two] using Real.cos_sq_add_sin_sq (rayAngle k)

private theorem direction_injective {n : ℕ} (j : Fin 4) :
    Function.Injective (direction j : Fin n → ℂ) := by
  intro k l h
  simp only [direction_phase] at h
  have hphase := mul_left_cancel₀ (source_ne_zero j) h
  obtain ⟨hk₀, hk₁⟩ := rayAngle_bounds k
  obtain ⟨hl₀, hl₁⟩ := rayAngle_bounds l
  have hab := phase_inj hk₀ hk₁ hl₀ hl₁ hphase
  unfold rayAngle at hab
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
  have hx := mul_right_cancel₀ hn ((div_eq_div_iff hn hn).mp hab)
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  apply Fin.ext
  exact_mod_cast mul_left_cancel₀ hp hx

private def neighbor (j : Fin 4) (r : Fin 3) : Fin 4 :=
  ⟨(j.val + r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

private def chordOrder (r : Fin 3) : ℕ := r.val + 3

private noncomputable def chordAngle (r : Fin 3) : ℝ := (chordOrder r : ℝ) * Real.pi / 4

private noncomputable def chordLength (r : Fin 3) : ℝ :=
  if r.val = 1 then 2 else Real.sqrt 2

private def relativeChord (r : Fin 3) : ℂ :=
  match r.val with
  | 0 => -1 + Complex.I
  | 1 => -2
  | _ => -1 - Complex.I

private theorem neighbor_ne (j : Fin 4) (r : Fin 3) : neighbor j r ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  change (j.val + r.val + 1) % 4 = j.val at hv
  omega

private theorem neighbor_surjective (j i : Fin 4) (hne : i ≠ j) : ∃ r, neighbor j r = i := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  let d : ℕ := (i.val + 4 - j.val) % 4
  have hpos : 0 < d := by dsimp [d]; omega
  have hlt : d - 1 < 3 := by dsimp [d]; omega
  refine ⟨⟨d - 1, hlt⟩, Fin.ext ?_⟩
  change (j.val + (d - 1) + 1) % 4 = i.val
  dsimp [d] at *
  omega

private theorem relative_chord (j : Fin 4) (r : Fin 3) :
    source (neighbor j r) - source j = source j * relativeChord r := by
  fin_cases j <;> fin_cases r <;> apply Complex.ext <;>
    norm_num [source, neighbor, relativeChord, Complex.mul_re, Complex.mul_im]

private theorem chordAngle_bounds (r : Fin 3) :
    0 ≤ chordAngle r ∧ chordAngle r < 2 * Real.pi := by
  constructor <;> fin_cases r <;> norm_num [chordAngle, chordOrder] <;> linarith [Real.pi_pos]

private theorem chordLength_pos (r : Fin 3) : 0 < chordLength r := by
  unfold chordLength
  split <;> positivity

private theorem relative_chord_phase (r : Fin 3) :
    relativeChord r = (chordLength r : ℂ) * phase (chordAngle r) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ha₀ : chordAngle 0 = Real.pi - Real.pi / 4 := by
    norm_num [chordAngle, chordOrder]
    ring
  have ha₁ : chordAngle 1 = Real.pi := by
    norm_num [chordAngle, chordOrder]
  have ha₂ : chordAngle ⟨2, by decide⟩ = Real.pi / 4 + Real.pi := by
    norm_num [chordAngle, chordOrder]
    ring
  fin_cases r <;> apply Complex.ext <;>
    norm_num [ha₀, ha₁, ha₂, phase_re, phase_im, relativeChord, chordLength,
      Complex.mul_re, Complex.mul_im, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    nlinarith only [hs]

theorem chord_coordinates (j : Fin 4) (r : Fin 3) :
    source (neighbor j r) = source j +
      (chordLength r : ℂ) * (source j * phase (chordAngle r)) := by
  calc
    source (neighbor j r) = source (neighbor j r) - source j + source j := by ring
    _ = _ := by rw [relative_chord, relative_chord_phase]; ring

end A338423Endpoints

namespace A338423Endpoints

/-- The relative chord angles are 3, 4, and 5 eighths of a turn. -/
def chordIndices (n : ℕ) : Set (Fin n) :=
  {k | ∃ r : Fin 3, 8 * k.val = (r.val + 3) * n}

theorem chord_indices_ncard {n : ℕ} (hn : 0 < n) :
    (chordIndices n).ncard = (if n % 2 = 0 then 1 else 0) + (if n % 8 = 0 then 2 else 0) := by
  let allowed : Set (Fin 3) := {r | 8 ∣ (r.val + 3) * n}
  let index (r : Fin 3) : Fin n := ⟨((r.val + 3) * n) / 8, by
    have horder : r.val + 3 < 8 := by omega
    have hnum := Nat.mul_lt_mul_of_pos_right horder hn
    omega⟩
  have hindex (r : Fin 3) (hr : r ∈ allowed) : 8 * (index r).val = (r.val + 3) * n := by
    have hrem := Nat.mod_eq_zero_of_dvd hr
    change 8 * (((r.val + 3) * n) / 8) = (r.val + 3) * n
    omega
  have himage : chordIndices n = index '' allowed := by
    ext k
    constructor
    · rintro ⟨r, hr⟩
      have ha : r ∈ allowed := ⟨k.val, hr.symm⟩
      refine ⟨r, ha, Fin.ext ?_⟩
      have he := hindex r ha
      omega
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hindex r hr⟩
  have hinj : Set.InjOn index allowed := by
    intro r hr s hs heq
    have hmul : (r.val + 3) * n = (s.val + 3) * n := by
      rw [← hindex r hr, ← hindex s hs, heq]
    have horders := mul_right_cancel₀ hn.ne' hmul
    exact Fin.ext (by omega)
  rw [himage, hinj.ncard_image]
  by_cases h₈ : n % 8 = 0
  · have h₂ : n % 2 = 0 := by omega
    have hall : allowed = Set.univ := by
      ext r
      fin_cases r <;> simp [allowed, Nat.dvd_iff_mod_eq_zero] <;> omega
    simp [hall, h₂, h₈, Nat.card_eq_fintype_card]
  · by_cases h₂ : n % 2 = 0
    · have hmid : allowed = {1} := by
        ext r
        fin_cases r <;> simp [allowed, Nat.dvd_iff_mod_eq_zero] <;> omega
      simp [hmid, h₂, h₈]
    · have hempty : allowed = ∅ := by
        ext r
        fin_cases r <;> simp [allowed, Nat.dvd_iff_mod_eq_zero] <;> omega
      simp [hempty, h₂, h₈]

end A338423Endpoints

namespace A338423Endpoints

open OMA.S_oeis_a338423

private theorem phase_normSq (θ : ℝ) : Complex.normSq (phase θ) = 1 := by
  rw [Complex.normSq_apply, phase_re, phase_im]
  simpa only [pow_two] using Real.cos_sq_add_sin_sq θ

private theorem rayAngle_eq_chordAngle {n : ℕ} (k : Fin n) (r : Fin 3) :
    rayAngle k = chordAngle r ↔ 8 * k.val = (r.val + 3) * n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
  have hp : (Real.pi / 4 : ℝ) ≠ 0 := by positivity
  have hray : rayAngle k = (8 * (k.val : ℝ) / n) * (Real.pi / 4) := by
    unfold rayAngle
    ring
  have hchord : chordAngle r = (chordOrder r : ℝ) * (Real.pi / 4) := by
    unfold chordAngle
    ring
  rw [hray, hchord]
  constructor
  · intro h
    have hmul := (div_eq_iff hn).mp (mul_right_cancel₀ hp h)
    exact_mod_cast hmul
  · intro h
    have hmul : 8 * (k.val : ℝ) = (chordOrder r : ℝ) * (n : ℝ) := by exact_mod_cast h
    rw [(div_eq_iff hn).mpr hmul]

private theorem chord_hit_iff {n : ℕ} (j : Fin 4) (k : Fin n) (r : Fin 3)
    {t : ℝ} (ht : 0 < t) :
    source j + (t : ℂ) * direction j k = source (neighbor j r) ↔
      8 * k.val = (r.val + 3) * n ∧ t = chordLength r := by
  constructor
  · intro h
    have hscaled := add_left_cancel (h.trans (chord_coordinates j r))
    have hsquares : t ^ 2 = chordLength r ^ 2 := by
      simpa only [Complex.normSq_mul, Complex.normSq_ofReal, direction_normSq, source_normSq,
        phase_normSq, mul_one, pow_two] using congrArg Complex.normSq hscaled
    have hlen := (sq_eq_sq₀ ht.le (chordLength_pos r).le).mp hsquares
    refine ⟨(rayAngle_eq_chordAngle k r).mp ?_, hlen⟩
    rw [hlen, direction_phase] at hscaled
    have hlen' : (chordLength r : ℂ) ≠ 0 := by exact_mod_cast (chordLength_pos r).ne'
    have heq := mul_left_cancel₀ (source_ne_zero j) (mul_left_cancel₀ hlen' hscaled)
    obtain ⟨hk₀, hk₁⟩ := rayAngle_bounds k
    obtain ⟨hr₀, hr₁⟩ := chordAngle_bounds r
    exact phase_inj hk₀ hk₁ hr₀ hr₁ heq
  · rintro ⟨hk, rfl⟩
    rw [direction_phase, (rayAngle_eq_chordAngle k r).mpr hk, ← chord_coordinates j r]

private def hasHit {n : ℕ} (j : Fin 4) (k : Fin n) : Prop :=
  ∃ i : Fin 4, i ≠ j ∧ ∃ t : ℝ, 0 < t ∧ source j + (t : ℂ) * direction j k = source i

private theorem hasHit_iff {n : ℕ} {j : Fin 4} {k : Fin n} :
    hasHit j k ↔ k ∈ chordIndices n := by
  constructor
  · rintro ⟨i, hne, t, ht, h⟩
    obtain ⟨r, rfl⟩ := neighbor_surjective j i hne
    exact ⟨r, ((chord_hit_iff j k r ht).mp h).1⟩
  · rintro ⟨r, hr⟩
    refine ⟨neighbor j r, neighbor_ne j r, chordLength r, chordLength_pos r, ?_⟩
    exact (chord_hit_iff j k r (chordLength_pos r)).mpr ⟨hr, rfl⟩

private def reverse (r : Fin 3) : Fin 3 := ⟨2 - r.val, by omega⟩

private theorem neighbor_reverse (j : Fin 4) (r : Fin 3) :
    neighbor (neighbor j r) (reverse r) = j := by
  apply Fin.ext
  dsimp [neighbor, reverse]
  omega

private theorem length_reverse (r : Fin 3) : chordLength (reverse r) = chordLength r := by
  fin_cases r <;> rfl

private theorem reverse_ray {n : ℕ} {i j : Fin 4} {k : Fin n} {t : ℝ}
    (hne : i ≠ j) (ht : 0 < t) (hit : source j + (t : ℂ) * direction j k = source i) :
    ∃ l : Fin n, direction i l = -direction j k := by
  obtain ⟨r, rfl⟩ := neighbor_surjective j i hne
  obtain ⟨hk, rfl⟩ := (chord_hit_iff j k r ht).mp hit
  have hn := Nat.zero_lt_of_lt k.isLt
  have hprod : 0 < (r.val + 3) * n := Nat.mul_pos (by omega) hn
  have hkpos : 0 < k.val := by omega
  let l : Fin n := ⟨n - k.val, by omega⟩
  have horder : (reverse r).val + 3 = 8 - (r.val + 3) := by
    dsimp [reverse]
    omega
  have hl : 8 * l.val = ((reverse r).val + 3) * n := by
    change 8 * (n - k.val) = _
    rw [Nat.mul_sub, hk, horder, Nat.sub_mul]
  have back := (chord_hit_iff (neighbor j r) l (reverse r) (chordLength_pos _)).mpr ⟨hl, rfl⟩
  rw [neighbor_reverse, length_reverse] at back
  have nonzero : (chordLength r : ℂ) ≠ 0 := by exact_mod_cast (chordLength_pos r).ne'
  refine ⟨l, mul_left_cancel₀ nonzero ?_⟩
  linear_combination back + hit

private theorem ray_ne_zero {n : ℕ} (j : Fin 4) (k : Fin n) : direction j k ≠ 0 := by
  intro h
  simpa [h] using direction_normSq j k

private theorem param_injective (s u : ℂ) (hu : u ≠ 0) :
    Function.Injective (fun t : ℝ => s + (t : ℂ) * u) := by
  intro b c h
  exact_mod_cast mul_right_cancel₀ hu (add_left_cancel h)

private theorem short_trace {n : ℕ} (j : Fin 4) (k : Fin n) {t : ℝ}
    (ht : 0 ≤ t) (hlt : t < min 2 (Real.sqrt 2)) :
    source j + (t : ℂ) * direction j k ∈ trace j k := by
  refine ⟨t, ht, rfl, ?_⟩
  intro i u hne hu hut hhit
  obtain ⟨r, rfl⟩ := neighbor_surjective j i hne
  have heq := ((chord_hit_iff j k r hu).mp hhit).2
  have hmin : min 2 (Real.sqrt 2) ≤ chordLength r := by
    unfold chordLength
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith

private theorem forward_at_source {n : ℕ} (i j : Fin 4) (k : Fin n) {ε : ℝ}
    (hε : 0 < ε)
    (near : ∀ d : ℝ, 0 < d → d < ε → source i + (d : ℂ) * direction j k ∈ trace j k) :
    i = j := by
  by_contra hne
  obtain ⟨u, hu, hpoint, _⟩ := near (ε / 2) (by linarith) (by linarith)
  let t := u - ε / 2
  have center : source i = source j + (t : ℂ) * direction j k := by
    dsimp [t]
    push_cast at hpoint ⊢
    linear_combination hpoint
  have ht : 0 ≤ t := by
    by_contra! hneg
    let d := min (ε / 2) (-t / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hd' : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hbound : d ≤ -t / 2 := min_le_right _ _
    obtain ⟨v, hv, hpt, _⟩ := near d hd hd'
    have eq : source j + ((t + d : ℝ) : ℂ) * direction j k =
        source j + (v : ℂ) * direction j k := by
      push_cast
      linear_combination hpt - center
    have hparams := param_injective (source j) _ (ray_ne_zero j k) eq
    linarith
  have hpos : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    intro hzero
    exact hne (source_injective (by simpa [← hzero] using center))
  obtain ⟨v, hv, hpt, stops⟩ := near (ε / 2) (by linarith) (by linarith)
  have eq : source j + ((t + ε / 2 : ℝ) : ℂ) * direction j k =
      source j + (v : ℂ) * direction j k := by
    rw [Complex.ofReal_add, add_mul, ← add_assoc, ← center]
    exact hpt
  have hv' := param_injective (source j) _ (ray_ne_zero j k) eq
  exact stops i t hne hpos (by linarith) center.symm

private theorem backward_at_source {n : ℕ} (i j : Fin 4) (k : Fin n) {ε : ℝ}
    (hε : 0 < ε)
    (near : ∀ d : ℝ, 0 < d → d < ε → source i + (d : ℂ) * (-direction j k) ∈ trace j k) :
    ∃ l : Fin n, direction i l = -direction j k := by
  obtain ⟨t, ht, hp, _⟩ := near (ε / 2) (by linarith) (by linarith)
  have center : source j + ((t + ε / 2 : ℝ) : ℂ) * direction j k = source i := by
    rw [Complex.ofReal_add]
    linear_combination -hp
  have hpos : 0 < t + ε / 2 := by linarith
  have hne : i ≠ j := by
    intro hij
    have eq : source j + ((t + ε / 2 : ℝ) : ℂ) * direction j k =
        source j + ((0 : ℝ) : ℂ) * direction j k := by simpa [hij] using center
    have hparam := param_injective (source j) _ (ray_ne_zero j k) eq
    linarith
  exact reverse_ray hne hpos center

private def atSource (n : ℕ) : Set (ℂ × ℂ) :=
  let dirs : Set (ℂ × ℂ) :=
    {p | p.1 ∈ vertices n ∧ ∃ (j : Fin 4) (k : Fin n),
      let u := direction j k
      (p.2 = u ∨ p.2 = -u) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ t : ℝ, 0 < t → t < ε → p.1 + (t : ℂ) * p.2 ∈ trace j k}
  {p ∈ dirs | p.1 ∈ Set.range source}

private def openEnds (n : ℕ) : Set (ℂ × ℝ) :=
  {entry | ∃ (j : Fin 4) (k : Fin n),
    let u := direction j k
    (∀ (i : Fin 4) (t : ℝ), i ≠ j → 0 < t →
      source j + (t : ℂ) * u ≠ source i) ∧
    entry = (u, u.re * (source j).im - u.im * (source j).re)}

private noncomputable def startSignature {n : ℕ} (p : Fin 4 × Fin n) : ℂ × ℂ :=
  (source p.1, direction p.1 p.2)

private theorem atSource_image (n : ℕ) : atSource n = (@startSignature n) '' Set.univ := by
  ext p
  constructor
  · rintro ⟨⟨_, j, k, hdir, ε, hε, hnear⟩, i, hi⟩
    rcases hdir with hdir | hdir
    · rw [← hi, hdir] at hnear
      have hij := forward_at_source i j k hε hnear
      exact ⟨(j, k), Set.mem_univ _, Prod.ext (by simpa [startSignature, hij] using hi) hdir.symm⟩
    · rw [← hi, hdir] at hnear
      obtain ⟨l, hl⟩ := backward_at_source i j k hε hnear
      exact ⟨(i, l), Set.mem_univ _, Prod.ext hi (hl.trans hdir.symm)⟩
  · rintro ⟨⟨j, k⟩, -, rfl⟩
    refine ⟨⟨Or.inl ⟨j, rfl⟩, j, k, Or.inl rfl, min 2 (Real.sqrt 2), ?_, ?_⟩, j, rfl⟩
    · exact lt_min (by norm_num) (by positivity)
    · intro t ht hshort
      exact short_trace j k ht.le hshort

private theorem startSignature_injective (n : ℕ) :
    Function.Injective (startSignature : Fin 4 × Fin n → ℂ × ℂ) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have hij : i = j := source_injective (congrArg Prod.fst h)
  subst i
  exact Prod.ext rfl (direction_injective j (congrArg Prod.snd h))

private def blocked (n : ℕ) : Set (Fin 4 × Fin n) := Set.univ ×ˢ chordIndices n

private theorem free_iff {n : ℕ} {j : Fin 4} {k : Fin n} :
    (j, k) ∈ (blocked n)ᶜ ↔
      ∀ (i : Fin 4) (t : ℝ), i ≠ j → 0 < t → source j + (t : ℂ) * direction j k ≠ source i := by
  constructor
  · intro h i t hi ht hhit
    exact h ⟨Set.mem_univ _, hasHit_iff.mp ⟨i, hi, t, ht, hhit⟩⟩
  · intro h hblocked
    obtain ⟨i, hi, t, ht, hhit⟩ := hasHit_iff.mpr hblocked.2
    exact h i t hi ht hhit

private noncomputable def endSignature {n : ℕ} (p : Fin 4 × Fin n) : ℂ × ℝ :=
  let u := direction p.1 p.2
  (u, u.re * (source p.1).im - u.im * (source p.1).re)

private theorem openEnds_image (n : ℕ) : openEnds n = endSignature '' (blocked n)ᶜ := by
  ext entry
  constructor
  · rintro ⟨j, k, hfree, he⟩
    exact ⟨(j, k), free_iff.mpr hfree, he.symm⟩
  · rintro ⟨⟨j, k⟩, hfree, rfl⟩
    exact ⟨j, k, free_iff.mp hfree, rfl⟩

private theorem parallel_parameter {w u : ℂ} (hn : Complex.normSq u = 1)
    (hd : u.re * w.im - u.im * w.re = 0) :
    w = ((u.re * w.re + u.im * w.im : ℝ) : ℂ) * u := by
  rw [Complex.normSq_apply] at hn
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination -w.re * hn - u.im * hd
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    linear_combination -w.im * hn + u.re * hd

private theorem endSignature_injOn (n : ℕ) : Set.InjOn endSignature (blocked n)ᶜ := by
  rintro ⟨j, k⟩ hp ⟨i, l⟩ hq he
  have hu : direction j k = direction i l := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  let u := direction j k
  change u.re * (source j).im - u.im * (source j).re =
    (direction i l).re * (source i).im - (direction i l).im * (source i).re at hs
  rw [← hu] at hs
  let w := source i - source j
  have hd : u.re * w.im - u.im * w.re = 0 := by
    dsimp only [w]
    rw [Complex.sub_im, Complex.sub_re]
    linear_combination -hs
  let t : ℝ := u.re * w.re + u.im * w.im
  have hparam : w = (t : ℂ) * u := parallel_parameter (direction_normSq j k) hd
  have hcenter : source i = source j + (t : ℂ) * u := by
    dsimp only [w] at hparam
    linear_combination hparam
  have hij : i = j := by
    by_contra hne
    rcases lt_trichotomy t 0 with hneg | hz | hpos
    · apply (free_iff.mp hq) j (-t) (fun h => hne h.symm) (by linarith)
      rw [← hu, Complex.ofReal_neg]
      linear_combination hcenter
    · exact hne (source_injective (by simpa [hz] using hcenter))
    · exact (free_iff.mp hp) i t hne hpos hcenter.symm
  subst i
  exact Prod.ext rfl (direction_injective j hu)

theorem endpoint_census {n : ℕ} (hn : 0 < n) :
    ((openEnds n).ncard : ℤ) + ((atSource n).ncard : ℤ) =
      8 * (n : ℤ) - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0) := by
  have htotal : Nat.card (Fin 4 × Fin n) = 4 * n := by
    simp [Nat.card_eq_fintype_card]
  have hstart : (atSource n).ncard = 4 * n := by
    rw [atSource_image, Set.ncard_image_of_injective _ (startSignature_injective n),
      Set.ncard_univ, htotal]
  have hblocked : (blocked n).ncard =
      4 * ((if n % 2 = 0 then 1 else 0) + (if n % 8 = 0 then 2 else 0)) := by
    rw [blocked, Set.ncard_prod, Set.ncard_univ, chord_indices_ncard hn]
    simp [Nat.card_eq_fintype_card]
  have hsplit := Set.ncard_add_ncard_compl (blocked n)
  rw [hblocked, htotal] at hsplit
  rw [hstart, openEnds_image, (endSignature_injOn n).ncard_image]
  split_ifs at hsplit ⊢ <;> omega

end A338423Endpoints

theorem OMA.solution : OMA.R_oeis_a338423_R1_H2_R1.H2 := by
  intro n hlo hhi
  have hn : 0 < n := by omega
  exact A338423Endpoints.endpoint_census hn
