import OMAStatements.S_oeis_a067348

namespace HexagonalCarry

def NoCarry (p z : Nat) : Prop :=
  ∀ j : Nat, 0 < j → 2 * (z % (p ^ j)) < p ^ j

theorem noCarry_mul_base {p z : Nat} (hp : 0 < p) (safe : NoCarry p z) :
    NoCarry p (p * z) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      simpa [Nat.mod_eq_zero_of_dvd (show p ∣ p * z from ⟨z, rfl⟩)] using hp
    | succ j =>
      have scaled := Nat.mul_lt_mul_of_pos_left (safe (j + 1) (by omega)) hp
      rw [Nat.pow_succ p (j + 1), Nat.mul_comm (p ^ (j + 1)) p, Nat.mul_mod_mul_left]
      rwa [← Nat.mul_assoc 2 p, Nat.mul_comm 2 p, Nat.mul_assoc]

theorem noCarry_of_three {p z : Nat} (hp : 0 < p) (high : 2 * z < p ^ 4)
    (first : 2 * (z % p) < p) (second : 2 * (z % (p ^ 2)) < p ^ 2)
    (third : 2 * (z % (p ^ 3)) < p ^ 3) :
    NoCarry p z := by
  intro j hj
  by_cases h : 4 ≤ j
  · have m := Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right hp h)
    have small : z < p ^ j := by omega
    rwa [Nat.mod_eq_of_lt small]
  · have cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl | rfl | rfl
    · simpa using first
    · exact second
    · exact third

def windowQuotient (p t r : Nat) : Nat :=
  (p * t + r) * (2 * (p * (p * t + r)) - 1)

private theorem window_remainder {p t r : Nat} (hp : 0 < p) (hr : r < p)
    (hrpos : 0 < r) :
    windowQuotient p t r % p = p - r := by
  let a := p * t + r
  let u := windowQuotient p t r
  have apos : 0 < a := by
    change 0 < p * t + r
    omega
  have ha : a % p = r := by
    change (p * t + r) % p = r
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hr]
  have ep : 1 ≤ 2 * (p * a) := by
    have h := Nat.mul_pos hp apos
    omega
  have add : u + a = p * (a * (2 * a)) := by
    change a * (2 * (p * a) - 1) + a = p * (a * (2 * a))
    calc
      _ = a * ((2 * (p * a) - 1) + 1) := by
        simpa only [Nat.mul_one] using (Nat.mul_add a (2 * (p * a) - 1) 1).symm
      _ = a * (2 * (p * a)) := by rw [Nat.sub_add_cancel ep]
      _ = p * (a * (2 * a)) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have reduced : (u % p + r) % p = 0 := by
    rw [← ha, ← Nat.add_mod, add, Nat.mul_mod_right]
  have bound := Nat.mod_lt u hp
  have quo : (u % p + r) / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have rep := Nat.mod_add_div (u % p + r) p
  rw [reduced, Nat.zero_add] at rep
  have one : (u % p + r) / p = 1 := by
    by_cases hz : (u % p + r) / p = 0
    · have zero : u % p + r = 0 := by simpa only [hz, Nat.mul_zero] using rep.symm
      omega
    · generalize (u % p + r) / p = q at quo hz ⊢
      omega
  rw [one, Nat.mul_one] at rep
  change u % p = p - r
  omega

theorem window_no_carry {X p t r : Nat} (hp : 0 < p) (hr : r < p) (half : p < 2 * r)
    (fits : p * (p * t + r) ≤ X) (high : 4 * X * X < p ^ 5)
    (second : 2 * (windowQuotient p t r % (p ^ 2)) < p ^ 2)
    (third : 2 * (windowQuotient p t r % (p ^ 3)) < p ^ 3) :
    NoCarry p ((p * (p * t + r)) * (2 * (p * (p * t + r)) - 1)) := by
  let k := p * (p * t + r)
  let u := windowQuotient p t r
  have factor : k * (2 * k - 1) = p * u := Nat.mul_assoc _ _ _
  have low : 2 * (u % p) < p := by
    change 2 * (windowQuotient p t r % p) < p
    rw [window_remainder hp hr (by omega)]
    omega
  change k ≤ X at fits
  have part := Nat.mul_le_mul fits (show 2 * k - 1 ≤ 2 * X by omega)
  have bounded : p * (2 * u) ≤ 4 * X * X := by
    have h := Nat.mul_le_mul_left 2 part
    rw [factor, Nat.mul_left_comm 2 p u] at h
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, show 2 * 2 = 4 by decide] using h
  have limit := Nat.lt_of_le_of_lt bounded high
  rw [show p ^ 5 = p * p ^ 4 from (Nat.pow_succ p 4).trans (Nat.mul_comm _ _)] at limit
  have h := Nat.lt_of_mul_lt_mul_left limit
  change NoCarry p (k * (2 * k - 1))
  rw [factor]
  exact noCarry_mul_base hp (noCarry_of_three hp h low second third)

theorem three_large_coprime_divisors_impossible {X k B p q r : Nat}
    (kpos : 0 < k) (fits : k ≤ X) (large : X < B ^ 3)
    (hp : B ≤ p) (hq : B ≤ q) (hr : B ≤ r)
    (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r)
    (pd : p ∣ k) (qd : q ∣ k) (rd : r ∣ k) : False := by
  have pair := pq.mul_dvd_of_dvd_of_dvd pd qd
  have coprime : (p * q).Coprime r := (pr.symm.mul_right qr.symm).symm
  have triple := coprime.mul_dvd_of_dvd_of_dvd pair rd
  have upper := Nat.le_of_dvd kpos triple
  have lower : B ^ 3 ≤ (p * q) * r := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr
  omega

private theorem filter_partition {α : Type} (test : α → Bool) (items : List α) :
    (items.filter test).length + (items.filter fun a => !test a).length = items.length := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    cases h : test item <;> simp [h] <;> omega

private theorem twice_of_fibers (items : List (Nat × Nat)) (keys : List Nat)
    (covered : ∀ a ∈ items, a.2 ∈ keys)
    (fibers : ∀ k ∈ keys, (items.filter fun a => a.2 == k).length ≤ 2) :
    items.length ≤ 2 * keys.length := by
  induction keys generalizing items with
  | nil =>
    cases items with
    | nil => simp
    | cons a as => exact False.elim (by simpa using covered a (by simp))
  | cons key keys ih =>
    let rest := items.filter fun a => !(a.2 == key)
    have belongs (a : Nat × Nat) (h : a ∈ rest) : a.2 ∈ keys := by
      obtain ⟨inItems, different⟩ := List.mem_filter.mp h
      rcases List.mem_cons.mp (covered a inItems) with same | inKeys
      · simp [same] at different
      · exact inKeys
    have lengths (k : Nat) (hk : k ∈ keys) :
        (rest.filter fun a => a.2 == k).length ≤ 2 := by
      have restr := List.length_filter_le (fun a : Nat × Nat => !(a.2 == key))
        (items.filter fun a => a.2 == k)
      have swapped :
          rest.filter (fun a => a.2 == k) =
            (items.filter fun a => a.2 == k).filter (fun a => !(a.2 == key)) := by
        simp only [rest, List.filter_filter, Bool.and_comm]
      rw [swapped]
      exact Nat.le_trans restr (fibers k (by simp [hk]))
    have remaining := ih rest belongs lengths
    have here := fibers key (by simp)
    have split := filter_partition (fun a : Nat × Nat => a.2 == key) items
    change _ + rest.length = items.length at split
    simp only [List.length_cons]
    omega

theorem certificates_le_twice (X B : Nat) (large : X < B ^ 3)
    (items : List (Nat × Nat)) (exceptions : List Nat) (distinct : items.Nodup)
    (valid : ∀ a ∈ items, B ≤ a.1 ∧ 0 < a.2 ∧ a.2 ≤ X ∧ a.1 ∣ a.2 ∧ a.2 ∈ exceptions)
    (coprime : ∀ a ∈ items, ∀ b ∈ items, a.1 ≠ b.1 → a.1.Coprime b.1) :
    items.length ≤ 2 * exceptions.length := by
  apply twice_of_fibers items exceptions (fun a ha => (valid a ha).2.2.2.2)
  intro k _
  let same := items.filter fun a => a.2 == k
  change same.length ≤ 2
  apply Nat.le_of_not_gt
  intro tooMany
  have members (a : Nat × Nat) (h : a ∈ same) : a ∈ items ∧ a.2 = k := by
    have info := List.mem_filter.mp h
    exact ⟨info.1, beq_iff_eq.mp info.2⟩
  have nodup : same.Nodup := distinct.filter _
  let a := same[0]'(by omega)
  let b := same[1]'(by omega)
  let c := same[2]'(by omega)
  have ha := members a (by exact List.getElem_mem (by omega))
  have hb := members b (by exact List.getElem_mem (by omega))
  have hc := members c (by exact List.getElem_mem (by omega))
  have ne := List.pairwise_iff_getElem.mp nodup
  have ab : a.1 ≠ b.1 := by
    intro h
    exact ne 0 1 (by omega) (by omega) (by decide) (Prod.ext h (ha.2.trans hb.2.symm))
  have ac : a.1 ≠ c.1 := by
    intro h
    exact ne 0 2 (by omega) (by omega) (by decide) (Prod.ext h (ha.2.trans hc.2.symm))
  have bc : b.1 ≠ c.1 := by
    intro h
    exact ne 1 2 (by omega) (by omega) (by decide) (Prod.ext h (hb.2.trans hc.2.symm))
  obtain ⟨aLarge, kPos, kFits, aDiv, _⟩ := valid a ha.1
  obtain ⟨bLarge, _, _, bDiv, _⟩ := valid b hb.1
  obtain ⟨cLarge, _, _, cDiv, _⟩ := valid c hc.1
  rw [ha.2] at kPos kFits aDiv
  rw [hb.2] at bDiv
  rw [hc.2] at cDiv
  exact three_large_coprime_divisors_impossible kPos kFits large aLarge bLarge cLarge
    (coprime a ha.1 b hb.1 ab) (coprime a ha.1 c hc.1 ac) (coprime b hb.1 c hc.1 bc)
    aDiv bDiv cDiv


end HexagonalCarry

namespace HexagonalResidueOrbit

def orbit (m a s j : Nat) : Nat := (a + j * s) % m

private theorem orbit_step (m a s j : Nat) :
    orbit m a s (j + 1) = (orbit m a s j + s) % m := by
  unfold orbit
  rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_mod (a + j * s) s m,
    Nat.add_mod ((a + j * s) % m) s m, Nat.mod_mod]

private theorem orbit_shift (m a s j i : Nat) :
    orbit m a s (j + i) = orbit m (orbit m a s j) s i := by
  unfold orbit
  rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_mod (a + j * s) (i * s) m,
    Nat.add_mod ((a + j * s) % m) (i * s) m, Nat.mod_mod]

theorem hits_lower_half {m s L : Nat} (mPos : 0 < m) (step : s < m)
    (forwardSpan : m ≤ 2 * L * s) (backwardSpan : m ≤ 2 * L * (m - s)) (a : Nat) :
    ∃ j ≤ L, 2 * orbit m a s j < m := by
  classical
  by_cases yes : ∃ j ≤ L, 2 * orbit m a s j < m
  · exact yes
  exfalso
  have bad (j : Nat) (hj : j ≤ L) : m ≤ 2 * orbit m a s j :=
    Nat.le_of_not_gt (fun good => yes ⟨j, hj, good⟩)
  have inside (j : Nat) : orbit m a s j < m := Nat.mod_lt _ mPos
  by_cases half : 2 * s ≤ m
  · have forward (j : Nat) (hj : j < L) :
      orbit m a s (j + 1) = orbit m a s j + s := by
      rw [orbit_step]
      by_cases wraps : m ≤ orbit m a s j + s
      · have short : orbit m a s j + s - m < m := by have h := inside j; omega
        have eq : (orbit m a s j + s) % m = orbit m a s j + s - m := by
          rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt short]
        have next := bad (j + 1) (by omega)
        rw [orbit_step, eq] at next
        have h := inside j
        omega
      · exact Nat.mod_eq_of_lt (by omega)
    have advance (j : Nat) (hj : j ≤ L) :
        orbit m a s j = orbit m a s 0 + j * s := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [forward j (by omega), ih (by omega), Nat.succ_mul, Nat.add_assoc]
    have last := advance L (Nat.le_refl _)
    have first := bad 0 (Nat.zero_le _)
    have h := inside L
    rw [Nat.mul_assoc] at forwardSpan
    omega
  · let d := m - s
    have back (j : Nat) (hj : j < L) :
        orbit m a s j = orbit m a s (j + 1) + d := by
      have h := inside j
      have first := bad j (by omega)
      have wraps : m ≤ orbit m a s j + s := by omega
      have short : orbit m a s j + s - m < m := by omega
      rw [orbit_step, Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt short]
      change orbit m a s j = orbit m a s j + s - m + (m - s)
      omega
    have retreat (j : Nat) (hj : j ≤ L) :
        orbit m a s 0 = orbit m a s j + j * d := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ih (by omega), back j (by omega), Nat.succ_mul]
        omega
    have first := retreat L (Nat.le_refl _)
    have last := bad L (Nat.le_refl _)
    have h := inside 0
    rw [Nat.mul_assoc] at backwardSpan
    change m ≤ 2 * (L * d) at backwardSpan
    omega

theorem block_certificates {m s : Nat} (mPos : 0 < m) (step : s < m)
    (forward : m ≤ 32 * s) (backward : m ≤ 32 * (m - s)) (a H : Nat) :
    ∃ hits : List Nat, hits.Nodup ∧ hits.length = H / 32 ∧
      ∀ t ∈ hits, t < H ∧ 2 * orbit m a s t < m := by
  classical
  have inBlock (j : Nat) :
      ∃ i ≤ 16, 2 * orbit m a s (32 * j + i) < m := by
    obtain ⟨i, hi, safe⟩ :=
      hits_lower_half (L := 16) mPos step forward backward (orbit m a s (32 * j))
    exact ⟨i, hi, by rwa [orbit_shift]⟩
  let offset (j : Nat) := Classical.choose (inBlock j)
  let hit (j : Nat) := 32 * j + offset j
  have offsetSmall (j : Nat) : offset j ≤ 16 := (Classical.choose_spec (inBlock j)).1
  have recover (j : Nat) : hit j / 32 = j := by
    change (32 * j + offset j) / 32 = j
    have h := offsetSmall j
    omega
  have different (j k : Nat) (h : j ≠ k) : hit j ≠ hit k := by
    intro eq
    have eq' := congrArg (· / 32) eq
    rw [recover j, recover k] at eq'
    exact h eq'
  refine ⟨(List.range (H / 32)).map hit, ?_, by simp, ?_⟩
  · exact List.pairwise_map.mpr ((List.nodup_range).imp (fun h => different _ _ h))
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have inRange := List.mem_range.mp hj
    have bound := offsetSmall j
    refine ⟨?_, (Classical.choose_spec (inBlock j)).2⟩
    change 32 * j + offset j < H
    omega

private theorem quotient_add {p a : Nat} (pPos : 0 < p) (aPos : 0 < a) :
    a * (2 * (p * a) - 1) + a = 2 * p * a * a := by
  have enough : 1 ≤ 2 * (p * a) := by
    have h := Nat.mul_pos pPos aPos
    omega
  calc
    _ = a * ((2 * (p * a) - 1) + 1) := by
      simpa only [Nat.mul_one] using (Nat.mul_add a (2 * (p * a) - 1) 1).symm
    _ = a * (2 * (p * a)) := by rw [Nat.sub_add_cancel enough]
    _ = _ := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem quotient_residue {p r t : Nat} (pPos : 0 < p) (rPos : 0 < r) :
    ((p * t + r) * (2 * (p * (p * t + r)) - 1)) % (p ^ 3) =
      orbit (p ^ 3) (r * (2 * (p * r) - 1)) ((4 * p * p * r - p) % (p ^ 3)) t := by
  let a := p * t + r
  let initial := r * (2 * (p * r) - 1)
  let step := 4 * p * p * r - p
  have aPos : 0 < a := by
    change 0 < p * t + r
    omega
  have enough : p ≤ 4 * p * p * r := by
    have h := Nat.mul_pos (Nat.mul_pos (show 0 < 4 by decide) pPos) rPos
    have prod := Nat.mul_le_mul_left p (show 1 ≤ 4 * p * r from h)
    simpa only [Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using prod
  have stepAdd : step + p = 4 * p * p * r := Nat.sub_add_cancel enough
  have initAdd : initial + r = 2 * p * r * r := quotient_add pPos rPos
  have thisCross :
      t * (4 * p * p * r) = 2 * p * p * r * t + 2 * p * p * r * t := by
    calc
      _ = 4 * (p * p * r * t) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 2 * (p * p * r * t) + 2 * (p * p * r * t) := by omega
      _ = _ := by simp only [Nat.mul_assoc]
  have expanded : 2 * p * a * a =
      p ^ 3 * (2 * (t * t)) + (t * (4 * p * p * r)) + 2 * p * r * r := by
    rw [thisCross]
    simp only [a, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
  have joined :
      p ^ 3 * (2 * (t * t)) + (initial + t * step) + a = 2 * p * a * a := by
    calc
      _ = p ^ 3 * (2 * (t * t)) + (t * step + t * p) + (initial + r) := by
        simp only [a, Nat.mul_comm p t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = _ := by rw [← Nat.mul_add, stepAdd, initAdd, ← expanded]
  have poly : a * (2 * (p * a) - 1) = p ^ 3 * (2 * (t * t)) + (initial + t * step) :=
    Nat.add_right_cancel ((quotient_add pPos aPos).trans joined.symm)
  change (a * (2 * (p * a) - 1)) % (p ^ 3) = orbit (p ^ 3) initial (step % (p ^ 3)) t
  rw [poly, Nat.add_mod (p ^ 3 * _) _, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  unfold orbit
  rw [Nat.add_mod initial (t * step), Nat.add_mod initial (t * (step % (p ^ 3))),
    Nat.mul_mod t (step % (p ^ 3)), Nat.mod_mod, ← Nat.mul_mod t step]

theorem third_digit_certificates {p r : Nat} (pPos : 0 < p) (rPos : 0 < r)
    (forward : p ^ 3 ≤ 32 * ((4 * p * p * r - p) % (p ^ 3)))
    (backward : p ^ 3 ≤ 32 * (p ^ 3 - ((4 * p * p * r - p) % (p ^ 3))))
    (H : Nat) :
    ∃ hits : List Nat, hits.Nodup ∧ hits.length = H / 32 ∧ ∀ t ∈ hits,
      t < H ∧ 2 * (((p * t + r) * (2 * (p * (p * t + r)) - 1)) % (p ^ 3)) < p ^ 3 := by
  have mPos : 0 < p ^ 3 := Nat.pow_pos pPos
  obtain ⟨hits, uniq, count, h⟩ :=
    block_certificates mPos (Nat.mod_lt _ mPos) forward backward (r * (2 * (p * r) - 1)) H
  refine ⟨hits, uniq, count, ?_⟩
  intro t ht
  rw [quotient_residue pPos rPos]
  exact h t ht

private theorem shifted_square_remainder {p r t : Nat} (two : 2 < p) (hr : r < p) :
    (2 * (p * t + r) * (p * t + r)) % p = (2 * r * r) % p := by
  let a := p * t + r
  have eq : a % p = r := by
    change (p * t + r) % p = r
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hr]
  change (2 * a * a) % p = (2 * r * r) % p
  rw [Nat.mul_mod (2 * a) a, Nat.mul_mod 2 a, eq, Nat.mod_eq_of_lt two]
  rw [Nat.mul_mod (2 * r) r, Nat.mod_eq_of_lt hr]

theorem second_digit_certificate {p r t : Nat} (two : 2 < p) (hr : r < p) (rPos : 0 < r)
    (short : 64 * (t + 1) ≤ p)
    (lower : p ≤ 32 * ((2 * r * r) % p))
    (upper : 32 * ((2 * r * r) % p) ≤ 15 * p) :
    2 * (((p * t + r) * (2 * (p * (p * t + r)) - 1)) % (p ^ 2)) < p ^ 2 := by
  let a := p * t + r
  let z := (2 * r * r) % p
  let u := a * (2 * (p * a) - 1)
  have pPos : 0 < p := by omega
  have aPos : 0 < a := by change 0 < p * t + r; omega
  change p ≤ 32 * z at lower
  change 32 * z ≤ 15 * p at upper
  have enough : a ≤ p * z := by
    have tz : t + 1 ≤ z := by omega
    have h := Nat.mul_le_mul_left p tz
    rw [Nat.mul_add, Nat.mul_one] at h
    change p * t + r ≤ p * z
    omega
  have half : 2 * z < p := by omega
  have doubled : 2 * (p * z) < p ^ 2 := by
    have h := Nat.mul_lt_mul_of_pos_left half pPos
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using h
  have square : (2 * a * a) % p = z := shifted_square_remainder two hr
  let q := (2 * a * a) / p
  have split : p ^ 2 * q + p * z = 2 * p * a * a := by
    have eq := Nat.mod_add_div (2 * a * a) p
    rw [square] at eq
    have h := congrArg (p * ·) eq
    simpa only [q, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm, Nat.add_comm] using h
  have rep : u = p ^ 2 * q + (p * z - a) := by
    have join : u + a = (p ^ 2 * q + (p * z - a)) + a := by
      rw [Nat.add_assoc, Nat.sub_add_cancel enough, split]
      exact quotient_add pPos aPos
    exact Nat.add_right_cancel join
  have less : 2 * (p * z - a) < p ^ 2 := by omega
  have less' : p * z - a < p ^ 2 := by omega
  change 2 * (u % (p ^ 2)) < p ^ 2
  rw [rep, Nat.add_mod (p ^ 2 * q) (p * z - a), Nat.mul_mod_right,
    Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt less']
  exact less


end HexagonalResidueOrbit

namespace HexagonalElementary

structure Eligible (p r : Nat) : Prop where
  below : r < p
  upperHalf : p < 2 * r
  squareLower : p ≤ 32 * ((2 * r * r) % p)
  squareUpper : 32 * ((2 * r * r) % p) ≤ 15 * p
  forward : p ^ 3 ≤ 32 * ((4 * p * p * r - p) % (p ^ 3))
  backward : p ^ 3 ≤ 32 * (p ^ 3 - ((4 * p * p * r - p) % (p ^ 3)))

def Certificate (p X k : Nat) : Prop :=
  0 < k ∧ k ≤ X ∧ p ∣ k ∧ HexagonalCarry.NoCarry p (k * (2 * k - 1))

theorem per_root_certificates {X p H r : Nat} (two : 2 < p) (fits : p ^ 2 * H ≤ X)
    (high : 4 * X * X < p ^ 5) (short : 64 * H ≤ p) (eligible : Eligible p r) :
    ∃ indices : List Nat, indices.Nodup ∧ indices.length = H / 32 ∧
      ∀ k ∈ indices, Certificate p X k ∧ (k / p) % p = r := by
  have hp : 0 < p := by omega
  have hr : 0 < r := by have h := eligible.upperHalf; omega
  obtain ⟨times, timeDistinct, count, members⟩ :=
    HexagonalResidueOrbit.third_digit_certificates hp hr eligible.forward eligible.backward H
  let index (t : Nat) := p * (p * t + r)
  have injective (t u : Nat) (neq : t ≠ u) : index t ≠ index u := by
    intro equal
    have inner := Nat.eq_of_mul_eq_mul_left hp equal
    exact neq (Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel inner))
  refine ⟨times.map index, List.pairwise_map.mpr (timeDistinct.imp (fun h => injective _ _ h)),
    by simpa using count, ?_⟩
  intro k hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
  obtain ⟨tSmall, third⟩ := members t ht
  have allowed := Nat.le_trans (Nat.mul_le_mul_left 64 (show t + 1 ≤ H by omega)) short
  have second :=
    HexagonalResidueOrbit.second_digit_certificate two eligible.below hr allowed
      eligible.squareLower eligible.squareUpper
  have range : index t ≤ X := by
    have ra := eligible.below
    have inner : p * t + r ≤ p * H := by
      have hb := Nat.mul_le_mul_left p (show t + 1 ≤ H by omega)
      rw [Nat.mul_add, Nat.mul_one] at hb
      omega
    have plus := Nat.mul_le_mul_left p inner
    exact Nat.le_trans plus (by simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
      Nat.mul_assoc] using fits)
  have pos : 0 < index t := Nat.mul_pos hp (by omega)
  have carry := HexagonalCarry.window_no_carry hp eligible.below eligible.upperHalf
    range high second third
  have remainder : (index t / p) % p = r := by
    change (p * (p * t + r) / p) % p = r
    have small := eligible.below
    rw [Nat.mul_div_cancel_left _ hp, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small]
  exact ⟨⟨pos, range, ⟨p * t + r, rfl⟩, carry⟩, remainder⟩

private theorem per_roots_certificates {X p H : Nat} (two : 2 < p) (fits : p ^ 2 * H ≤ X)
    (high : 4 * X * X < p ^ 5) (short : 64 * H ≤ p) (roots : List Nat)
    (uniq : roots.Nodup) (valid : ∀ r ∈ roots, Eligible p r) :
    ∃ indices : List Nat, indices.Nodup ∧ indices.length = roots.length * (H / 32) ∧
      ∀ k ∈ indices, Certificate p X k ∧ (k / p) % p ∈ roots := by
  induction roots with
  | nil => exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨fresh, uniq'⟩ := List.nodup_cons.mp uniq
    obtain ⟨first, firstUnique, firstCount, firstInfo⟩ :=
      per_root_certificates two fits high short (valid r (by simp))
    obtain ⟨rest, restUnique, restCount, restInfo⟩ :=
      ih uniq' (fun s hs => valid s (by simp [hs]))
    have disjoint (k : Nat) (hk : k ∈ first) (j : Nat) (hj : j ∈ rest) : k ≠ j := by
      intro eq
      subst j
      have h := (restInfo k hj).2
      rw [(firstInfo k hk).2] at h
      exact fresh h
    refine ⟨first ++ rest, List.pairwise_append.mpr ⟨firstUnique, restUnique, disjoint⟩, ?_, ?_⟩
    · rw [List.length_append, firstCount, restCount, List.length_cons, Nat.succ_mul, Nat.add_comm]
    · intro k hk
      rcases List.mem_append.mp hk with h | h
      · obtain ⟨cert, root⟩ := firstInfo k h
        exact ⟨cert, List.mem_cons.mpr (Or.inl root)⟩
      · obtain ⟨cert, root⟩ := restInfo k h
        exact ⟨cert, List.mem_cons.mpr (Or.inr root)⟩

theorem per_prime_certificates {X p : Nat} (two : 2 < p) (high : 4 * X * X < p ^ 5)
    (time : 32 ≤ X / (p ^ 2)) (short : 64 * (X / (p ^ 2)) ≤ p)
    (roots : List Nat) (uniq : roots.Nodup) (valid : ∀ r ∈ roots, Eligible p r)
    (rootMass : p ≤ 32 * roots.length) :
    ∃ indices : List Nat, indices.Nodup ∧ X ≤ 4096 * p * indices.length ∧
      ∀ k ∈ indices, Certificate p X k := by
  let H := X / (p ^ 2)
  have hp : 0 < p := by omega
  have hPos : 0 < p ^ 2 := Nat.pow_pos hp
  have fits : p ^ 2 * H ≤ X := Nat.mul_div_le _ _
  have xBound : X ≤ 2 * (p ^ 2 * H) := by
    have extra := Nat.mod_lt X hPos
    have expand := Nat.mod_add_div X (p ^ 2)
    have more := Nat.mul_le_mul_left (p ^ 2) (show 1 ≤ H from Nat.le_trans (by decide) time)
    rw [Nat.mul_one] at more
    change X % p ^ 2 + p ^ 2 * H = X at expand
    omega
  obtain ⟨indices, distinct, count, details⟩ := per_roots_certificates two fits high short roots uniq valid
  refine ⟨indices, distinct, ?_, fun k hk => (details k hk).1⟩
  change 32 ≤ H at time
  have enough : H ≤ 64 * (H / 32) := by omega
  calc
    X ≤ 2 * (p ^ 2 * H) := xBound
    _ ≤ 2 * (p ^ 2 * (64 * (H / 32))) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (p ^ 2) enough)
    _ = 128 * p * (p * (H / 32)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm, show 128 = 2 * 64 by decide]
    _ ≤ 128 * p * ((32 * roots.length) * (H / 32)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rootMass)
    _ = 4096 * p * indices.length := by
      rw [count]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, show 4096 = 128 * 32 by decide]


end HexagonalElementary

namespace HexagonalQuadratic

def squareResidue (p x : Nat) : Nat := (2 * x * x) % p

def Upper (p r : Nat) : Prop := r < p ∧ p < 2 * r

def PrimeCancellation (p : Nat) : Prop :=
  ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

private theorem add_mod_cancels {p x d : Nat} (pPos : 0 < p)
    (eq : (x + d) % p = x % p) : d % p = 0 := by
  rw [Nat.add_mod] at eq
  have xb := Nat.mod_lt x pPos
  have db := Nat.mod_lt d pPos
  by_cases wraps : p ≤ x % p + d % p
  · rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega

private theorem no_dvd_of_inside {p x : Nat} (h : 0 < x) (bound : x < p) :
    ¬ p ∣ x :=
  fun div => Nat.not_le_of_gt bound (Nat.le_of_dvd h div)

private theorem strictly_increasing_roots_separate {p r s : Nat} (two : 2 < p)
    (prime : PrimeCancellation p) (hr : Upper p r) (hs : Upper p s) (rs : r < s) :
    squareResidue p r ≠ squareResidue p s := by
  intro same
  let d := s - r
  have sd : s = r + d := by change s = r + (s - r); omega
  have expand : 2 * s * s = 2 * r * r + 2 * d * (s + r) := by
    rw [sd]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  change (2 * r * r) % p = (2 * s * s) % p at same
  rw [expand] at same
  have divides : p ∣ 2 * d * (s + r) :=
    Nat.dvd_of_mod_eq_zero (add_mod_cancels (by omega : 0 < p) same.symm)
  rw [Nat.mul_assoc] at divides
  have tail := (prime 2 (d * (s + r)) divides).resolve_left (no_dvd_of_inside (by decide) two)
  rcases prime d (s + r) tail with hd | hsum
  · have dp : 0 < d := by change 0 < s - r; omega
    have small : d < p := by
      change s - r < p
      have h := hs.1
      omega
    exact no_dvd_of_inside dp small hd
  · have lower : p < s + r := by have h := hr.2; have h' := hs.2; omega
    have upper : s + r < 2 * p := by have h := hr.1; have h' := hs.1; omega
    have nonzero : (s + r) % p ≠ 0 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact nonzero (Nat.mod_eq_zero_of_dvd hsum)

theorem upper_injective {p r s : Nat} (two : 2 < p) (prime : PrimeCancellation p)
    (hr : Upper p r) (hs : Upper p s) (same : squareResidue p r = squareResidue p s) :
    r = s := by
  rcases Nat.lt_trichotomy r s with lt | eq | gt
  · exact False.elim (strictly_increasing_roots_separate two prime hr hs lt same)
  · exact eq
  · exact False.elim (strictly_increasing_roots_separate two prime hs hr gt same.symm)

private theorem reflect {p r : Nat} (hr : r ≤ p) :
    squareResidue p (p - r) = squareResidue p r := by
  let d := p - r
  have sum : p = d + r := (Nat.sub_add_cancel hr).symm
  have expand : 2 * d * d + p * (2 * r) = 2 * r * r + p * (2 * d) := by
    rw [sum]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm]
  have eq := congrArg (· % p) expand
  change (2 * d * d + p * (2 * r)) % p = (2 * r * r + p * (2 * d)) % p at eq
  rw [Nat.add_mod (2 * d * d) (p * (2 * r)), Nat.add_mod (2 * r * r) (p * (2 * d))] at eq
  simpa only [squareResidue, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] using eq

private theorem reduce_root (p x : Nat) : squareResidue p (x % p) = squareResidue p x := by
  unfold squareResidue
  calc
    _ = (2 * (x % p) % p * (x % p)) % p := by
      simpa only [Nat.mod_mod] using Nat.mul_mod (2 * (x % p)) (x % p) p
    _ = (2 * x % p * (x % p)) % p := by
      rw [Nat.mul_mod 2 (x % p), Nat.mod_mod, ← Nat.mul_mod 2 x]
    _ = _ := (Nat.mul_mod (2 * x) x p).symm

private theorem double_root (p r : Nat) :
    squareResidue p (2 * r) = (4 * squareResidue p r) % p := by
  unfold squareResidue
  have eq : 2 * (2 * r) * (2 * r) = 4 * (2 * r * r) := by
    calc
      _ = ((2 * 2) * 2) * (r * r) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (4 * 2) * (r * r) := rfl
      _ = _ := by simp only [Nat.mul_assoc]
  rw [eq, Nat.mul_mod 4 (2 * r * r), Nat.mul_mod 4 ((2 * r * r) % p), Nat.mod_mod]

theorem multiplication_by_four_closed {p r : Nat} (two : 2 < p) (odd : p % 2 = 1)
    (prime : PrimeCancellation p) (hr : Upper p r) :
    ∃ u : Nat, Upper p u ∧ squareResidue p u = (4 * squareResidue p r) % p := by
  let q := (2 * r) % p
  have qp : q < p := Nat.mod_lt _ (by omega)
  have positive : 0 < q := by
    by_cases zero : q = 0
    · have divides : p ∣ 2 * r := Nat.dvd_of_mod_eq_zero zero
      have rPos : 0 < r := by have h := hr.2; omega
      exact False.elim ((no_dvd_of_inside rPos hr.1) (
        (prime 2 r divides).resolve_left (no_dvd_of_inside (by decide) two)))
    · omega
  have squared : squareResidue p q = (4 * squareResidue p r) % p :=
    (reduce_root p (2 * r)).trans (double_root p r)
  by_cases upper : p < 2 * q
  · exact ⟨q, ⟨qp, upper⟩, squared⟩
  · refine ⟨p - q, ⟨by omega, by omega⟩, ?_⟩
    exact (reflect (Nat.le_of_lt qp)).trans squared

private theorem multiplication_by_four_separates {p a b : Nat} (two : 2 < p)
    (prime : PrimeCancellation p) (hb : b < p) (ab : a < b) :
    (4 * a) % p ≠ (4 * b) % p := by
  intro equal
  have split : 4 * b = 4 * a + 4 * (b - a) := by
    rw [← Nat.mul_add, Nat.add_comm a, Nat.sub_add_cancel (Nat.le_of_lt ab)]
  rw [split] at equal
  have d := Nat.dvd_of_mod_eq_zero (add_mod_cancels (by omega : 0 < p) equal.symm)
  rcases prime 4 (b - a) d with four | diff
  · have notTwo := no_dvd_of_inside (show 0 < 2 by decide) two
    exact (prime 2 2 four).elim notTwo notTwo
  · exact no_dvd_of_inside (by omega : 0 < b - a) (by omega) diff

theorem multiplication_by_four_injective {p a b : Nat} (two : 2 < p)
    (prime : PrimeCancellation p) (ha : a < p) (hb : b < p)
    (equal : (4 * a) % p = (4 * b) % p) :
    a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact False.elim (multiplication_by_four_separates two prime hb lt equal)
  · exact eq
  · exact False.elim (multiplication_by_four_separates two prime ha gt equal.symm)

theorem upper_band_maps_into_lower {p y : Nat} (pPos : 0 < p)
    (bands : (65 * p ≤ 128 * y ∧ 128 * y ≤ 79 * p) ∨
      (97 * p ≤ 128 * y ∧ 128 * y ≤ 111 * p)) :
    p ≤ 32 * ((4 * y) % p) ∧ 32 * ((4 * y) % p) ≤ 15 * p := by
  rcases bands with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega


end HexagonalQuadratic

namespace HexagonalRootCount

open HexagonalElementary HexagonalQuadratic

private theorem length_of_subset {xs ys : List Nat} (unique : xs.Nodup)
    (included : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    have present := included a (by simp)
    have tailIncluded (x : Nat) (hx : x ∈ xs) : x ∈ ys.erase a := by
      have ne : x ≠ a := fun eq => fresh (eq ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (included x (by simp [hx]))
    have tailSize := ih tailUnique tailIncluded
    rw [List.length_erase_of_mem present] at tailSize
    have pos : 0 < ys.length := by
      cases ys with
      | nil => simp at present
      | cons b bs => simp
    simp only [List.length_cons]
    omega

private theorem filter_partition (xs : List Nat) (test : Nat → Bool) :
    (xs.filter test).length + (xs.filter fun a => !test a).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : test a <;> simp [h] <;> omega

private theorem mem_unit_range {start length x : Nat} :
    x ∈ List.range' start length ↔ start ≤ x ∧ x < start + length := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, small, eq⟩
    rw [Nat.one_mul] at eq
    omega
  · rintro ⟨lower, upper⟩
    refine ⟨x - start, by omega, ?_⟩
    rw [Nat.one_mul]
    omega

private def band (p low high : Nat) : List Nat :=
  List.range' ((low * p + 127) / 128) ((high * p / 128 + 1) - (low * p + 127) / 128)

private theorem mem_band {p low high x : Nat} :
    x ∈ band p low high ↔ low * p ≤ 128 * x ∧ 128 * x ≤ high * p := by
  rw [band, mem_unit_range]
  omega

private theorem band_lower (p low high : Nat) :
    high * p ≤ low * p + 128 * (band p low high).length + 128 := by
  rw [band, List.length_range']
  omega

private theorem band_upper {p low high : Nat} (ordered : low * p ≤ high * p) :
    low * p + 128 * (band p low high).length ≤ high * p + 128 := by
  rw [band, List.length_range']
  omega

private theorem band_unique (p low high : Nat) : (band p low high).Nodup :=
  List.nodup_range'

private def upperRoots (p : Nat) : List Nat := List.range' (p / 2 + 1) (p / 2)

private theorem mem_upper_roots {p r : Nat} (odd : p % 2 = 1) :
    r ∈ upperRoots p ↔ Upper p r := by
  rw [upperRoots, mem_unit_range, Upper]
  omega

private def squareGoodRoots (p : Nat) : List Nat :=
  (upperRoots p).filter fun r => decide (squareResidue p r ∈ band p 4 60)

private theorem square_bounds {p r : Nat} (odd : p % 2 = 1)
    (hr : r ∈ squareGoodRoots p) :
    Upper p r ∧ p ≤ 32 * ((2 * r * r) % p) ∧ 32 * ((2 * r * r) % p) ≤ 15 * p := by
  obtain ⟨inUpper, inBand⟩ := List.mem_filter.mp hr
  have square := mem_band.mp (of_decide_eq_true inBand)
  change 4 * p ≤ 128 * ((2 * r * r) % p) ∧ 128 * ((2 * r * r) % p) ≤ 60 * p at square
  exact ⟨(mem_upper_roots odd).mp inUpper, by omega, by omega⟩

private theorem positive_square {p r : Nat} (two : 2 < p) (prime : PrimeCancellation p)
    (hr : Upper p r) : 0 < squareResidue p r := by
  by_cases zero : squareResidue p r = 0
  · have div : p ∣ 2 * r * r := Nat.dvd_of_mod_eq_zero zero
    have rPos : 0 < r := by have h := hr.2; omega
    have noR : ¬p ∣ r := fun d => Nat.not_le_of_gt hr.1 (Nat.le_of_dvd rPos d)
    have twoDiv := (prime 2 r ((prime (2 * r) r div).resolve_right noR)).resolve_right noR
    have pSmall := Nat.le_of_dvd (show 0 < 2 by decide) twoDiv
    omega
  · omega

private theorem square_good_mass {p : Nat} (two : 2 < p) (odd : p % 2 = 1)
    (prime : PrimeCancellation p) :
    5 * p ≤ 64 * (squareGoodRoots p).length + 80 := by
  let roots := upperRoots p
  let values := roots.map (squareResidue p)
  let lower := band p 4 60
  let high2 := band p 65 79
  let high3 := band p 97 111
  let upper := high2 ++ high3
  let allBands := lower ++ upper
  let allResidues := List.range' 1 (p - 1)
  let meet := values.filter fun a => decide (a ∈ allBands)
  let outside := values.filter fun a => !decide (a ∈ allBands)
  let good := values.filter fun a => decide (a ∈ lower)
  let other := values.filter fun a => decide (a ∈ upper)
  have valuesUnique : values.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun a b neq e => neq (upper_injective two prime
        ((mem_upper_roots odd).mp a) ((mem_upper_roots odd).mp b) e))
      (List.nodup_range' : roots.Nodup)
  have valuesInAll (y : Nat) (hy : y ∈ values) : y ∈ allResidues := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have h := positive_square two prime ((mem_upper_roots odd).mp hr)
    have lt : squareResidue p r < p := Nat.mod_lt _ (by omega)
    exact mem_unit_range.mpr ⟨h, by omega⟩
  have upperUnique : upper.Nodup := by
    refine List.pairwise_append.mpr ⟨band_unique _ _ _, band_unique _ _ _, ?_⟩
    intro a ha b hb eq
    have ua := (mem_band.mp ha).2
    have lb := (mem_band.mp hb).1
    rw [eq] at ua
    omega
  have bandsUnique : allBands.Nodup := by
    refine List.pairwise_append.mpr ⟨band_unique _ _ _, upperUnique, ?_⟩
    intro a ha b hb same
    have bound := (mem_band.mp ha).2
    rw [same] at bound
    rcases List.mem_append.mp hb with h | h
    · have low := (mem_band.mp h).1
      omega
    · have low := (mem_band.mp h).1
      omega
  have bandsInAll (y : Nat) (hy : y ∈ allBands) : y ∈ allResidues := by
    apply mem_unit_range.mpr
    rcases List.mem_append.mp hy with lo | hi
    · have h := mem_band.mp lo
      omega
    · rcases List.mem_append.mp hi with h | h
      · have h' := mem_band.mp h
        omega
      · have h' := mem_band.mp h
        omega
  have sumBound : (outside ++ allBands).length ≤ allResidues.length := by
    apply length_of_subset
    · refine List.pairwise_append.mpr ⟨valuesUnique.filter _, bandsUnique, ?_⟩
      intro a ha b hb eq
      have notIn := (List.mem_filter.mp ha).2
      subst b
      simp [hb] at notIn
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact valuesInAll a (List.mem_filter.mp h).1
      · exact bandsInAll a h
  have split : meet.length + outside.length = values.length := filter_partition _ _
  have bandMass : 84 * p ≤ 128 * allBands.length + 384 := by
    have lo := band_lower p 4 60
    have mi := band_lower p 65 79
    have hi := band_lower p 97 111
    simp only [allBands, upper, lower, high2, high3, List.length_append]
    omega
  have meetBound : meet.length ≤ (good ++ other).length := by
    apply length_of_subset (valuesUnique.filter _)
    intro y hy
    obtain ⟨v, b⟩ := List.mem_filter.mp hy
    rcases List.mem_append.mp (of_decide_eq_true b) with h | h
    · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨v, decide_eq_true h⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨v, decide_eq_true h⟩))
  let quadruple (y : Nat) := (4 * y) % p
  have otherBound : (other.map quadruple).length ≤ good.length := by
    apply length_of_subset
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun ha hb neq e => neq
        (multiplication_by_four_injective two prime (by
            have h := mem_unit_range.mp (valuesInAll _ (List.mem_filter.mp ha).1)
            omega) (by
            have h := mem_unit_range.mp (valuesInAll _ (List.mem_filter.mp hb).1)
            omega) e)) (valuesUnique.filter _)
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨orig, upperMem⟩ := List.mem_filter.mp hz
      have bandCheck : (65 * p ≤ 128 * z ∧ 128 * z ≤ 79 * p) ∨
          (97 * p ≤ 128 * z ∧ 128 * z ≤ 111 * p) := by
        rcases List.mem_append.mp (of_decide_eq_true upperMem) with h | h
        · exact Or.inl (mem_band.mp h)
        · exact Or.inr (mem_band.mp h)
      have small := upper_band_maps_into_lower (by omega : 0 < p) bandCheck
      obtain ⟨r, hr, eq⟩ := List.mem_map.mp orig
      obtain ⟨s, hs, hsq⟩ :=
        multiplication_by_four_closed two odd prime ((mem_upper_roots odd).mp hr)
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨s, (mem_upper_roots odd).mpr hs, by rw [hsq, eq]⟩,
        decide_eq_true (mem_band.mpr ?_)⟩
      change 4 * p ≤ 128 * ((4 * z) % p) ∧ 128 * ((4 * z) % p) ≤ 60 * p
      omega
  have matchCounts : good.length = (squareGoodRoots p).length := by
    simp only [good, values, List.filter_map, roots, squareGoodRoots, lower, List.length_map,
      Function.comp_def]
  simp only [List.length_append, allResidues, List.length_range'] at sumBound
  simp only [List.length_append] at meetBound
  simp only [List.length_map] at otherBound
  simp only [values, roots, upperRoots, List.length_map, List.length_range'] at split
  omega

private def StepValid (p r : Nat) : Prop :=
  p ^ 3 ≤ 32 * ((4 * p * p * r - p) % (p ^ 3)) ∧
    p ^ 3 ≤ 32 * (p ^ 3 - ((4 * p * p * r - p) % (p ^ 3)))

private def excludedBands (p : Nat) : List Nat :=
  band p 64 65 ++ (band p 95 96 ++ (band p 96 97 ++ band p 127 128))

private theorem phase_bands {q w : Nat} (lo : 2 * q ≤ w) (hi : w < 4 * q)
    (excluded : 32 * (w % q) < q ∨ 32 * (q - w % q) < q) :
    (64 * q ≤ 32 * w ∧ 32 * w ≤ 65 * q) ∨
      (95 * q ≤ 32 * w ∧ 32 * w ≤ 96 * q) ∨
      (96 * q ≤ 32 * w ∧ 32 * w ≤ 97 * q) ∨
      (127 * q ≤ 32 * w ∧ 32 * w ≤ 128 * q) := by
  by_cases middle : w < 3 * q
  · have rem : w % q = w - 2 * q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [rem] at excluded
    omega
  · have rem : w % q = w - 3 * q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [rem] at excluded
    omega

private theorem integer_band {p r lo hi : Nat} (large : 32 < p) (rPos : 0 < r)
    (scaled : lo * (p * p) ≤ 32 * (4 * p * r - 1) ∧
      32 * (4 * p * r - 1) ≤ hi * (p * p)) :
    r ∈ band p lo hi := by
  have pp : 0 < p := by omega
  have pos : 0 < 4 * p * r := Nat.mul_pos (Nat.mul_pos (by decide) pp) rPos
  have cancel : 32 * (4 * p * r - 1) + 32 = p * (128 * r) := by
    calc
      _ = 32 * ((4 * p * r - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 32 * (4 * p * r) := by rw [Nat.sub_add_cancel pos]
      _ = (32 * 4) * (p * r) := by simp only [Nat.mul_assoc]
      _ = _ := Nat.mul_left_comm 128 p r
  have lower : p * (lo * p) ≤ p * (128 * r) := by
    rw [Nat.mul_left_comm p lo p, ← cancel]
    have h := scaled.1
    omega
  have upper : 128 * r ≤ hi * p := by
    apply Nat.le_of_not_gt
    intro excess
    have grown := Nat.mul_le_mul_left p (show hi * p + 1 ≤ 128 * r by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm p hi p, ← cancel] at grown
    have h := scaled.2
    omega
  exact mem_band.mpr ⟨Nat.le_of_mul_le_mul_left lower pp, upper⟩

private theorem failed_step_in_bands {p r : Nat} (large : 512 ≤ p)
    (hr : Upper p r) (failed : ¬StepValid p r) :
    r ∈ excludedBands p := by
  let q := p * p
  let w := 4 * p * r - 1
  have pPos : 0 < p := by omega
  have rPos : 0 < r := by have h := hr.2; omega
  have low : 2 * q ≤ w := by
    have h := hr.2
    have mult := Nat.mul_le_mul_left (2 * p) (show p + 1 ≤ 2 * r by omega)
    rw [Nat.mul_add, Nat.mul_one] at mult
    have bound : 2 * q + 2 * p ≤ 4 * p * r := by
      have eq : (2 * p) * (2 * r) = 4 * p * r := by
        calc
          _ = (2 * 2) * (p * r) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = 4 * (p * r) := rfl
          _ = _ := (Nat.mul_assoc 4 p r).symm
      rw [eq] at mult
      simpa only [q, Nat.mul_assoc] using mult
    change 2 * q ≤ 4 * p * r - 1
    omega
  have high : w < 4 * q := by
    have h := Nat.mul_lt_mul_of_pos_left hr.1 (Nat.mul_pos (show 0 < 4 by decide) pPos)
    change 4 * p * r - 1 < 4 * (p * p)
    have h' : 4 * p * r < 4 * (p * p) := by simpa only [Nat.mul_assoc] using h
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) h'
  have power : p ^ 3 = p * q := by
    simp only [q, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have step : 4 * p * p * r - p = p * w := by
    change 4 * p * p * r - p = p * (4 * p * r - 1)
    rw [Nat.mul_sub, Nat.mul_one]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have exclusion : 32 * (w % q) < q ∨ 32 * (q - w % q) < q := by
    by_cases good : q ≤ 32 * (w % q)
    · refine Or.inr (Nat.lt_of_not_ge ?_)
      intro other
      apply failed
      unfold StepValid
      rw [power, step, Nat.mul_mod_mul_left, ← Nat.mul_sub]
      constructor
      · rw [Nat.mul_left_comm 32 p]
        exact Nat.mul_le_mul_left p good
      · rw [Nat.mul_left_comm 32 p]
        exact Nat.mul_le_mul_left p other
    · exact Or.inl (Nat.lt_of_not_ge good)
  have convert {a b : Nat} (h : a * q ≤ 32 * w ∧ 32 * w ≤ b * q) :
      r ∈ band p a b := integer_band (by omega) rPos h
  simp only [excludedBands, List.mem_append]
  rcases phase_bands low high exclusion with h | h | h | h
  · exact Or.inl (convert h)
  · exact Or.inr (Or.inl (convert h))
  · exact Or.inr (Or.inr (Or.inl (convert h)))
  · exact Or.inr (Or.inr (Or.inr (convert h)))

theorem enough_eligible_roots {p : Nat} (large : 512 ≤ p) (odd : p % 2 = 1)
    (prime : PrimeCancellation p) :
    ∃ roots : List Nat, roots.Nodup ∧ p ≤ 32 * roots.length ∧ ∀ r ∈ roots, Eligible p r := by
  classical
  let caught := (squareGoodRoots p).filter fun r => decide (StepValid p r)
  let dropped := (squareGoodRoots p).filter fun r => !decide (StepValid p r)
  have sqUnique : (squareGoodRoots p).Nodup :=
    List.Pairwise.filter _ (List.nodup_range' : (upperRoots p).Nodup)
  have mass := square_good_mass (show 2 < p by omega) odd prime
  have droppedLe : dropped.length ≤ (excludedBands p).length := by
    apply length_of_subset (sqUnique.filter _)
    intro r hr
    obtain ⟨inSquares, stepInvalid⟩ := List.mem_filter.mp hr
    apply failed_step_in_bands large (square_bounds odd inSquares).1
    intro good
    change (!decide (StepValid p r)) = true at stepInvalid
    simp [good] at stepInvalid
  have droppedMass : 32 * dropped.length ≤ p + 128 := by
    have b1 := band_upper (show 64 * p ≤ 65 * p by omega)
    have b2 := band_upper (show 95 * p ≤ 96 * p by omega)
    have b3 := band_upper (show 96 * p ≤ 97 * p by omega)
    have b4 := band_upper (show 127 * p ≤ 128 * p by omega)
    simp only [excludedBands, List.length_append] at droppedLe
    omega
  have split : caught.length + dropped.length = (squareGoodRoots p).length :=
    filter_partition _ _
  refine ⟨caught, sqUnique.filter _, by omega, ?_⟩
  intro r hr
  obtain ⟨sq, steps⟩ := List.mem_filter.mp hr
  obtain ⟨upper, low, high⟩ := square_bounds odd sq
  have orbit : StepValid p r := of_decide_eq_true steps
  exact ⟨upper.1, upper.2, low, high, orbit.1, orbit.2⟩

theorem certificates_from_prime {X p : Nat} (large : 512 ≤ p) (odd : p % 2 = 1)
    (prime : PrimeCancellation p) (high : 4 * X * X < p ^ 5)
    (time : 32 ≤ X / (p ^ 2)) (short : 64 * (X / (p ^ 2)) ≤ p) :
    ∃ indices : List Nat, indices.Nodup ∧ X ≤ 4096 * p * indices.length ∧
      ∀ k ∈ indices, Certificate p X k := by
  obtain ⟨roots, unique, mass, valid⟩ := enough_eligible_roots large odd prime
  exact per_prime_certificates (by omega) high time short roots unique valid mass

def cutoff (n : Nat) : Nat := 2 ^ (24 * n)

theorem prime_slice_certificates {n p : Nat} (large : 3 ≤ n)
    (lower : 2 ^ (10 * n) < p) (upper : p ≤ 2 ^ (11 * n)) (odd : p % 2 = 1)
    (prime : PrimeCancellation p) :
    ∃ indices : List Nat, indices.Nodup ∧ cutoff n ≤ 4096 * p * indices.length ∧
      ∀ k ∈ indices, Certificate p (cutoff n) k := by
  have powLarge : 2 ^ 9 ≤ 2 ^ (10 * n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have pLarge : 512 ≤ p := Nat.le_trans powLarge (Nat.le_of_lt lower)
  have pPos : 0 < p := by omega
  have p2Pos : 0 < p ^ 2 := Nat.pow_pos pPos
  have pHigh : 4 * cutoff n * cutoff n < p ^ 5 := by
    calc
      _ = 2 ^ (2 + 24 * n + 24 * n) := by
        unfold cutoff
        rw [Nat.pow_add 2 (2 + 24 * n) (24 * n), Nat.pow_add 2 2 (24 * n)]
      _ < 2 ^ ((10 * n) * 5) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ = (2 ^ (10 * n)) ^ 5 := Nat.pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_lt lower) 5
  have time : 32 ≤ cutoff n / (p ^ 2) := by
    have fit : 2 ^ (2 * n) * p ^ 2 ≤ cutoff n := by
      calc
        _ ≤ (2 ^ (2 * n)) * (2 ^ (11 * n)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
        _ = cutoff n := by
          rw [← Nat.pow_mul, ← Nat.pow_add, show 2 * n + (11 * n) * 2 = 24 * n by omega]
          rfl
    have minH := (Nat.le_div_iff_mul_le p2Pos).mpr fit
    exact Nat.le_trans (show 2 ^ 5 ≤ 2 ^ (2 * n) from Nat.pow_le_pow_right (by decide) (by omega)) minH
  have short : 64 * (cutoff n / (p ^ 2)) ≤ p := by
    have cube : 64 * cutoff n ≤ p ^ 3 := by
      calc
        _ = 2 ^ (6 + 24 * n) := (Nat.pow_add 2 6 (24 * n)).symm
        _ ≤ 2 ^ ((10 * n) * 3) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ (10 * n)) ^ 3 := Nat.pow_mul _ _ _
        _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_lt lower) 3
    apply Nat.le_of_mul_le_mul_left _ p2Pos
    calc
      _ = 64 * (p ^ 2 * (cutoff n / (p ^ 2))) := Nat.mul_left_comm _ _ _
      _ ≤ 64 * cutoff n := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ p ^ 3 := cube
      _ = p ^ 2 * p := Nat.pow_succ p 2
  exact certificates_from_prime pLarge odd prime pHigh time short


end HexagonalRootCount

namespace PrimeWindowGrowth

def scaledReciprocals : List Nat → Nat
  | [] => 0
  | p :: ps => ps.prod + p * scaledReciprocals ps

private theorem product_le_pred_product_add_scaled (ps : List Nat) :
    ps.prod ≤ (ps.map Nat.pred).prod + scaledReciprocals ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    cases p with
    | zero => simp [scaledReciprocals]
    | succ p =>
      simp only [List.prod_cons, List.map_cons, Nat.pred_succ, scaledReciprocals]
      have h := Nat.mul_le_mul_left p ih
      rw [Nat.mul_add] at h
      rw [Nat.succ_mul, Nat.succ_mul]
      omega

theorem slice_product_bound (ps : List Nat) (small : 25 * scaledReciprocals ps ≤ ps.prod) :
    24 * ps.prod ≤ 25 * (ps.map Nat.pred).prod := by
  have h := product_le_pred_product_add_scaled ps
  omega

private theorem descent_impossible (a b : Nat → Nat) (positive : ∀ j, 0 < b j)
    (lower : ∀ j, b j ≤ a j)
    (decay : ∀ j, 126 * a (j + 1) * b j ≤ 125 * a j * b (j + 1)) : False := by
  have drop (j : Nat) :
      (125 * a (j + 1) + b (j + 1)) * b j ≤ 125 * a j * b (j + 1) := by
    calc
      _ ≤ (125 * a (j + 1) + a (j + 1)) * b j :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (lower (j + 1)) _)
      _ = 126 * a (j + 1) * b j := by rw [Nat.succ_mul 125]
      _ ≤ _ := decay j
  have telescope (j : Nat) : (125 * a j + j * b j) * b 0 ≤ 125 * a 0 * b j := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply Nat.le_of_mul_le_mul_right _ (positive j)
      calc
        _ = ((125 * a (j + 1) + b (j + 1)) * b j + (j * b j) * b (j + 1)) * b 0 := by
          rw [Nat.succ_mul j (b (j + 1))]
          simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ ≤ (125 * a j * b (j + 1) + (j * b j) * b (j + 1)) * b 0 :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (drop j) _)
        _ = ((125 * a j + j * b j) * b 0) * b (j + 1) := by
          rw [← Nat.add_mul, Nat.mul_right_comm _ (b (j + 1)) (b 0)]
        _ ≤ (125 * a 0 * b j) * b (j + 1) := Nat.mul_le_mul_right _ ih
        _ = _ := Nat.mul_right_comm _ _ _
  let j := 125 * a 0 + 1
  have h : j * b j ≤ 125 * a 0 * b j := by
    calc
      j * b j = j * b j * 1 := (Nat.mul_one _).symm
      _ ≤ j * b j * b 0 := Nat.mul_le_mul_left _ (positive 0)
      _ ≤ (125 * a j + j * b j) * b 0 :=
        Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ ≤ _ := telescope j
  have reach := Nat.le_of_mul_le_mul_right h (positive j)
  change 125 * a 0 + 1 ≤ 125 * a 0 at reach
  omega

def nextLevel (n : Nat) : Nat := n + n / 10

theorem next_level_covered (n : Nat) : 10 * nextLevel n ≤ 11 * n := by
  unfold nextLevel
  omega

private theorem next_level_growth {n : Nat} (large : 20 ≤ n) :
    21 * n ≤ 20 * nextLevel n := by
  unfold nextLevel
  omega

theorem exists_large_product_growth (A D : Nat → Nat) (N : Nat)
    (positive : ∀ n ≥ N, 0 < D n)
    (eulerLower : ∀ n ≥ N, n * D n ≤ A n) :
    ∃ n ≥ N, 25 * (A n * D (nextLevel n)) < 24 * (A (nextLevel n) * D n) := by
  classical
  by_cases h : ∃ n ≥ N, 25 * (A n * D (nextLevel n)) < 24 * (A (nextLevel n) * D n)
  · exact h
  exfalso
  let level : Nat → Nat := Nat.rec (max 20 N) (fun _ prev => nextLevel prev)
  have floors (j : Nat) : max 20 N ≤ level j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  have enough (j : Nat) : N ≤ level j := Nat.le_trans (Nat.le_max_right _ _) (floors j)
  have minLevel (j : Nat) : 20 ≤ level j :=
    Nat.le_trans (Nat.le_max_left _ _) (floors j)
  let a (j : Nat) := A (level j)
  let b (j : Nat) := D (level j) * level j
  apply descent_impossible a b
  · intro j
    exact Nat.mul_pos (positive _ (enough j)) (by have h := minLevel j; omega)
  · intro j
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (eulerLower _ (enough j))
  · intro j
    let n := level j
    let m := nextLevel n
    change 126 * A m * (D n * n) ≤ 125 * A n * (D m * m)
    have slow : 24 * (A m * D n) ≤ 25 * (A n * D m) :=
      Nat.le_of_not_gt (fun reverse => h ⟨n, enough j, reverse⟩)
    have grow : 21 * n ≤ 20 * m := next_level_growth (minLevel j)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = (4 * 126) * (A m * (D n * n)) := by simp only [Nat.mul_assoc]
      _ = (21 * 24) * (n * (A m * D n)) := by
        rw [show 4 * 126 = 21 * 24 by decide]
        simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = (21 * n) * (24 * (A m * D n)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (20 * m) * (25 * (A n * D m)) := Nat.mul_le_mul grow slow
      _ = (20 * 25) * (A n * (D m * m)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (4 * 125) * (A n * (D m * m)) := by rw [show 20 * 25 = 4 * 125 by decide]
      _ = _ := by simp only [Nat.mul_assoc]

private theorem pred_product_pos (ps : List Nat) (valid : ∀ p ∈ ps, 2 ≤ p) :
    0 < (ps.map Nat.pred).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := valid p (by simp)
    have pos : 0 < p.pred := by
      cases p with
      | zero => omega
      | succ p => rw [Nat.pred_succ]; omega
    exact Nat.mul_pos pos (ih fun q hq => valid q (by simp [hq]))

theorem exists_large_extension_mass
    (initialPrimes extension : Nat → List Nat) (N : Nat)
    (valid : ∀ n p, p ∈ initialPrimes n → 2 ≤ p)
    (initial : ∀ n ≥ N, n * ((initialPrimes n).map Nat.pred).prod ≤ (initialPrimes n).prod)
    (append : ∀ n, initialPrimes (nextLevel n) = initialPrimes n ++ extension n) :
    ∃ n ≥ N, (extension n).prod < 25 * scaledReciprocals (extension n) := by
  let A := fun n => (initialPrimes n).prod
  let D := fun n => ((initialPrimes n).map Nat.pred).prod
  obtain ⟨n, hn, h⟩ := exists_large_product_growth A D N
    (fun k _ => pred_product_pos _ (valid k)) initial
  refine ⟨n, hn, Nat.lt_of_not_ge ?_⟩
  intro contrary
  have scaled := slice_product_bound (extension n) contrary
  have paired :=
    Nat.mul_le_mul_left ((initialPrimes n).prod * ((initialPrimes n).map Nat.pred).prod) scaled
  change 25 * ((initialPrimes n).prod * ((initialPrimes (nextLevel n)).map Nat.pred).prod) <
    24 * ((initialPrimes (nextLevel n)).prod * ((initialPrimes n).map Nat.pred).prod) at h
  rw [append n, List.map_append, List.prod_append, List.prod_append] at h
  have inconsistent :
      24 * (((initialPrimes n).prod * (extension n).prod) * ((initialPrimes n).map Nat.pred).prod) ≤
        25 * ((initialPrimes n).prod * (((initialPrimes n).map Nat.pred).prod *
          ((extension n).map Nat.pred).prod)) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using paired
  exact (Nat.not_lt_of_ge inconsistent) h


end PrimeWindowGrowth

namespace HexagonalAggregate

open HexagonalElementary HexagonalQuadratic HexagonalRootCount PrimeWindowGrowth

private theorem weighted_count (X : Nat) (primes : List Nat) (count : Nat → Nat)
    (enough : ∀ p ∈ primes, X ≤ 4096 * p * count p) :
    X * scaledReciprocals primes ≤ 4096 * primes.prod * (primes.map count).sum := by
  induction primes with
  | nil => simp [scaledReciprocals]
  | cons p ps ih =>
    let total := (ps.map count).sum
    have first : X * ps.prod ≤ 4096 * (p * ps.prod) * count p := by
      have h := Nat.mul_le_mul_right ps.prod (enough p (by simp))
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    have tail : X * (p * scaledReciprocals ps) ≤ 4096 * (p * ps.prod) * total := by
      have h := Nat.mul_le_mul_left p (ih (fun q hq => enough q (by simp [hq])))
      simpa only [total, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    simp only [scaledReciprocals, List.prod_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add first tail

private theorem large_count {X : Nat} (xPos : 0 < X) (primes : List Nat)
    (mass : primes.prod < 25 * scaledReciprocals primes) (count : Nat → Nat)
    (enough : ∀ p ∈ primes, X ≤ 4096 * p * count p) :
    X < 102400 * (primes.map count).sum := by
  have total := weighted_count X primes count enough
  apply Nat.lt_of_mul_lt_mul_left
  calc
    primes.prod * X = X * primes.prod := Nat.mul_comm _ _
    _ < X * (25 * scaledReciprocals primes) := Nat.mul_lt_mul_of_pos_left mass xPos
    _ = 25 * (X * scaledReciprocals primes) := Nat.mul_left_comm _ _ _
    _ ≤ 25 * (4096 * primes.prod * (primes.map count).sum) := Nat.mul_le_mul_left _ total
    _ = primes.prod * (102400 * (primes.map count).sum) := by
      rw [Nat.mul_assoc 4096, ← Nat.mul_assoc 25 4096]
      exact Nat.mul_left_comm 102400 primes.prod _

private def pairsFor (primes : List Nat) (indices : Nat → List Nat) : List (Nat × Nat) :=
  primes.flatMap fun p => (indices p).map fun k => (p, k)

private theorem factor_membership {primes : List Nat} {indices : Nat → List Nat} {a : Nat × Nat}
    (h : a ∈ pairsFor primes indices) : a.1 ∈ primes ∧ a.2 ∈ indices a.1 := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨hp, hk⟩

private theorem pairs_distinct (primes : List Nat) (indices : Nat → List Nat)
    (primeUnique : primes.Nodup) (indexUnique : ∀ p ∈ primes, (indices p).Nodup) :
    (pairsFor primes indices).Nodup := by
  induction primes with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp primeUnique
    change ((indices p).map (fun k => (p, k)) ++ pairsFor ps indices).Nodup
    refine List.pairwise_append.mpr ⟨?_, ih tail (fun q hq => indexUnique q (by simp [hq])), ?_⟩
    · apply List.pairwise_map.mpr
      exact (indexUnique p (by simp)).imp (fun neq eq => neq (congrArg Prod.snd eq))
    · intro a aIn b bIn equal
      subst b
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp aIn
      exact absent (factor_membership bIn).1

private theorem pairs_length (primes : List Nat) (indices : Nat → List Nat) :
    (pairsFor primes indices).length = (primes.map (fun p => (indices p).length)).sum := by
  induction primes with
  | nil => rfl
  | cons p ps ih =>
    change ((indices p).map (fun k => (p, k)) ++ pairsFor ps indices).length =
      (indices p).length + (ps.map (fun p => (indices p).length)).sum
    rw [List.length_append, List.length_map, ih]

theorem large_exception_window {n : Nat} (large : 3 ≤ n) (primes : List Nat)
    (distinct : primes.Nodup)
    (window : ∀ p ∈ primes,
      2 ^ (10 * n) < p ∧ p ≤ 2 ^ (11 * n) ∧ p % 2 = 1 ∧ PrimeCancellation p)
    (coprime : ∀ p ∈ primes, ∀ q ∈ primes, p ≠ q → p.Coprime q)
    (mass : primes.prod < 25 * scaledReciprocals primes)
    (exceptions : List Nat)
    (reported : ∀ p ∈ primes, ∀ k, Certificate p (cutoff n) k → k ∈ exceptions) :
    cutoff n < 204800 * exceptions.length := by
  classical
  have perPrime (p : Nat) (hp : p ∈ primes) :
      ∃ indices : List Nat, indices.Nodup ∧ cutoff n ≤ 4096 * p * indices.length ∧
        ∀ k ∈ indices, Certificate p (cutoff n) k := by
    obtain ⟨a, b, odd, prime⟩ := window p hp
    exact prime_slice_certificates large a b odd prime
  let indices (p : Nat) := if h : p ∈ primes then Classical.choose (perPrime p h) else []
  have info (p : Nat) (hp : p ∈ primes) :
      (indices p).Nodup ∧ cutoff n ≤ 4096 * p * (indices p).length ∧
        ∀ k ∈ indices p, Certificate p (cutoff n) k := by
    simp only [indices, dif_pos hp]
    exact Classical.choose_spec (perPrime p hp)
  have cutoffPos : 0 < cutoff n := Nat.pow_pos (by decide)
  have many := large_count cutoffPos primes mass (fun p => (indices p).length)
    (fun p hp => (info p hp).2.1)
  rw [← pairs_length primes indices] at many
  have threshold : cutoff n < (2 ^ (10 * n)) ^ 3 := by
    unfold cutoff
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have twice :=
    HexagonalCarry.certificates_le_twice (cutoff n) (2 ^ (10 * n)) threshold
      (pairsFor primes indices) exceptions (pairs_distinct primes indices distinct (fun p hp => (info p hp).1))
      (by
        intro a ha
        obtain ⟨pIn, kIn⟩ := factor_membership ha
        have cert := (info a.1 pIn).2.2 a.2 kIn
        exact ⟨Nat.le_of_lt (window a.1 pIn).1, cert.1, cert.2.1, cert.2.2.1,
          reported a.1 pIn a.2 cert⟩)
      (fun a ha b hb ne => coprime a.1 (factor_membership ha).1 b.1
        (factor_membership hb).1 ne)
  calc
    cutoff n < 102400 * (pairsFor primes indices).length := many
    _ ≤ 102400 * (2 * exceptions.length) := Nat.mul_le_mul_left _ twice
    _ = 204800 * exceptions.length := (Nat.mul_assoc 102400 2 _).symm

structure PrimeMask (test : Nat → Bool) : Prop where
  two : ∀ p : Nat, test p = true → 2 ≤ p
  odd : ∀ p : Nat, test p = true → 2 < p → p % 2 = 1
  cancel : ∀ p : Nat, test p = true → PrimeCancellation p
  coprime : ∀ p q : Nat, test p = true → test q = true → p ≠ q → p.Coprime q

def ceiling (n : Nat) : Nat := 2 ^ (11 * n)

def primePrefix (test : Nat → Bool) (n : Nat) : List Nat :=
  (List.range' 0 (ceiling n + 1)).filter test

private def newPrimes (test : Nat → Bool) (n : Nat) : List Nat :=
  (List.range' (ceiling n + 1) (ceiling (nextLevel n) - ceiling n)).filter test

private theorem ceiling_mono_step (n : Nat) : ceiling n ≤ ceiling (nextLevel n) := by
  have grow : n ≤ nextLevel n := Nat.le_add_right _ _
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ grow)

private theorem prime_prefix_append (test : Nat → Bool) (n : Nat) :
    primePrefix test (nextLevel n) = primePrefix test n ++ newPrimes test n := by
  unfold primePrefix newPrimes
  rw [← List.filter_append]
  have monotone := ceiling_mono_step n
  have width : ceiling n + 1 + (ceiling (nextLevel n) - ceiling n) = ceiling (nextLevel n) + 1 := by
    omega
  have ranges := List.range'_append (s := 0) (m := ceiling n + 1)
    (n := ceiling (nextLevel n) - ceiling n) (step := 1)
  rw [Nat.one_mul, Nat.zero_add, width] at ranges
  rw [ranges]

private theorem new_prime_info {test : Nat → Bool} {n p : Nat} (hp : p ∈ newPrimes test n) :
    ceiling n < p ∧ p ≤ ceiling (nextLevel n) ∧ test p = true := by
  obtain ⟨inRange, prime⟩ := List.mem_filter.mp hp
  obtain ⟨i, under, eq⟩ := List.mem_range'.mp inRange
  rw [Nat.one_mul] at eq
  have h := ceiling_mono_step n
  exact ⟨by omega, by omega, prime⟩

private theorem index_le_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul_right 2 ih
    omega

theorem arbitrarily_large_exception_counts
    (test : Nat → Bool) (spec : PrimeMask test)
    (euler : ∀ n ≥ 3, n * ((primePrefix test n).map Nat.pred).prod ≤ (primePrefix test n).prod)
    (exceptions : Nat → List Nat)
    (reported : ∀ X p k : Nat, test p = true → Certificate p X k → k ∈ exceptions X) :
    ∀ N : Nat, ∃ X ≥ N, X < 204800 * (exceptions X).length := by
  intro N
  let start := max 3 N
  have prefixValid (n p : Nat) (hp : p ∈ primePrefix test n) : 2 ≤ p :=
    spec.two p (List.mem_filter.mp hp).2
  have lowerProduct (n : Nat) (hn : n ≥ start) :
      n * ((primePrefix test n).map Nat.pred).prod ≤ (primePrefix test n).prod :=
    euler n (Nat.le_trans (Nat.le_max_left _ _) hn)
  obtain ⟨n, hn, mass⟩ := exists_large_extension_mass (primePrefix test) (newPrimes test) start
    prefixValid lowerProduct (prime_prefix_append test)
  let m := nextLevel n
  have grow : n ≤ m := Nat.le_add_right _ _
  have nLarge : 3 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have mLarge : 3 ≤ m := Nat.le_trans nLarge grow
  have listUnique : (newPrimes test n).Nodup :=
    List.Pairwise.filter _ (List.nodup_range' (step := 1))
  have inWindow (p : Nat) (hp : p ∈ newPrimes test n) :
      2 ^ (10 * m) < p ∧ p ≤ 2 ^ (11 * m) ∧ p % 2 = 1 ∧ PrimeCancellation p := by
    obtain ⟨above, below, isPrime⟩ := new_prime_info hp
    have power : 2 ^ (10 * m) ≤ ceiling n :=
      Nat.pow_le_pow_right (by decide) (next_level_covered n)
    have two : 2 < p := by
      have h : 2 ^ 1 ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_le_of_lt h above
    exact ⟨Nat.lt_of_le_of_lt power above, below, spec.odd p isPrime two, spec.cancel p isPrime⟩
  have result := large_exception_window mLarge (newPrimes test n) listUnique inWindow
    (fun p hp q hq ne => spec.coprime p q (new_prime_info hp).2.2 (new_prime_info hq).2.2 ne)
    mass (exceptions (cutoff m)) (fun p hp k cert => reported (cutoff m) p k (new_prime_info hp).2.2 cert)
  have notSmall : N ≤ cutoff m := by
    calc
      N ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      _ ≤ m := grow
      _ ≤ 2 ^ m := Nat.le_trans (Nat.le_succ _) (index_le_pow m)
      _ ≤ cutoff m := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨cutoff m, notSmall, result⟩


end HexagonalAggregate

namespace HexagonalKummer

open HexagonalAggregate HexagonalElementary

def testPrime (p : Nat) : Bool := decide p.Prime

theorem testPrime_iff (p : Nat) : testPrime p = true ↔ p.Prime := by
  simp [testPrime]

theorem primeMask : PrimeMask testPrime where
  two p h := ((testPrime_iff p).mp h).two_le
  odd p h two := ((testPrime_iff p).mp h).mod_two_eq_one_iff_ne_two.mpr (ne_of_gt two)
  cancel p h := fun a b div => ((testPrime_iff p).mp h).dvd_mul.mp div
  coprime p q hp hq ne := (Nat.coprime_primes ((testPrime_iff p).mp hp)
    ((testPrime_iff q).mp hq)).mpr ne

theorem blocked_binomial {p m : Nat} (hp : p.Prime)
    (safe : HexagonalCarry.NoCarry p m) : ¬ p ∣ (m + m).choose m := by
  let bound := Nat.log p (m + m) + 1
  have h := Nat.factorization_choose' (n := m) (k := m) (b := bound) hp
    (by dsimp only [bound]; omega)
  have empty : ((Finset.Ico 1 bound).filter (fun i => p ^ i ≤ m % (p ^ i) + m % (p ^ i))) =
      ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi hits
    have lower := (Finset.mem_Ico.mp hi).1
    have blocked := safe i (by omega)
    omega
  have valuation : ((m + m).choose m).factorization p = 0 := by
    rw [h, empty, Finset.card_empty]
  intro div
  have nonzero : (m + m).choose m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have p1 : p ^ 1 ∣ (m + m).choose m := by simpa only [pow_one] using div
  have positive := (hp.pow_dvd_iff_le_factorization nonzero).mp p1
  omega

theorem certificate_blocks_divisibility (X p k : Nat) (hp : testPrime p = true)
    (hc : Certificate p X k) :
    ¬ 2 * (k * (2 * k - 1)) ∣ (2 * (k * (2 * k - 1))).choose (k * (2 * k - 1)) := by
  obtain ⟨_, _, pDiv, safe⟩ := hc
  intro term
  have primeDiv := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pDiv (2 * k - 1)) 2
  have excluded := blocked_binomial ((testPrime_iff p).mp hp) safe
  exact excluded (by simpa only [two_mul] using primeDiv.trans term)


end HexagonalKummer

namespace HexagonalConclusion

open HexagonalAggregate HexagonalElementary HexagonalKummer

private noncomputable def exceptions (X : Nat) : List Nat := by
  classical
  exact (List.range' 1 X).filter
    (fun k => decide (¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k)))

private theorem exception_count (X : Nat) :
    (exceptions X).length =
      ((Finset.Icc 1 X).filter (fun k =>
        ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))).card := by
  classical
  have nd : (exceptions X).Nodup := by
    unfold exceptions
    exact List.Pairwise.filter _ List.nodup_range'
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  rw [exceptions, List.toFinset_filter, List.toFinset_range'_1_1]
  all_goals
    ext k
    simp

private theorem report (X p k : Nat) (hp : testPrime p = true) (hc : Certificate p X k) :
    k ∈ exceptions X := by
  classical
  have forbidden := certificate_blocks_divisibility X p k hp hc
  obtain ⟨kPos, kBound, _, _⟩ := hc
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩, decide_eq_true ?_⟩
  intro term
  let m := OMA.S_oeis_a067348.hex k
  have divides := term.2
  change 2 * m ∣ (2 * m).choose ((2 * m) / 2) at divides
  exact forbidden (by
    simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2), m,
      OMA.S_oeis_a067348.hex] using divides)

theorem disproof_of_euler
    (euler : ∀ n : Nat, 3 ≤ n →
      n * ((primePrefix testPrime n).map Nat.pred).prod ≤ (primePrefix testPrime n).prod) :
    ¬ (type_of% @OMA.S_oeis_a067348.main) := by
  intro contrary
  have cPos : (0 : ℝ) < 204800 := by norm_num
  have eventuallySmall := (tendsto_order.1 contrary).2 (1 / 204800 : ℝ) (one_div_pos.mpr cPos)
  obtain ⟨N, bound⟩ := Filter.eventually_atTop.1 eventuallySmall
  obtain ⟨X, hX, many⟩ := arbitrarily_large_exception_counts testPrime primeMask euler
    exceptions report (max N 1)
  have xPos : (0 : ℝ) < X := by
    exact_mod_cast (Nat.lt_of_lt_of_le (show 0 < 1 by decide) (Nat.le_trans (Nat.le_max_right _ _) hX))
  have small := (div_lt_iff₀ xPos).mp (bound X (Nat.le_trans (Nat.le_max_left _ _) hX))
  rw [exception_count] at many
  have large : (X : ℝ) < 204800 *
      (((Finset.Icc 1 X).filter (fun k => ¬ OMA.S_oeis_a067348.IsTerm
        (2 * OMA.S_oeis_a067348.hex k))).card : ℝ) := by
    exact_mod_cast many
  have scaled := mul_lt_mul_of_pos_left small cPos
  rw [← mul_assoc, mul_one_div, div_self (ne_of_gt cPos), one_mul] at scaled
  exact (not_lt.mpr scaled.le) large


end HexagonalConclusion

namespace HexagonalDyadic

open scoped BigOperators

private theorem reciprocal_block (a : Nat) (ha : 0 < a) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ioc a (2 * a), (k : ℝ)⁻¹ := by
  have card : (Finset.Ioc a (2 * a)).card = a := by
    rw [Nat.card_Ioc]
    omega
  have apos : (0 : ℝ) < a := by exact_mod_cast ha
  calc
    (1 / 2 : ℝ) = ∑ _ ∈ Finset.Ioc a (2 * a), ((2 * a : Nat) : ℝ)⁻¹ := by
      rw [Finset.sum_const, card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      symm
      have twoNe : (2 : ℝ) ≠ 0 := by norm_num
      apply (mul_inv_eq_iff_eq_mul₀ (mul_ne_zero twoNe (ne_of_gt apos))).mpr
      rw [← mul_assoc, div_mul_cancel₀ _ twoNe, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨lower, upper⟩ := Finset.mem_Ioc.mp hk
      have kp : (0 : ℝ) < k := by exact_mod_cast (Nat.lt_trans ha lower)
      have ap : (0 : ℝ) < ((2 * a : Nat) : ℝ) := by exact_mod_cast (show 0 < 2 * a by omega)
      exact (inv_le_inv₀ ap kp).mpr (by exact_mod_cast upper)

private theorem dyadic (r : Nat) :
    (r : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : Nat) (2 ^ r), (k : ℝ)⁻¹ := by
  induction r with
  | zero =>
      simpa only [Nat.cast_zero, zero_div] using
        (Finset.sum_nonneg (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k)) :
          0 ≤ ∑ k ∈ Finset.Icc (1 : Nat) (2 ^ (0 : Nat)), (k : ℝ)⁻¹)
  | succ r ih =>
      let a : Nat := 2 ^ r
      have ha : 0 < a := Nat.pow_pos (by decide)
      have separated : Disjoint (Finset.Icc 1 a) (Finset.Ioc a (2 * a)) := by
        refine Finset.disjoint_left.mpr fun k hk hl => ?_
        exact (Nat.not_lt_of_ge (Finset.mem_Icc.mp hk).2) (Finset.mem_Ioc.mp hl).1
      have union : Finset.Icc 1 a ∪ Finset.Ioc a (2 * a) = Finset.Icc 1 (2 * a) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have joined := add_le_add ih (reciprocal_block a ha)
      change (r : ℝ) / 2 + 1 / 2 ≤ (∑ k ∈ Finset.Icc 1 a, (k : ℝ)⁻¹) + _ at joined
      rw [← Finset.sum_union separated, union] at joined
      rw [Nat.cast_succ, add_div, pow_succ']
      exact joined

theorem dyadic_harmonic (n : Nat) :
    (n : ℝ) ≤ ∑ k ∈ Finset.Icc (1 : Nat) (2 ^ (11 * n)), (k : ℝ)⁻¹ := by
  apply le_trans ?_ (dyadic (11 * n))
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)


end HexagonalDyadic

namespace HexagonalEulerFinite

open scoped BigOperators
open HexagonalAggregate HexagonalKummer

private theorem geometric_factor (p e : Nat) (hp : p.Prime) :
    (p - 1) * (∑ j ∈ Finset.range (e + 1), p ^ j) ≤ p ^ e * p := by
  have shift : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rw [shift, pow_succ] at h
  rw [Nat.mul_comm (p - 1)]
  omega

private theorem factorial_factors (Y : Nat) :
    (Nat.factorial Y).primeFactors = (Y + 1).primesBelow := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero Y), Nat.mem_primesBelow]
  exact ⟨fun ⟨hp, hd⟩ => ⟨Nat.lt_succ_of_le (hp.dvd_factorial.mp hd), hp⟩,
    fun ⟨hy, hp⟩ => ⟨hp, hp.dvd_factorial.mpr (Nat.le_of_lt_succ hy)⟩⟩

private theorem factorial_upper (Y : Nat) :
    (∏ p ∈ (Y + 1).primesBelow, (p - 1)) * (∑ d ∈ (Nat.factorial Y).divisors, d) ≤
      Nat.factorial Y * ∏ p ∈ (Y + 1).primesBelow, p := by
  let F := Nat.factorial Y
  have fnz : F ≠ 0 := Nat.factorial_ne_zero Y
  have factors : F.primeFactors = (Y + 1).primesBelow := factorial_factors Y
  calc
    _ = ∏ p ∈ F.primeFactors, (p - 1) * (∑ j ∈ Finset.range (F.factorization p + 1), p ^ j) := by
      rw [← factors, Finset.prod_mul_distrib, Nat.sum_divisors fnz]
    _ ≤ ∏ p ∈ F.primeFactors, p ^ F.factorization p * p := by
      exact Finset.prod_le_prod' (fun p hp => geometric_factor p _ (Nat.prime_of_mem_primeFactors hp))
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization fnz, factors]

private theorem factorial_lower (Y n : Nat)
    (harmonic : (n : ℝ) ≤ ∑ k ∈ Finset.Icc (1 : Nat) Y, (k : ℝ)⁻¹) :
    n * Nat.factorial Y ≤ ∑ d ∈ (Nat.factorial Y).divisors, d := by
  let F := Nat.factorial Y
  have fnz : F ≠ 0 := Nat.factorial_ne_zero Y
  have included : Finset.Icc 1 Y ⊆ F.divisors := by
    intro k hk
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hk
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial lo hi, fnz⟩
  have scale : (F : ℝ) * (∑ k ∈ Finset.Icc (1 : Nat) Y, (k : ℝ)⁻¹) =
      ((∑ k ∈ Finset.Icc (1 : Nat) Y, F / k : Nat) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have kd := (Nat.mem_divisors.mp (included hk)).1
    have knz : (k : ℝ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    rw [Nat.cast_div kd knz, div_eq_mul_inv]
  have scaled := mul_le_mul_of_nonneg_left harmonic (Nat.cast_nonneg F : (0 : ℝ) ≤ F)
  rw [scale] at scaled
  have first : F * n ≤ ∑ k ∈ Finset.Icc (1 : Nat) Y, F / k := by exact_mod_cast scaled
  have more : (∑ k ∈ Finset.Icc (1 : Nat) Y, F / k) ≤ ∑ k ∈ F.divisors, F / k :=
    Finset.sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => Nat.zero_le _)
  have flip : (∑ k ∈ F.divisors, F / k) = ∑ k ∈ F.divisors, k :=
    Nat.sum_div_divisors F id
  rw [Nat.mul_comm n]
  exact first.trans (more.trans_eq flip)

theorem euler_from_harmonic (n : Nat)
    (harmonic : (n : ℝ) ≤ ∑ k ∈ Finset.Icc (1 : Nat) (2 ^ (11 * n)), (k : ℝ)⁻¹) :
    n * ((primePrefix testPrime n).map Nat.pred).prod ≤ (primePrefix testPrime n).prod := by
  let Y : Nat := 2 ^ (11 * n)
  let F := Nat.factorial Y
  let primes := (Y + 1).primesBelow
  let A := ∏ p ∈ primes, p
  let D := ∏ p ∈ primes, (p - 1)
  let P := primePrefix testPrime n
  have listEq : P = (List.range (Y + 1)).filter testPrime := by
    rw [List.range_eq_range']
    rfl
  have nd : P.Nodup := by
    rw [listEq]
    exact List.Pairwise.filter _ List.nodup_range
  have finsetEq : P.toFinset = primes := by
    rw [listEq, List.toFinset_filter, List.toFinset_range]
    ext p
    simp only [primes, Finset.mem_filter, Finset.mem_range, Nat.mem_primesBelow, testPrime_iff]
  have prodA : A = P.prod := by
    unfold A
    rw [← finsetEq, List.prod_toFinset _ nd]
    simp
  have prodD : D = (P.map Nat.pred).prod := by
    unfold D
    rw [← finsetEq, List.prod_toFinset _ nd]
    change (P.map (fun p : Nat => p - 1)).prod = (P.map (fun p : Nat => p.pred)).prod
    simp only [Nat.pred_eq_sub_one]
  have lower := factorial_lower Y n harmonic
  have upper := factorial_upper Y
  have scaled : F * (n * D) ≤ F * A := by
    calc
      _ = D * (n * F) := by ac_rfl
      _ ≤ D * (∑ d ∈ F.divisors, d) := Nat.mul_le_mul_left D lower
      _ ≤ _ := upper
  have result := Nat.le_of_mul_le_mul_left scaled (Nat.factorial_pos Y)
  rw [prodA, prodD] at result
  exact result


end HexagonalEulerFinite

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a067348.main) :=
  HexagonalConclusion.disproof_of_euler fun n _ =>
    HexagonalEulerFinite.euler_from_harmonic n (HexagonalDyadic.dyadic_harmonic n)
