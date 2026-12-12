import Mathlib

/-!
Prime-power cyclotomic factors of the polynomial whose exponents are divisors.
The exponent layers separate classes divisible by p from classes prime to p.
-/

noncomputable section

open scoped BigOperators

namespace MO234468

def countMod (m r : ℕ) (xs : List ℕ) : ℕ :=
  (xs.filter (fun x => x % m = r)).length

theorem count_cons (m r x : ℕ) (xs : List ℕ) :
    countMod m r (x :: xs) = (if x % m = r then 1 else 0) + countMod m r xs := by
  by_cases h : x % m = r <;> simp [countMod, h, Nat.add_comm]

theorem count_append (m r : ℕ) (xs ys : List ℕ) :
    countMod m r (xs ++ ys) = countMod m r xs + countMod m r ys := by
  simp [countMod]

private theorem count_avoid (m r : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x % m ≠ r) :
    countMod m r xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_cons, if_neg (h x (by simp)), zero_add]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem count_all (m r : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x % m = r) :
    countMod m r xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_cons, if_pos (h x (by simp)), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact Nat.add_comm _ _

theorem count_sum (m : ℕ) (hm : 0 < m) (xs : List ℕ) :
    (∑ r ∈ Finset.range m, countMod m r xs) = xs.length := by
  induction xs with
  | nil => simp [countMod]
  | cons x xs ih =>
    simp only [count_cons, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
      Nat.mod_lt x hm, if_true, ih, List.length_cons]
    exact Nat.add_comm _ _

private theorem mod_restrict (x p q : ℕ) : (x % (p*q)) % p = x % p :=
  Nat.mod_mod_of_dvd x ⟨q,rfl⟩

private theorem block_mod (p q r k : ℕ) : (r+k*(p*q)) % p = r % p := by
  have hh : (k*(p*q)) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨k*q,by ac_rfl⟩
  rw [Nat.add_mod, hh, Nat.add_zero, Nat.mod_mod]

private theorem count_units_zero (p q r : ℕ) (xs : List ℕ)
    (hU : ∀ x ∈ xs, x % p ≠ 0) (hr : r % p = 0) :
    countMod (p*q) r xs = 0 := by
  apply count_avoid
  intro x hx hxr
  exact hU x hx ((mod_restrict x p q).symm.trans ((congrArg (· % p) hxr).trans hr))

private theorem count_scaled_avoid (p q r : ℕ) (ys : List ℕ) (hr : r % p ≠ 0) :
    countMod (p*q) r (ys.map (p*·)) = 0 := by
  apply count_avoid
  intro x hx hxr
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  have hh := congrArg (· % p) hxr
  rw [mod_restrict] at hh
  exact hr (hh.symm.trans (by simp))

theorem count_scaled (p q r : ℕ) (hp : 0 < p) (ys : List ℕ) :
    countMod (p*q) (p*r) (ys.map (p*·)) = countMod q r ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, count_cons, Nat.mul_mod_mul_left, ih]
    by_cases h : y % q = r
    · simp [h]
    · have hh : p * (y % q) ≠ p * r := fun e => h (Nat.eq_of_mul_eq_mul_left hp e)
      simp [h,hh]

/-- For fixed r below q, all coefficients in the block r + k*q must agree. -/
def Uniform (p q : ℕ) (xs : List ℕ) : Prop :=
  ∀ r < q, ∀ k < p, countMod (p*q) (r+k*q) xs = countMod (p*q) r xs

theorem uniform_append_scale (p q : ℕ) (hp : 0 < p) (xs ys : List ℕ)
    (hU : ∀ x ∈ xs, x % p ≠ 0) :
    Uniform p (p*q) (xs ++ ys.map (p*·)) ↔
      Uniform p (p*q) xs ∧ Uniform p q ys := by
  let zs := xs ++ ys.map (p*·)
  let M := p*(p*q)
  have hbase (r : ℕ) (hr : r % p ≠ 0) : countMod M r zs = countMod M r xs := by
    change countMod (p*(p*q)) r (xs ++ ys.map (p*·)) = countMod (p*(p*q)) r xs
    rw [count_append, count_scaled_avoid p (p*q) r ys hr, Nat.add_zero]
  have hscale (t k : ℕ) :
      countMod M (p*t + k*(p*q)) zs = countMod (p*q) (t+k*q) ys := by
    change countMod (p*(p*q)) _ (xs ++ ys.map (p*·)) = _
    rw [show p*t + k*(p*q) = p*(t+k*q) by ring, count_append,
      count_units_zero p (p*q) _ xs hU (by simp), zero_add, count_scaled p (p*q) _ hp ys]
  have hsmall (t : ℕ) : countMod M (p*t) zs = countMod (p*q) t ys := by
    simpa only [zero_mul,add_zero] using hscale t 0
  constructor
  · intro h
    constructor
    · intro r hr k hk
      have hm := block_mod p q r k
      by_cases hz : r%p = 0
      · exact (count_units_zero p (p*q) _ xs hU (hm.trans hz)).trans
          (count_units_zero p (p*q) r xs hU hz).symm
      · have hh : countMod M (r+k*(p*q)) zs = countMod M r zs := h r hr k hk
        rw [hbase _ (fun hzero => hz (hm.symm.trans hzero)), hbase _ hz] at hh
        exact hh
    · intro t ht k hk
      have hlt : p*t < p*q := Nat.mul_lt_mul_of_pos_left ht hp
      have hh : countMod M (p*t+k*(p*q)) zs = countMod M (p*t) zs := h (p*t) hlt k hk
      rwa [hscale, hsmall] at hh
  · rintro ⟨hx,hy⟩ r hr k hk
    change countMod M (r+k*(p*q)) zs = countMod M r zs
    by_cases hr0 : r % p = 0
    · obtain ⟨t, ht⟩ := Nat.dvd_iff_mod_eq_zero.mpr hr0
      subst r
      have hlt : t<q := (Nat.mul_lt_mul_left hp).mp hr
      rw [hscale,hsmall]
      exact hy t hlt k hk
    · have hk0 : (r+k*(p*q))%p ≠ 0 := fun h => hr0 ((block_mod p q r k).symm.trans h)
      rw [hbase _ hk0,hbase _ hr0]
      exact hx r hr k hk

/-- The list of exponents in the successive p-adic layers from 0 through a. -/
def layers (p : ℕ) (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | a+1 => xs ++ (layers p xs a).map (p*·)

theorem layers_length (p : ℕ) (xs : List ℕ) (a : ℕ) :
    (layers p xs a).length = (a+1) * xs.length := by
  induction a with
  | zero => simp [layers]
  | succ a ih =>
    simp [layers,ih,Nat.succ_mul, Nat.add_comm]
    ring

private theorem count_zero_layers (p : ℕ) (xs : List ℕ) (a : ℕ)
    (hU : ∀ x ∈ xs, x % p ≠ 0) :
    countMod p 0 (layers p xs a) = a * xs.length := by
  cases a with
  | zero => simpa [layers] using count_avoid p 0 xs hU
  | succ a =>
    rw [layers,count_append,count_avoid p 0 xs hU,zero_add]
    rw [count_all p 0 _ (by
      intro y hy
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
      simp), List.length_map, layers_length]

theorem uniform_prime_order (p a : ℕ) (xs : List ℕ) (hp : 2 ≤ p) (hxs : xs ≠ [])
    (hU : ∀ x ∈ xs, x % p ≠ 0) :
    Uniform p 1 (layers p xs a) ↔ p = 2 ∧ a = 1 := by
  have hp0 : 0 < p := by omega
  have hlen := List.length_pos_of_ne_nil hxs
  constructor
  · intro h
    have he (r : ℕ) (hr : r ∈ Finset.range p) :
        countMod p r (layers p xs a) = a*xs.length := by
      have hh := h 0 (by simp) r (Finset.mem_range.mp hr)
      simpa [count_zero_layers p xs a hU] using hh
    have hs :
        (∑ r ∈ Finset.range p, countMod p r (layers p xs a)) = p*(a*xs.length) := by
      rw [Finset.sum_congr rfl he]
      simp [Finset.sum_const]
    rw [count_sum p hp0, layers_length, ← Nat.mul_assoc] at hs
    have hpa : a+1 = p*a := Nat.eq_of_mul_eq_mul_right hlen hs
    have h' : (p-1)*a = 1 := by rw [Nat.sub_mul, one_mul, ← hpa, Nat.add_sub_cancel_left]
    have ha : a ≤ 1 := by
      have hc := Nat.mul_le_mul_right a (show 1≤p-1 by omega)
      rwa [one_mul,h'] at hc
    have ha1 : a = 1 := by
      by_contra hne
      have hzero : a = 0 := by omega
      simp [hzero] at h'
    have hp2 : p = 2 := by
      rw [ha1,mul_one] at h'
      omega
    exact ⟨hp2, ha1⟩
  · rintro ⟨rfl,rfl⟩
    intro r hr k hk
    have hr0 : r = 0 := by omega
    subst r
    have hk' : k=0 ∨ k=1 := by omega
    rcases hk' with rfl | rfl
    · rfl
    · have hOne : countMod 2 1 xs = xs.length := count_all 2 1 xs (by
        intro x hx
        have h₁ := hU x hx
        have h₂ := Nat.mod_lt x (by decide : 0 < 2)
        omega)
      have hZ : countMod 2 1 (xs.map (2*·)) = 0 := by
        simpa using count_scaled_avoid 2 1 1 xs (by decide)
      have hZero := count_zero_layers 2 xs 1 hU
      change countMod 2 1 (xs ++ xs.map (2*·)) = countMod 2 0 (layers 2 xs 1)
      rw [count_append, hOne, hZ, hZero]
      simp

/-- All lower layers reduce to the unit exponents. If the top block is
populated, uniformity forces the binary exceptional valuation. -/
theorem layers_uniform_iff (p a s : ℕ) (xs : List ℕ) (hp : 2 ≤ p) (hxs : xs ≠ [])
    (hU : ∀ x ∈ xs, x % p ≠ 0) :
    Uniform p (p^s) (layers p xs a) ↔
      (∀ j, j ≤ a → j < s → Uniform p (p^(s-j)) xs) ∧
        (a < s ∨ (p = 2 ∧ a = s+1)) := by
  have hp0 : 0 < p := by omega
  induction s generalizing a with
  | zero =>
    simpa using uniform_prime_order p a xs hp hxs hU
  | succ s ih =>
    cases a with
    | zero =>
      constructor
      · intro h
        refine ⟨?_, Or.inl (by omega)⟩
        intro j hj _
        have hj0 : j = 0 := by omega
        subst j
        simpa [layers] using h
      · intro h
        simpa [layers] using h.1 0 (by simp) (by omega)
    | succ a =>
      rw [layers, pow_succ', uniform_append_scale p (p^s) hp0 xs _ hU]
      constructor
      · rintro ⟨hbase,hs⟩
        obtain ⟨hrest,hend⟩ := (ih a).mp hs
        refine ⟨?_, by omega⟩
        intro j hj hj'
        cases j with
        | zero => simpa only [Nat.sub_zero,pow_succ'] using hbase
        | succ k =>
          simpa only [Nat.succ_sub_succ_eq_sub] using hrest k (by omega) (by omega)
      · rintro ⟨h,hend⟩
        constructor
        · simpa only [Nat.sub_zero,pow_succ'] using h 0 (by omega) (by omega)
        · apply (ih a).mpr
          refine ⟨?_, by omega⟩
          intro j hj hj'
          simpa only [Nat.succ_sub_succ_eq_sub] using h (j+1) (by omega) (by omega)

open Polynomial

def expPoly (xs : List ℕ) : ℤ[X] := (xs.map (fun d => X^d)).sum

def reduced (m : ℕ) (xs : List ℕ) : ℤ[X] := expPoly (xs.map (· % m))

@[simp] theorem expPoly_cons (x : ℕ) (xs : List ℕ) :
    expPoly (x::xs) = X^x + expPoly xs := rfl

@[simp] theorem reduced_cons (m x : ℕ) (xs : List ℕ) :
    reduced m (x::xs) = X^(x%m) + reduced m xs := rfl

theorem coeff_reduced (m r : ℕ) (xs : List ℕ) :
    (reduced m xs).coeff r = (countMod m r xs : ℤ) := by
  induction xs with
  | nil => simp [reduced,expPoly,countMod]
  | cons x xs ih =>
    simp only [reduced_cons,coeff_add,coeff_X_pow,ih,count_cons,Nat.cast_add]
    by_cases h : x%m = r
    · simp [h]
    · have hh : r ≠ x%m := fun e => h e.symm
      simp [h,hh]

theorem reduced_natDegree_lt (m : ℕ) (hm : 0 < m) (xs : List ℕ) :
    (reduced m xs).natDegree < m := by
  have h : (reduced m xs).natDegree ≤ m-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hz : countMod m n xs = 0 := count_avoid m n xs (fun x _ hx => by
      have hl := Nat.mod_lt x hm
      omega)
    rw [coeff_reduced,hz]
    rfl
  omega

private theorem pow_reduction_dvd (m x : ℕ) :
    (X^m-1 : ℤ[X]) ∣ (X^x-X^(x%m)) := by
  have hpow : (X^x : ℤ[X]) = X^(x%m) * (X^m)^(x/m) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    exact (Nat.mod_add_div x m).symm
  have hdiff : (X^x-X^(x%m) : ℤ[X]) = X^(x%m) * ((X^m)^(x/m)-1) := by
    rw [hpow]
    ring
  have hh : (X^m-1 : ℤ[X]) ∣ (X^m)^(x/m)-1 := by
    refine ⟨∑ j ∈ Finset.range (x/m), (X^m : ℤ[X])^j, ?_⟩
    rw [mul_comm,geom_sum_mul]
  rw [hdiff]
  exact dvd_mul_of_dvd_right hh _

theorem expPoly_reduction_iff (m : ℕ) (g : ℤ[X]) (hm : g ∣ X^m - 1) (xs : List ℕ) :
    g ∣ expPoly xs ↔ g ∣ reduced m xs := by
  have hd : g ∣ expPoly xs - reduced m xs := by
    induction xs with
    | nil => simp [expPoly,reduced]
    | cons x xs ih =>
      rw [expPoly_cons, reduced_cons]
      rw [show (X^x + expPoly xs) - (X^(x%m) + reduced m xs) =
        (X^x-X^(x%m))+(expPoly xs-reduced m xs) by ring]
      exact dvd_add (hm.trans (pow_reduction_dvd m x)) ih
  constructor
  · intro h
    simpa using dvd_sub h hd
  · intro h
    simpa using dvd_add hd h

/-- The polynomial formed by one representative of each position of a block. -/
def geom (p q : ℕ) : ℤ[X] := ∑ k ∈ Finset.range p, X^(k*q)

theorem geom_dvd_power_sub_one (p q : ℕ) : geom p q ∣ X^(p*q)-1 := by
  refine ⟨X^q-1, ?_⟩
  symm
  simpa only [geom, ← pow_mul, Nat.mul_comm] using geom_sum_mul (X^q : ℤ[X]) p

private theorem coeff_geom_last (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (geom p q).coeff ((p-1)*q) = 1 := by
  have hk : p-1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  rw [geom,finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem (p-1) hk (fun j _ hne => ?_)]
  · exact coeff_X_pow_self _
  · rw [coeff_X_pow, if_neg]
    intro h
    exact hne (Nat.eq_of_mul_eq_mul_right hq h).symm

theorem geom_natDegree (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (geom p q).natDegree = (p-1)*q := by
  have h_le : (geom p q).natDegree ≤ (p-1)*q := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [geom,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    have hkl : k≤p-1 := by have hv := Finset.mem_range.mp hk; omega
    have hkn := Nat.mul_le_mul_right q hkl
    rw [coeff_X_pow, if_neg (by omega)]
  exact le_antisymm h_le
    (le_natDegree_of_ne_zero (by rw [coeff_geom_last p q hp hq]; exact one_ne_zero))

theorem coeff_geom_block {p q r k : ℕ} {Q : ℤ[X]}
    (hq : 0 < q) (hQ : ∀ j ≥ q, Q.coeff j = 0) (hr : r < q) (hk : k < p) :
    (geom p q * Q).coeff (r+k*q) = Q.coeff r := by
  rw [geom,Finset.sum_mul,finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk) (fun j _ hne => ?_)]
  · exact coeff_X_pow_mul Q (k*q) r
  · rcases lt_or_gt_of_ne hne with h | h
    · have hg := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hg
      rw [coeff_X_pow_mul', if_pos (by omega)]
      exact hQ _ (by omega)
    · have hg := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hg
      rw [coeff_X_pow_mul', if_neg (by omega)]

private theorem coeff_geom_outside {p q n : ℕ} {Q : ℤ[X]}
    (hQ : ∀ j ≥ q, Q.coeff j = 0) (hn : p*q ≤ n) :
    (geom p q * Q).coeff n = 0 := by
  rw [geom,Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  rw [Nat.succ_mul] at h
  rw [coeff_X_pow_mul', if_pos (by omega)]
  exact hQ _ (by omega)

private def trunc (P : ℤ[X]) (q : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range q, monomial j (P.coeff j)

private theorem coeff_trunc (P : ℤ[X]) (q r : ℕ) :
    (trunc P q).coeff r = if r<q then P.coeff r else 0 := by
  classical
  rw [trunc,finsetSum_coeff]
  simp [coeff_monomial, Finset.sum_ite_eq, eq_comm]

/-- On a polynomial supported below p*q, divisibility by the geometric
factor is exactly equality of coefficients within each q-spaced block. -/
theorem geom_dvd_iff {p q : ℕ} {P : ℤ[X]} (hp : 0 < p) (hq : 0 < q)
    (hP : P.natDegree < p*q) :
    geom p q ∣ P ↔ ∀ r < q, ∀ k < p, P.coeff (r+k*q) = P.coeff r := by
  constructor
  · rintro ⟨Q,hPQ⟩ r hr k hk
    by_cases hz : Q = 0
    · simp [hPQ,hz]
    · have hnD : P.natDegree = (p-1)*q + Q.natDegree := by
        have hn : geom p q ≠ 0 := by
          have hc := coeff_geom_last p q hp hq
          intro h
          rw [h, coeff_zero] at hc
          exact zero_ne_one hc
        rw [hPQ,natDegree_mul hn hz,geom_natDegree p q hp hq]
      have hsplit : (p-1)*q+q=p*q := by
        rw [← Nat.succ_mul, show (p-1).succ = p by omega]
      have hQ : ∀ j ≥ q, Q.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hPQ, coeff_geom_block hq hQ hr hk]
      have hh := coeff_geom_block hq hQ hr (k:=0) hp
      simpa only [zero_mul,add_zero] using hh.symm
  · intro h
    let Q := trunc P q
    have hQ : ∀ j ≥ q, Q.coeff j = 0 := by intro j hj; simp [Q,coeff_trunc,not_lt.mpr hj]
    refine ⟨Q, ?_⟩
    ext u
    by_cases hu : u < p*q
    · let r := u%q
      let k := u/q
      have hr : r<q := Nat.mod_lt _ hq
      have hk : k<p := (Nat.div_lt_iff_lt_mul hq).mpr hu
      have heq : u=r+k*q := by
        simpa only [r,k,Nat.mul_comm] using (Nat.mod_add_div u q).symm
      rw [heq, coeff_geom_block hq hQ hr hk]
      simpa [Q,coeff_trunc,hr] using h r hr k hk
    · rw [coeff_geom_outside hQ (le_of_not_gt hu), coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < u)]

theorem geom_dvd_expPoly_iff (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (xs : List ℕ) :
    geom p q ∣ expPoly xs ↔ Uniform p q xs := by
  rw [expPoly_reduction_iff (p*q) _ (geom_dvd_power_sub_one p q),
    geom_dvd_iff hp hq (reduced_natDegree_lt _ (Nat.mul_pos hp hq) xs)]
  simp [Uniform,coeff_reduced]

theorem cyclotomic_eq_geom {p : ℕ} (hp : p.Prime) (s : ℕ) :
    cyclotomic (p^(s+1)) ℤ = geom p (p^s) := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp, geom]
  apply Finset.sum_congr rfl
  intro k _
  rw [← pow_mul, Nat.mul_comm (p^s) k]

theorem cyclotomic_expPoly_iff {p : ℕ} (hp : p.Prime) (s : ℕ) (xs : List ℕ) :
    cyclotomic (p^(s+1)) ℤ ∣ expPoly xs ↔ Uniform p (p^s) xs := by
  rw [cyclotomic_eq_geom hp s, geom_dvd_expPoly_iff p (p^s) hp.pos (pow_pos hp.pos s) xs]

def divisorPoly (n : ℕ) : ℤ[X] := ∑ d ∈ n.divisors, X^d

private theorem divisor_split {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) (a : ℕ) :
    (p^(a+1)*b).divisors =
      b.divisors ∪ ((p^a*b).divisors.image (p*·)) := by
  classical
  have hb : b ≠ 0 := fun h => hpb (h ▸ dvd_zero p)
  have hN : p^(a+1)*b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hb
  have hM : p^a*b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hb
  ext d
  constructor
  · intro hd
    have hD := (Nat.mem_divisors.mp hd).1
    by_cases h : p ∣ d
    · obtain ⟨t, rfl⟩ := h
      obtain ⟨z, hz⟩ := hD
      have hh : p*(p^a*b)=p*(t*z) := by simpa only [pow_succ',mul_assoc] using hz
      have hdiv : t ∣ p^a*b := ⟨z, Nat.eq_of_mul_eq_mul_left hp.pos hh⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨t, Nat.mem_divisors.mpr ⟨hdiv,hM⟩,rfl⟩)
    · have hc : d.Coprime (p^(a+1)) := ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right _
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hD,hb⟩)
  · intro hd
    rcases Finset.mem_union.mp hd with h | h
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp h).1 _,hN⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨z, hz⟩ := (Nat.mem_divisors.mp ht).1
      refine Nat.mem_divisors.mpr ⟨⟨z,?_⟩,hN⟩
      rw [pow_succ',mul_assoc,hz,mul_assoc]

private theorem divisor_split_disjoint {p b : ℕ} (hpb : ¬ p ∣ b) (a : ℕ) :
    Disjoint b.divisors ((p^a*b).divisors.image (p*·)) := by
  apply Finset.disjoint_left.mpr
  intro d hd hi
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hi
  exact hpb ((show p ∣ d from ⟨t,ht.symm⟩).trans (Nat.mem_divisors.mp hd).1)

/-- Summing any function on the recursively generated layers amounts to
summing it once per divisor. -/
theorem sum_divisor_layers {A : Type*} [AddCommMonoid A] {p b : ℕ}
    (hp : p.Prime) (hpb : ¬ p ∣ b) (a : ℕ) (f : ℕ → A) :
    ((layers p b.divisors.toList a).map f).sum = ∑ d ∈ (p^a*b).divisors, f d := by
  classical
  induction a generalizing f with
  | zero =>
    simpa only [layers,pow_zero,one_mul] using Finset.sum_map_toList b.divisors f
  | succ a ih =>
    rw [layers,List.map_append,List.sum_append, Finset.sum_map_toList,List.map_map,ih,
      divisor_split hp hpb, Finset.sum_union (divisor_split_disjoint hpb a)]
    congr 1
    have hInj : Set.InjOn (fun x : ℕ => p*x) ↑((p^a*b).divisors) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    simp only [Finset.sum_image hInj, Function.comp_apply]

theorem divisor_expPoly_layers {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) (a : ℕ) :
    expPoly (layers p b.divisors.toList a) = divisorPoly (p^a*b) :=
  sum_divisor_layers hp hpb a (fun d => X^d)

/-- A complete criterion for any prime power, with zero-based index s for
the cyclotomic order p^(s+1). -/
theorem cyclotomic_divisor_iff {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) (a s : ℕ) :
    cyclotomic (p^(s+1)) ℤ ∣ divisorPoly (p^a*b) ↔
      (∀ j, j ≤ a → j < s → cyclotomic (p^((s-j)+1)) ℤ ∣ divisorPoly b) ∧
        (a < s ∨ (p = 2 ∧ a = s+1)) := by
  let xs := b.divisors.toList
  have hb : b ≠ 0 := fun h => hpb (h ▸ dvd_zero p)
  have h1 : (1 : ℕ) ∈ xs := Finset.mem_toList.mpr (Nat.one_mem_divisors.mpr hb)
  have hne : xs ≠ [] := fun h => by simp [h] at h1
  have hU : ∀ d ∈ xs, d % p ≠ 0 := by
    intro d hd hz
    have hdv := Nat.mem_divisors.mp (Finset.mem_toList.mp hd)
    exact hpb ((Nat.dvd_iff_mod_eq_zero.mpr hz).trans hdv.1)
  have hd : expPoly xs = divisorPoly b := Finset.sum_map_toList _ _
  rw [← divisor_expPoly_layers hp hpb a, cyclotomic_expPoly_iff hp,
    layers_uniform_iff p a s xs hp.two_le hne hU]
  simp only [← hd, cyclotomic_expPoly_iff hp]

theorem prime_power_decomposition {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ a b : ℕ, ¬ p ∣ b ∧ n = p^a*b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨b, rfl⟩ := h
      have hb : b ≠ 0 := fun h => hn (by simp [h])
      have hlt : b < p*b := by
        have h := Nat.mul_lt_mul_of_pos_right (show 1 < p from hp.two_le) (Nat.pos_of_ne_zero hb)
        simpa using h
      obtain ⟨a,c,hc,hbEq⟩ := ih b hlt hb
      exact ⟨a+1,c,hc,by rw [pow_succ',mul_assoc,← hbEq]⟩
    · exact ⟨0,n,h,by simp⟩

theorem linear_factor_iff {b : ℕ} (h : ¬ 2 ∣ b) (a : ℕ) :
    (X+1 : ℤ[X]) ∣ divisorPoly (2^a*b) ↔ a = 1 := by
  have hh : cyclotomic (2^(0+1)) ℤ = X+1 := by
    rw [cyclotomic_eq_geom Nat.prime_two 0]
    simp [geom,Finset.sum_range_succ, add_comm]
  simpa [hh] using cyclotomic_divisor_iff Nat.prime_two h a 0

theorem odd_prime_factor_absent {p n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hn : n ≠ 0) :
    ¬ cyclotomic p ℤ ∣ divisorPoly n := by
  obtain ⟨a,b,hpb,rfl⟩ := prime_power_decomposition hp hn
  have hh := cyclotomic_divisor_iff hp hpb a 0
  simpa [hodd] using (not_congr hh).mpr (by simp [hodd])

end MO234468

#print axioms MO234468.uniform_append_scale
#print axioms MO234468.uniform_prime_order
#print axioms MO234468.layers_uniform_iff
#print axioms MO234468.expPoly_reduction_iff
#print axioms MO234468.geom_dvd_iff
#print axioms MO234468.cyclotomic_expPoly_iff
#print axioms MO234468.sum_divisor_layers
#print axioms MO234468.cyclotomic_divisor_iff
#print axioms MO234468.prime_power_decomposition
#print axioms MO234468.linear_factor_iff
#print axioms MO234468.odd_prime_factor_absent
