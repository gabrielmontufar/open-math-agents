import Mathlib

/-! Finite two-sided bounds for the central binomial question MO419459. -/

open Finset

namespace MO419459.Bounds

def digitSet (p d : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => ((digitSet p d k).product (range d)).image (fun a => p * a.1 + a.2)

private theorem append_digit {p d k a u : ℕ} (hu : u ∈ digitSet p d k) (ha : a < d) :
    p * u + a ∈ digitSet p d (k + 1) :=
  mem_image.mpr ⟨(u, a), mem_product.mpr ⟨hu, mem_range.mpr ha⟩, rfl⟩

private theorem zero_mem_digits {p d : ℕ} (hd : 0 < d) (k : ℕ) :
    0 ∈ digitSet p d k := by
  induction k with
  | zero => simp [digitSet]
  | succ k ih => simpa using append_digit (a := 0) ih hd

private theorem mem_digits_succ {p d k n : ℕ} (hp : 0 < p) (hd : d ≤ p) :
    n ∈ digitSet p d (k + 1) ↔ n % p < d ∧ n / p ∈ digitSet p d k := by
  constructor
  · intro hn
    obtain ⟨⟨q, a⟩, hqa, rfl⟩ := mem_image.mp hn
    obtain ⟨hq, ha⟩ := mem_product.mp hqa
    have ha' := mem_range.mp ha
    have hap := lt_of_lt_of_le ha' hd
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hap, Nat.mul_add_div hp,
      Nat.div_eq_of_lt hap, Nat.add_zero] using And.intro ha' hq
  · rintro ⟨ha, hq⟩
    simpa only [Nat.div_add_mod] using append_digit hq ha

theorem card_digits {p d : ℕ} (hp : 0 < p) (hd : d ≤ p) (k : ℕ) :
    (digitSet p d k).card = d ^ k := by
  induction k with
  | zero => simp [digitSet]
  | succ k ih =>
    have injective : Set.InjOn (fun a : ℕ × ℕ => p * a.1 + a.2)
        ↑((digitSet p d k).product (range d)) := by
      rintro ⟨u, a⟩ ha ⟨v, b⟩ hb eq
      have hap := lt_of_lt_of_le (mem_range.mp (mem_product.mp ha).2) hd
      have hbp := lt_of_lt_of_le (mem_range.mp (mem_product.mp hb).2) hd
      have eq' : p * u + a = p * v + b := eq
      have dmod := congrArg (· % p) eq'
      have qdiv := congrArg (· / p) eq'
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hap, Nat.mod_eq_of_lt hbp] at dmod
      simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt hap, Nat.div_eq_of_lt hbp,
        Nat.add_zero] at qdiv
      exact Prod.ext qdiv dmod
    rw [digitSet, card_image_of_injOn injective, product_eq_sprod, card_product, ih,
      card_range, pow_succ]

private theorem digits_lt_pow {p d : ℕ} (hd : d ≤ p) {k n : ℕ} (hn : n ∈ digitSet p d k) :
    n < p ^ k := by
  induction k generalizing n with
  | zero => simpa [digitSet] using hn
  | succ k ih =>
    obtain ⟨⟨q, a⟩, hqa, rfl⟩ := mem_image.mp hn
    obtain ⟨hq, ha⟩ := mem_product.mp hqa
    have small : a < p := lt_of_lt_of_le (mem_range.mp ha) hd
    have qbound : q + 1 ≤ p ^ k := ih hq
    have below : p * q + a < p * p ^ k := calc
      p * q + a < p * q + p := Nat.add_lt_add_left small _
      _ = p * (q + 1) := (Nat.mul_succ _ _).symm
      _ ≤ p * p ^ k := Nat.mul_le_mul_left p qbound
    simpa only [pow_succ'] using below

private theorem append_suffix {p d : ℕ} {k b u v : ℕ}
    (hu : u ∈ digitSet p d k) (hv : v ∈ digitSet p d b) :
    p ^ b * u + v ∈ digitSet p d (k + b) := by
  induction b generalizing v with
  | zero =>
    have : v = 0 := by simpa [digitSet] using hv
    simp [this, hu]
  | succ b ih =>
    obtain ⟨⟨v, a⟩, hva, rfl⟩ := mem_image.mp hv
    obtain ⟨hv, ha⟩ := mem_product.mp hva
    have h := append_digit (ih hv) (mem_range.mp ha)
    change p ^ (b + 1) * u + (p * v + a) ∈ digitSet p d ((k + b) + 1)
    rw [pow_succ]
    convert h using 1
    ring

private theorem grow_by_one {m : ℕ} [NeZero m] (s : Finset (ZMod m))
    (hn : s.Nonempty) (proper : s.card < m) :
    s.card < (s ∪ s.image (fun x => x + 1)).card := by
  by_contra! no_growth
  have same : s = s ∪ s.image (fun x => x + 1) :=
    eq_of_subset_of_card_le subset_union_left no_growth
  have step {x : ZMod m} (hx : x ∈ s) : x + 1 ∈ s :=
    same.symm ▸ mem_union_right s (mem_image_of_mem _ hx)
  obtain ⟨x, hx⟩ := hn
  have walk (n : ℕ) : x + (n : ZMod m) ∈ s := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [Nat.cast_succ, add_assoc] using step ih
  have all : s = univ := by
    apply eq_univ_of_forall
    intro y
    have incoming := walk (y - x).val
    rw [ZMod.natCast_zmod_val, add_comm x, sub_add_cancel] at incoming
    exact incoming
  rw [all, card_univ, ZMod.card] at proper
  exact (lt_irrefl _) proper

private def reachable (p d m k : ℕ) : Finset (ZMod m) :=
  (digitSet p d k).image (fun n : ℕ => (n : ZMod m))

private theorem reachable_card {p d m : ℕ} [NeZero m] (hd : 2 ≤ d)
    (coprime : Nat.Coprime p m) (k : ℕ) :
    min m (k + 1) ≤ (reachable p d m k).card := by
  induction k with
  | zero => simp [reachable, digitSet]
  | succ k ih =>
    let u := ZMod.unitOfCoprime p coprime
    have cancel : Function.Injective (fun z : ZMod m => (p : ZMod m) * z) := by
      intro x y h
      change (u : ZMod m) * x = (u : ZMod m) * y at h
      have eq := congrArg (fun z : ZMod m => (↑(u⁻¹) : ZMod m) * z) h
      simpa [← mul_assoc] using eq
    let s := (reachable p d m k).image (fun z : ZMod m => (p : ZMod m) * z)
    have card_eq : s.card = (reachable p d m k).card := card_image_of_injective _ cancel
    have move (a : ℕ) (ha : a < d) {y : ZMod m} (hy : y ∈ s) :
        y + (a : ZMod m) ∈ reachable p d m (k + 1) := by
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨p * n + a, append_digit hn ha, by simp only [Nat.cast_add, Nat.cast_mul]⟩
    have containing : s ∪ s.image (fun z => z + 1) ⊆ reachable p d m (k + 1) := by
      intro y hy
      rcases mem_union.mp hy with direct | shifted
      · simpa using move 0 (by omega) direct
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp shifted
        simpa using move 1 (by omega) hz
    have old_containing : s ⊆ reachable p d m (k + 1) :=
      subset_trans subset_union_left containing
    rw [← card_eq] at ih
    by_cases proper : s.card < m
    · have has_zero : (0 : ZMod m) ∈ reachable p d m k :=
        mem_image.mpr ⟨0, zero_mem_digits (by omega) k, by simp⟩
      have any : s.Nonempty := ⟨_, mem_image_of_mem _ has_zero⟩
      have growth := lt_of_lt_of_le (grow_by_one s any proper) (card_le_card containing)
      have hk : k + 1 < m := by
        by_contra! enough
        rw [min_eq_left enough] at ih
        omega
      rw [min_eq_right hk.le] at ih
      exact (min_le_right _ _).trans (by omega)
    · exact (min_le_left _ _).trans ((Nat.le_of_not_gt proper).trans (card_le_card old_containing))

/-- Every residue has a representative using only the allowed digits in at most m-1 positions. -/
theorem residue_at_depth {p d m : ℕ} [NeZero m] (hd : 2 ≤ d)
    (coprime : Nat.Coprime p m) (z : ZMod m) :
    ∃ n ∈ digitSet p d (m - 1), (n : ZMod m) = z := by
  have positive : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have many := reachable_card hd coprime (m - 1)
  rw [show m - 1 + 1 = m by omega, min_self] at many
  have all : reachable p d m (m - 1) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa only [card_univ, ZMod.card] using many
  have present : z ∈ reachable p d m (m - 1) := by rw [all]; exact mem_univ z
  exact mem_image.mp present

/-- At least one continuation of each k-digit prefix lands in the chosen residue. -/
theorem lower_residue_count {p d m : ℕ} [NeZero m] (hp : 0 < p)
    (hd : 2 ≤ d) (hdp : d ≤ p) (coprime : Nat.Coprime p m) (k : ℕ) (z : ZMod m) :
    d ^ k ≤ ((digitSet p d (k + (m - 1))).filter (fun n : ℕ => (n : ZMod m) = z)).card := by
  classical
  let b := m - 1
  let chosen (u : ℕ) := Classical.choose
    (residue_at_depth hd coprime (z - (↑(p ^ b * u) : ZMod m)))
  have chosen_mem (u : ℕ) : chosen u ∈ digitSet p d b :=
    (Classical.choose_spec (residue_at_depth hd coprime _)).1
  have chosen_cast (u : ℕ) : (chosen u : ZMod m) = z - (↑(p ^ b * u) : ZMod m) :=
    (Classical.choose_spec (residue_at_depth hd coprime _)).2
  let f (u : ℕ) := p ^ b * u + chosen u
  have recover (u : ℕ) : f u / p ^ b = u := by
    dsimp [f]
    rw [Nat.mul_add_div (pow_pos hp _), Nat.div_eq_of_lt (digits_lt_pow hdp (chosen_mem u)),
      Nat.add_zero]
  have inj : Function.Injective f := fun u v h => by
    simpa only [recover] using congrArg (· / p ^ b) h
  have in_fiber : (digitSet p d k).image f ⊆
      (digitSet p d (k + b)).filter (fun n : ℕ => (n : ZMod m) = z) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨append_suffix hu (chosen_mem u), ?_⟩
    dsimp [f]
    rw [Nat.cast_add, chosen_cast, add_comm, sub_add_cancel]
  calc
    d ^ k = (digitSet p d k).card := (card_digits hp hdp k).symm
    _ = ((digitSet p d k).image f).card := (card_image_of_injective _ inj).symm
    _ ≤ _ := card_le_card in_fiber

def central (n : ℕ) : ℕ := (n + n).choose n

private theorem dvd_iff_of_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) :
    (p ∣ a) ↔ (p ∣ b) := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨h.symm.trans, h.trans⟩

private theorem small_choose {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : k ≤ n) :
    ¬ p ∣ n.choose k := by
  intro h
  have factorial : n.choose k * ((n - k).factorial * k.factorial) = n.factorial := by
    simpa only [Nat.sub_add_cancel hk, Nat.mul_assoc] using
      Nat.add_choose_mul_factorial_mul_factorial (n - k) k
  have dvd : p ∣ n.factorial := factorial ▸ dvd_mul_of_dvd_left h _
  exact (not_le_of_gt hn) (hp.dvd_factorial.mp dvd)

private theorem central_step {p n : ℕ} (hp : p.Prime) :
    (¬ p ∣ central n) ↔
      n % p < (p + 1) / 2 ∧ ¬ p ∣ central (n / p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let q := n / p
  let r := n % p
  have hr : r < p := Nat.mod_lt n hp.pos
  have hn : p * q + r = n := Nat.div_add_mod n p
  have hmod : central n ≡ ((n + n) % p).choose r * ((n + n) / p).choose q [MOD p] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [dvd_iff_of_modEq hmod]
  change (¬ p ∣ ((n + n) % p).choose r * ((n + n) / p).choose q) ↔
    r < (p + 1) / 2 ∧ ¬ p ∣ central q
  by_cases no_carry : r + r < p
  · have split : n + n = p * (q + q) + (r + r) := by rw [Nat.mul_add]; omega
    rw [split, Nat.mul_add_mod, Nat.mod_eq_of_lt no_carry, Nat.mul_add_div hp.pos,
      Nat.div_eq_of_lt no_carry, Nat.add_zero]
    simp only [hp.dvd_mul, not_or, central]
    have small := small_choose hp no_carry (show r ≤ r + r by omega)
    have digit : r < (p + 1) / 2 := by omega
    simp [small, digit]
  · have split : n + n = p * (q + q + 1) + (r + r - p) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have rem_lt : r + r - p < p := by omega
    have zero : (r + r - p).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have bad : ¬ r < (p + 1) / 2 := by omega
    rw [split, Nat.mul_add_mod, Nat.mod_eq_of_lt rem_lt, zero]
    simp [bad]

theorem digits_iff_central {p k n : ℕ} (hp : p.Prime) (hn : n < p ^ k) :
    n ∈ digitSet p ((p + 1) / 2) k ↔ ¬ p ∣ central n := by
  induction k generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [h, digitSet, central, hp.not_dvd_one]
  | succ k ih =>
    have hdp : (p + 1) / 2 ≤ p := by omega
    have small : n / p < p ^ k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
      simpa only [pow_succ] using hn)
    rw [mem_digits_succ hp.pos hdp, ih small, central_step (n := n) hp]

/-- The count includes zero, and therefore equals one plus the positive count when X is positive. -/
def exceptional (p M X : ℕ) : Finset ℕ :=
  (range X).filter (fun n => ¬ p ∣ central (M * n))

private theorem shift_prime_power (p m e X : ℕ) (hp : p.Prime) :
    exceptional p (p ^ e * m) X = exceptional p m X := by
  let _ : Fact p.Prime := ⟨hp⟩
  ext n
  have hmod : central (p ^ e * (m * n)) ≡ central (m * n) [MOD p] := by
    unfold central
    rw [← Nat.mul_add]
    exact Choose.choose_pow_mul_pow_mul_modEq_choose_nat
  simp only [exceptional, mem_filter, Nat.mul_assoc, dvd_iff_of_modEq hmod]

private theorem lower_exceptional {p m X k : ℕ} [NeZero m]
    (hp : p.Prime) (hd : 2 < p) (coprime : Nat.Coprime p m)
    (cut : p ^ (k + (m - 1)) ≤ m * X) :
    ((p + 1) / 2) ^ k ≤ (exceptional p m X).card := by
  let d := (p + 1) / 2
  have hdp : d ≤ p := by dsimp [d]; omega
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  let s := (digitSet p d (k + (m - 1))).filter (fun n : ℕ => (n : ZMod m) = 0)
  have many : d ^ k ≤ s.card := lower_residue_count hp.pos hd2 hdp coprime k 0
  have recovers {u : ℕ} (hu : u ∈ s) : m * (u / m) = u := by
    have h : (u : ZMod m) = 0 := (mem_filter.mp hu).2
    exact Nat.mul_div_cancel' ((ZMod.natCast_eq_zero_iff u m).mp h)
  have inj : Set.InjOn (fun u : ℕ => u / m) ↑s := by
    intro u hu v hv eq
    calc
      u = m * (u / m) := (recovers hu).symm
      _ = m * (v / m) := congrArg (m * ·) eq
      _ = v := recovers hv
  have within : s.image (fun u => u / m) ⊆ exceptional p m X := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    have valid : u ∈ digitSet p d (k + (m - 1)) := (mem_filter.mp hu).1
    have small := digits_lt_pow hdp valid
    have nondiv := (digits_iff_central hp small).mp valid
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · apply Nat.lt_of_mul_lt_mul_left (a := m)
      rw [recovers hu]
      exact small.trans_le cut
    · simpa only [recovers hu] using nondiv
  calc
    d ^ k ≤ s.card := many
    _ = (s.image (fun u => u / m)).card := (card_image_of_injOn inj).symm
    _ ≤ _ := card_le_card within

private theorem upper_exceptional {p m X ell : ℕ} (hp : p.Prime) (hm : 0 < m)
    (cut : m * X ≤ p ^ ell) : (exceptional p m X).card ≤ ((p + 1) / 2) ^ ell := by
  have hdp : (p + 1) / 2 ≤ p := by omega
  have inj : Function.Injective (fun n : ℕ => m * n) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hm h
  have within : (exceptional p m X).image (fun n => m * n) ⊆ digitSet p ((p + 1) / 2) ell := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
    obtain ⟨inside, nondiv⟩ := mem_filter.mp hn
    have small : m * n < p ^ ell := (Nat.mul_lt_mul_of_pos_left (mem_range.mp inside) hm).trans_le cut
    exact (digits_iff_central hp small).mpr nondiv
  calc
    (exceptional p m X).card = ((exceptional p m X).image (fun n => m * n)).card :=
      (card_image_of_injective _ inj).symm
    _ ≤ (digitSet p ((p + 1) / 2) ell).card := card_le_card within
    _ = _ := card_digits hp.pos hdp ell

/-- Two-sided finite bounds for every positive multiplier and every odd prime. -/
theorem two_sided_central {p M X : ℕ} (hp : p.Prime) (odd_prime : 2 < p) (hM : 0 < M) :
    ∃ e m : ℕ, 0 < m ∧ Nat.Coprime p m ∧ M = p ^ e * m ∧
      (∀ k : ℕ, p ^ (k + (m - 1)) ≤ m * X → ((p + 1) / 2) ^ k ≤ (exceptional p M X).card) ∧
      (∀ ell : ℕ, m * X ≤ p ^ ell → (exceptional p M X).card ≤ ((p + 1) / 2) ^ ell) := by
  obtain ⟨e, m, hnd, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hM) p hp.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
  have coprime := hp.coprime_iff_not_dvd.mpr hnd
  refine ⟨e, m, hm, coprime, eq, ?_, ?_⟩
  · intro k cut
    rw [eq, shift_prime_power p m e X hp]
    let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
    exact lower_exceptional hp odd_prime coprime cut
  · intro ell cut
    rw [eq, shift_prime_power p m e X hp]
    exact upper_exceptional hp hm cut

/-- The central binomial coefficient is even at every positive index. -/
theorem binary_central {n : ℕ} (hn : 0 < n) : 2 ∣ central n := by
  by_contra nondiv
  have bound (u : ℕ) : u < 2 ^ u := by
    induction u with
    | zero => simp
    | succ u ih => rw [pow_succ]; omega
  have mem : n ∈ digitSet 2 1 n := (digits_iff_central Nat.prime_two (bound n)).mpr nondiv
  have card : (digitSet 2 1 n).card = 1 := by
    simpa using card_digits (p := 2) (d := 1) (by decide) (by decide) n
  have only_zero : ({0} : Finset ℕ) = digitSet 2 1 n := by
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (zero_mem_digits (by decide) n)
    · simp [card]
  have eq : n = 0 := by
    rw [← only_zero] at mem
    simpa using mem
  omega

end MO419459.Bounds

#print axioms MO419459.Bounds.card_digits
#print axioms MO419459.Bounds.residue_at_depth
#print axioms MO419459.Bounds.lower_residue_count
#print axioms MO419459.Bounds.digits_iff_central
#print axioms MO419459.Bounds.two_sided_central
#print axioms MO419459.Bounds.binary_central
