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
    simp only [digitSet, card_image_of_injOn injective, card_product, card_range, ih, pow_succ]

private theorem digits_lt_pow {p d : ℕ} (hd : d ≤ p) {k n : ℕ} (hn : n ∈ digitSet p d k) :
    n < p ^ k := by
  induction k generalizing n with
  | zero => simpa [digitSet] using hn
  | succ k ih =>
    obtain ⟨⟨q, a⟩, hqa, rfl⟩ := mem_image.mp hn
    obtain ⟨hq, ha⟩ := mem_product.mp hqa
    have small := lt_of_lt_of_le (mem_range.mp ha) hd
    have mult := Nat.mul_le_mul_left p (ih hq)
    rw [Nat.mul_succ] at mult
    rw [pow_succ']
    change p * q + a < p * p ^ k
    omega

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
    convert h using 1 <;> ring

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
  | zero => simpa [reachable, digitSet] using (min_le_right m 1)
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
      have hk : k + 1 < m := by omega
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
    d ^ k ≤ ((digitSet p d (k + (m - 1))).filter (fun n => (n : ZMod m) = z)).card := by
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
      (digitSet p d (k + b)).filter (fun n => (n : ZMod m) = z) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨append_suffix hu (chosen_mem u), ?_⟩
    dsimp [f]
    rw [Nat.cast_add, chosen_cast, add_comm, sub_add_cancel]
  calc
    d ^ k = (digitSet p d k).card := (card_digits hp hdp k).symm
    _ = ((digitSet p d k).image f).card := (card_image_of_injective _ inj).symm
    _ ≤ _ := card_le_card in_fiber

end MO419459.Bounds

#print axioms MO419459.Bounds.card_digits
#print axioms MO419459.Bounds.residue_at_depth
#print axioms MO419459.Bounds.lower_residue_count
