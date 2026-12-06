import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
The lower bound holds with `α = 1 / 32`. Match the two halves of the points
using a permutation, and take graph subspaces of the binary pair swaps.
A distinguished coordinate supplies the element that swaps all pairs.
-/

open scoped BigOperators

namespace Erdos1162ShortLower

private abbrev Bit := ZMod 2

private abbrev Index (a b : ℕ) := Option (Fin a ⊕ Fin b)

private def flip {A : Type*} (v : A → Bit) : Equiv.Perm (A × Bit) where
  toFun p := (p.1, p.2 + v p.1)
  invFun p := (p.1, p.2 - v p.1)
  left_inv := by rintro ⟨i, j⟩; simp
  right_inv := by rintro ⟨i, j⟩; simp

private def flipHom (A : Type*) : Multiplicative (A → Bit) →* Equiv.Perm (A × Bit) where
  toFun v := flip v.toAdd
  map_one' := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    change (i, j + (0 : Bit)) = (i, j)
    simp
  map_mul' x y := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    change (i, j + (x.toAdd i + y.toAdd i)) = (i, j + y.toAdd i + x.toAdd i)
    simp [add_left_comm, add_comm]

private def twist {A : Type*} (σ : Equiv.Perm A) : Equiv.Perm (A × Bit) where
  toFun p := (if p.2 = 0 then p.1 else σ p.1, p.2)
  invFun p := (if p.2 = 0 then p.1 else σ.symm p.1, p.2)
  left_inv := by rintro ⟨i, j⟩; by_cases h : j = 0 <;> simp [h]
  right_inv := by rintro ⟨i, j⟩; by_cases h : j = 0 <;> simp [h]

private def pairHom {A : Type*} (σ : Equiv.Perm A) :
    Multiplicative (A → Bit) →* Equiv.Perm (A × Bit) where
  toFun v := twist σ * flipHom A v * (twist σ)⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul]; group

private lemma pair_at_zero {A : Type*} (σ : Equiv.Perm A) (v : A → Bit) (i : A) :
    pairHom σ (Multiplicative.ofAdd v) (i, 0) = (if v i = 0 then i else σ i, v i) := by
  change twist σ (flip v ((twist σ).symm (i, 0))) = _
  have hinv : (twist σ).symm (i, 0) = (i, 0) := by
    change ((if (0 : Bit) = 0 then i else σ.symm i), (0 : Bit)) = (i, 0)
    simp
  rw [hinv]
  change (if (0 : Bit) + v i = 0 then i else σ i, (0 : Bit) + v i) = _
  simp

private lemma pair_injective {A : Type*} (σ : Equiv.Perm A) :
    Function.Injective (pairHom σ) := by
  intro v w h
  change Multiplicative.ofAdd v.toAdd = Multiplicative.ofAdd w.toAdd
  apply congrArg Multiplicative.ofAdd
  funext i
  have he := congrArg (fun p : Equiv.Perm (A × Bit) => (p (i, 0)).2) h
  change (pairHom σ (Multiplicative.ofAdd v.toAdd) (i, 0)).2 =
    (pairHom σ (Multiplicative.ofAdd w.toAdd) (i, 0)).2 at he
  simpa only [pair_at_zero] using he

private def graphVector {a b : ℕ} (M : Fin b → Fin a → Bit)
    (v : Bit × (Fin a → Bit)) : Index a b → Bit
  | none => v.1
  | some (Sum.inl i) => v.1 + v.2 i
  | some (Sum.inr j) => v.1 + ∑ i, M j i * v.2 i

private def graph {a b : ℕ} (M : Fin b → Fin a → Bit) :
    (Bit × (Fin a → Bit)) →+ (Index a b → Bit) where
  toFun := graphVector M
  map_zero' := by
    funext x
    rcases x with _ | (i | j) <;> simp [graphVector]
  map_add' v w := by
    funext x
    rcases x with _ | (i | j) <;>
      simp [graphVector, mul_add, Finset.sum_add_distrib, add_assoc, add_left_comm]

private lemma graph_one {a b : ℕ} (M : Fin b → Fin a → Bit) :
    graph M (1, 0) = 1 := by
  funext x
  rcases x with _ | (i | j) <;> simp [graph, graphVector]

private def family {a b : ℕ} (σ : Equiv.Perm (Index a b)) (M : Fin b → Fin a → Bit) :
    Subgroup (Equiv.Perm (Index a b × Bit)) :=
  ((pairHom σ).comp (graph M).toMultiplicative).range

private lemma all_swaps_mem {a b : ℕ} (σ : Equiv.Perm (Index a b)) (M : Fin b → Fin a → Bit) :
    pairHom σ (Multiplicative.ofAdd 1) ∈ family σ M := by
  refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
  change pairHom σ (Multiplicative.ofAdd (graph M (1, 0))) = _
  rw [graph_one]

private lemma family_ne_bot {a b : ℕ} (σ : Equiv.Perm (Index a b)) (M : Fin b → Fin a → Bit) :
    family σ M ≠ ⊥ := by
  intro h
  have hm := all_swaps_mem σ M
  rw [h, Subgroup.mem_bot] at hm
  have he := congrArg (fun p : Equiv.Perm (Index a b × Bit) => (p (none, 0)).2) hm
  change (pairHom σ (Multiplicative.ofAdd 1) (none, 0)).2 = 0 at he
  simp [pair_at_zero] at he

private lemma family_eq {a b : ℕ} {σ τ : Equiv.Perm (Index a b)}
    {M N : Fin b → Fin a → Bit} (h : family σ M = family τ N) : σ = τ ∧ M = N := by
  have hs : σ = τ := by
    have hm := all_swaps_mem σ M
    rw [h] at hm
    obtain ⟨w, hw⟩ := hm
    change pairHom τ (Multiplicative.ofAdd (graph N w.toAdd)) =
      pairHom σ (Multiplicative.ofAdd 1) at hw
    apply Equiv.ext
    intro i
    have he := congrArg (fun p : Equiv.Perm (Index a b × Bit) => p (i, 0)) hw
    change pairHom τ (Multiplicative.ofAdd (graph N w.toAdd)) (i, 0) =
      pairHom σ (Multiplicative.ofAdd 1) (i, 0) at he
    rw [pair_at_zero, pair_at_zero] at he
    have hval : graph N w.toAdd i = 1 := by simpa using congrArg Prod.snd he
    simpa [hval] using (congrArg Prod.fst he).symm
  subst τ
  refine ⟨rfl, ?_⟩
  classical
  funext j i
  let v : Fin a → Bit := Pi.single i 1
  have hm : pairHom σ (Multiplicative.ofAdd (graph M (0, v))) ∈ family σ M :=
    ⟨Multiplicative.ofAdd (0, v), rfl⟩
  rw [h] at hm
  obtain ⟨w, hw⟩ := hm
  change pairHom σ (Multiplicative.ofAdd (graph N w.toAdd)) =
    pairHom σ (Multiplicative.ofAdd (graph M (0, v))) at hw
  have he : graph N w.toAdd = graph M (0, v) :=
    congrArg Multiplicative.toAdd (pair_injective σ hw)
  have hzero : w.toAdd.1 = 0 := congrFun he none
  have hrow : w.toAdd.2 = v := by
    funext l
    have hl := congrFun he (some (Sum.inl l))
    change w.toAdd.1 + w.toAdd.2 l = 0 + v l at hl
    simpa [hzero] using hl
  have hj := congrFun he (some (Sum.inr j))
  change w.toAdd.1 + ∑ l, N j l * w.toAdd.2 l = 0 + ∑ l, M j l * v l at hj
  simpa [hzero, hrow, v, Pi.single_apply, mul_ite] using hj.symm

private def code (a b : ℕ) : Option (Equiv.Perm (Index a b) × (Fin b → Fin a → Bit)) →
    Subgroup (Equiv.Perm (Index a b × Bit))
  | none => ⊥
  | some (σ, M) => family σ M

private lemma code_injective (a b : ℕ) : Function.Injective (code a b) := by
  rintro (_ | ⟨σ, M⟩) (_ | ⟨τ, N⟩) h
  · rfl
  · exact (family_ne_bot τ N h.symm).elim
  · exact (family_ne_bot σ M h).elim
  · obtain ⟨rfl, rfl⟩ := family_eq h
    rfl

private lemma family_count {n a b : ℕ} (h : 2 * (a + b + 1) ≤ n) :
    1 + (a + b + 1).factorial * 2 ^ (a * b) ≤ Erdos1162.f n := by
  classical
  have hcard : Fintype.card (Index a b × Bit) ≤ n := by
    simpa [Index, ZMod.card, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using h
  let e : Index a b × Bit ↪ Fin n := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  have hc := Nat.card_le_card_of_injective
    (Subgroup.map (Equiv.Perm.viaEmbeddingHom e) ∘ code a b)
    ((Subgroup.map_injective (Equiv.Perm.viaEmbeddingHom_injective e)).comp (code_injective a b))
  simpa [Erdos1162.f, Index, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fun, ZMod.card, ← pow_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using hc

private def swapGroup {G : Type*} [Group G] (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := {g | g = 1 ∨ g = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g h (rfl | rfl) (rfl | rfl) <;> simp [hs]
  inv_mem' := by
    rintro g (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right hs)

private lemma count_swaps (n : ℕ) (hn : 1 < n) : n ≤ Erdos1162.f n := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let g (i : Fin n) := swapGroup (Equiv.swap (0 : Fin n) i) (Equiv.swap_mul_self 0 i)
  have forward (i j : Fin n) (h : g i = g j) : i = 0 ∨ i = j := by
    have hm : Equiv.swap (0 : Fin n) i ∈ g i := Or.inr rfl
    rw [h] at hm
    change Equiv.swap (0 : Fin n) i = 1 ∨ Equiv.swap 0 i = Equiv.swap 0 j at hm
    rcases hm with he | he
    · exact Or.inl (by simpa using congrArg (fun p : Equiv.Perm (Fin n) => p 0) he)
    · exact Or.inr (by simpa using congrArg (fun p : Equiv.Perm (Fin n) => p 0) he)
  have hi : Function.Injective g := by
    intro i j h
    rcases forward i j h with hi | hi
    · rcases forward j i h.symm with hj | hj
      · exact hi.trans hj.symm
      · exact hj.symm
    · exact hi
  simpa [Erdos1162.f] using Nat.card_le_card_of_injective g hi

private def lower (n : ℕ) : ℕ :=
  let m := n / 2
  let a := (m - 1) / 2
  max n (1 + m.factorial * 2 ^ (a * (m - 1 - a)))

private lemma lower_le (n : ℕ) (hn : 1 < n) : lower n ≤ Erdos1162.f n := by
  let m := n / 2
  let a := (m - 1) / 2
  let b := m - 1 - a
  have h : a + b + 1 = m := by dsimp [m, a, b]; omega
  have hcount := family_count (a := a) (b := b) (n := n)
    (by rw [h]; dsimp [m]; omega)
  rw [h] at hcount
  exact max_le (count_swaps n hn) hcount

private lemma factorial_at_least_two (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      _ = 2 ^ k * 2 := pow_succ _ _
      _ ≤ (k + 1).factorial * (k + 1 + 1) := Nat.mul_le_mul ih (by omega)
      _ = _ := by rw [Nat.factorial_succ (k + 1), Nat.mul_comm]

private lemma pow_le_factorial (k j : ℕ) :
    k ^ j * (k + 1).factorial ≤ (k + 1 + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = (k ^ j * (k + 1).factorial) * k := by rw [pow_succ]; ring
      _ ≤ (k + 1 + j).factorial * (k + 1 + j + 1) := Nat.mul_le_mul ih (by omega)
      _ = _ := by
        rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega,
          Nat.factorial_succ (k + 1 + j), Nat.mul_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma lower_power (n : ℕ) (hn : 1 < n) :
    2 ^ (2 * n ^ 2) * n ^ n ≤ lower n ^ 32 := by
  by_cases hsmall : n < 30
  · interval_cases n <;> decide +kernel
  let k := (n - 2) / 4
  let m := n / 2
  let a := (m - 1) / 2
  let b := m - 1 - a
  have hk : 7 ≤ k := by dsimp [k]; omega
  have hnear : n ≤ 4 * k + 5 := by dsimp [k]; omega
  have hk2 : 2 * k + 1 ≤ m := by dsimp [k, m]; omega
  have ha : k ≤ a := by dsimp [k, a, m]; omega
  have hb : k ≤ b := by dsimp [k, a, b, m]; omega
  have hf : 2 ^ k * k ^ k ≤ m.factorial := calc
    _ ≤ k ^ k * (k + 1).factorial := by
      rw [Nat.mul_comm (2 ^ k)]
      exact Nat.mul_le_mul_left _ (factorial_at_least_two k)
    _ ≤ (k + 1 + k).factorial := pow_le_factorial k k
    _ ≤ _ := Nat.factorial_le (by omega)
  have hbase : 2 ^ (k * k + k) * k ^ k ≤ lower n := by
    calc
      _ = 2 ^ (k * k) * (2 ^ k * k ^ k) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (a * b) * m.factorial :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ha hb)) hf
      _ ≤ lower n := by
        change 2 ^ (a * b) * m.factorial ≤ max n (1 + m.factorial * 2 ^ (a * b))
        exact (by omega : 2 ^ (a * b) * m.factorial ≤ 1 + 2 ^ (a * b) * m.factorial).trans
          (by rw [mul_comm (2 ^ (a * b))]; exact le_max_right _ _)
  have hn2 : n ^ 2 ≤ 16 * k ^ 2 + 44 * k := calc
    _ ≤ (4 * k + 5) ^ 2 := Nat.pow_le_pow_left hnear _
    _ = 16 * k ^ 2 + 40 * k + 25 := by ring
    _ ≤ _ := by omega
  have hnp : n ^ n ≤ (8 * k) ^ (5 * k) := calc
    _ ≤ n ^ (5 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hp : 2 ^ 8 ≤ k ^ 3 := (by decide : 2 ^ 8 ≤ (7 : ℕ) ^ 3).trans (Nat.pow_le_pow_left hk _)
  have habsorb : 2 ^ (71 * k) ≤ k ^ (27 * k) := calc
    _ ≤ (2 ^ 8) ^ (9 * k) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (k ^ 3) ^ (9 * k) := Nat.pow_le_pow_left hp _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  calc
    _ ≤ 2 ^ (32 * k ^ 2 + 88 * k) * (8 * k) ^ (5 * k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hnp
    _ = 2 ^ (32 * k ^ 2 + 103 * k) * k ^ (5 * k) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      congr 2; ring
    _ = 2 ^ (32 * (k * k + k)) * (2 ^ (71 * k) * k ^ (5 * k)) := by
      rw [← mul_assoc, ← pow_add]
      congr 2; ring
    _ ≤ 2 ^ (32 * (k * k + k)) * (k ^ (27 * k) * k ^ (5 * k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ habsorb)
    _ = (2 ^ (k * k + k) * k ^ k) ^ 32 := by
      rw [← pow_add, mul_pow, ← pow_mul, ← pow_mul]
      congr 2 <;> ring
    _ ≤ _ := Nat.pow_le_pow_left hbase _

end Erdos1162ShortLower

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1.H1 := by
  refine ⟨1 / 32, by norm_num, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp :
      ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + (1 / 32 : ℝ) * n * Real.logb 2 n)) ^ (32 : ℕ) =
        ((2 ^ (2 * n ^ 2) * n ^ n : ℕ) : ℝ) := calc
    _ = (2 : ℝ) ^ (↑(2 * n ^ 2 : ℕ) + Real.logb 2 n * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hnpos, Real.rpow_natCast, Real.rpow_natCast]
      push_cast
      rfl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (32 : ℕ) ≠ 0)).mp
  rw [hp]
  exact_mod_cast (Erdos1162ShortLower.lower_power n hn).trans
    (Nat.pow_le_pow_left (Erdos1162ShortLower.lower_le n hn) 32)
