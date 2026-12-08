import OMAStatements.S_mo_116789
import Mathlib
open Multiset

open OMA.S_mo_116789 in
theorem OMA.upper_egz (n : ℕ) : Forces n 1 (2*n-1) := by
  intro s hs
  obtain ⟨t', ht', hc, hd⟩ := Int.erdos_ginzburg_ziv_multiset (n := n) (s.map (fun f => f 0)) (by simp [hs])
  have hs' : (s.map (fun f => f 0)).map (fun x : ℤ => (fun _ : Fin 1 => x)) = s := by
    rw [map_map]
    conv_rhs => rw [← map_id s]
    congr 1
    funext f i
    simp [Fin.fin_one_eq_zero i]
  refine ⟨t'.map (fun x : ℤ => (fun _ : Fin 1 => x)), ?_, by simp [hc], ?_⟩
  · rw [← hs']; exact map_le_map ht'
  · intro i
    rw [Pi.multiset_sum_apply]
    simpa using hd

open OMA.S_mo_116789 in
theorem OMA.lower_egz (n m : ℕ) (hn : 0 < n) (h : Forces n 1 m) : 2*n-1 ≤ m := by
  by_contra hlt
  push Not at hlt
  set z := min m (n-1) with hz
  set o := m - z with ho
  let c0 : Fin 1 → ℤ := fun _ => 0
  let c1 : Fin 1 → ℤ := fun _ => 1
  have hne : c0 ≠ c1 := by
    intro e; have := congrFun e 0; simp [c0, c1] at this
  have hne' : c1 ≠ c0 := Ne.symm hne
  obtain ⟨t, hts, htc, htd⟩ := h (replicate z c0 + replicate o c1) (by simp; omega)
  have hmem : ∀ a ∈ t, a = c0 ∨ a = c1 := by
    intro a ha
    have := mem_of_le hts ha
    simp only [mem_add, mem_replicate] at this
    tauto
  have ht : t = replicate (t.count c0) c0 + replicate (t.count c1) c1 := by
    ext a
    simp only [count_add, count_replicate]
    by_cases h0 : a = c0
    · subst h0; simp [hne, hne']
    · by_cases h1 : a = c1
      · subst h1; simp [hne, hne']
      · have : a ∉ t := fun ha => by rcases hmem a ha with h | h <;> contradiction
        simp [count_eq_zero.mpr this, Ne.symm h0, Ne.symm h1]
  have hj : t.count c0 ≤ z := by
    have := count_le_of_le c0 hts
    simpa [count_replicate, hne, hne'] using this
  have hk : t.count c1 ≤ o := by
    have := count_le_of_le c1 hts
    simpa [count_replicate, hne, hne'] using this
  obtain ⟨j, hjdef⟩ : ∃ j, t.count c0 = j := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k, t.count c1 = k := ⟨_, rfl⟩
  rw [hjdef, hkdef] at ht
  rw [hjdef] at hj
  rw [hkdef] at hk
  have hcard : j + k = n := by
    rw [← htc, ht]; simp
  have hsum : t.sum 0 = (k : ℤ) := by
    rw [ht]; simp [c0, c1]
  have hd := htd 0
  rw [hsum] at hd
  have hd' : n ∣ k := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · omega
  · have := Nat.le_of_dvd h0 hd'
    omega

theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  refine ⟨⟨by omega, OMA.upper_egz n⟩, ?_⟩
  rintro m ⟨_, hm⟩
  exact OMA.lower_egz n m hn hm
