import Mathlib

open scoped BigOperators

namespace Erdos827JointBudget

def supportExcess (degree : ℕ) : ℕ :=
  degree.choose 2 + 3 - 2 * degree

theorem high_degree_charge {degree : ℕ} (lower : 28 ≤ degree) (upper : degree ≤ 34) :
    degree.choose 2 * (degree - 2) ≤ 40 * supportExcess degree := by
  interval_cases degree <;> decide

theorem high_face_budget {Triple Face : Type} [Fintype Triple]
    (high : Finset Face) (contains : Triple → Face → Bool)
    (degree : Triple → ℕ) (multiplicity : Face → ℕ)
    (face_count : ∀ f ∈ high,
      (Finset.univ.filter (fun t => contains t f = true)).card = 10)
    (degree_cap : ∀ t, degree t ≤ 34)
    (high_multiplicity : ∀ f ∈ high, 26 ≤ multiplicity f)
    (extension_count : ∀ t f, f ∈ high → contains t f = true →
      multiplicity f + 2 ≤ degree t)
    (face_choices : ∀ t, (high.filter (fun f => contains t f = true)).card ≤
      (degree t).choose 2) :
    ∑ f ∈ high, multiplicity f ≤ 4 * ∑ t, supportExcess (degree t) := by
  classical
  let row (t : Triple) := high.filter (fun f => contains t f = true)
  have per_triple (t : Triple) : ∑ f ∈ row t, multiplicity f ≤
      40 * supportExcess (degree t) := by
    by_cases empty : row t = ∅
    · simp [empty]
    obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hf_high, hf_contains⟩ := Finset.mem_filter.mp hf
    have lower : 28 ≤ degree t := by
      have hm := high_multiplicity f hf_high
      have hd := extension_count t f hf_high hf_contains
      omega
    calc
      ∑ f ∈ row t, multiplicity f ≤ ∑ _f ∈ row t, (degree t - 2) := by
        apply Finset.sum_le_sum
        intro g hg
        obtain ⟨hg_high, hg_contains⟩ := Finset.mem_filter.mp hg
        have hd := extension_count t g hg_high hg_contains
        omega
      _ = (row t).card * (degree t - 2) := by simp
      _ ≤ (degree t).choose 2 * (degree t - 2) :=
        Nat.mul_le_mul_right _ (face_choices t)
      _ ≤ 40 * supportExcess (degree t) := high_degree_charge lower (degree_cap t)
  have per_face (f : Face) (hf : f ∈ high) :
      (∑ t : Triple, if contains t f = true then multiplicity f else 0) =
        10 * multiplicity f := by
    rw [← Finset.sum_filter]
    simp [face_count f hf]
  have weighted :
      10 * (∑ f ∈ high, multiplicity f) ≤ 40 * (∑ t, supportExcess (degree t)) := by
    calc
      10 * (∑ f ∈ high, multiplicity f) =
          ∑ f ∈ high, ∑ t : Triple, if contains t f = true then multiplicity f else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun f hf => (per_face f hf).symm)
      _ = ∑ t : Triple, ∑ f ∈ high, if contains t f = true then multiplicity f else 0 :=
        Finset.sum_comm
      _ = ∑ t : Triple, ∑ f ∈ row t, multiplicity f := by
        simp only [row, Finset.sum_filter]
      _ ≤ ∑ t : Triple, 40 * supportExcess (degree t) :=
        Finset.sum_le_sum (fun t _ => per_triple t)
      _ = 40 * (∑ t : Triple, supportExcess (degree t)) := by
        rw [Finset.mul_sum]
  omega

theorem ordinary_six_charge {shared occurrences : ℕ} (weight : ℚ) (high : Bool)
    (unshared : shared = 0 → occurrences ≤ 20 ∧ 5 ≤ weight)
    (one_shared : shared = 1 → occurrences ≤ 10 ∧ 2 ≤ weight)
    (many_shared : 2 ≤ shared → occurrences ≤ 4)
    (global_weight : (5 : ℚ) / 32 ≤ weight)
    (low_weight : high = false → (5 : ℚ) / 25 ≤ weight) :
    (occurrences : ℚ) ≤ 20 * weight + (if high = true then 1 else 0) := by
  have bonus : (0 : ℚ) ≤ (if high = true then 1 else 0) := by split <;> norm_num
  by_cases noShared : shared = 0
  · obtain ⟨h, hw⟩ := unshared noShared
    have hq : (occurrences : ℚ) ≤ 20 := by exact_mod_cast h
    linarith
  by_cases oneShared : shared = 1
  · obtain ⟨h, hw⟩ := one_shared oneShared
    have hq : (occurrences : ℚ) ≤ 10 := by exact_mod_cast h
    linarith
  have hq : (occurrences : ℚ) ≤ 4 := by
    have h := many_shared (by omega)
    exact_mod_cast h
  cases high with
  | false =>
    have hl := low_weight rfl
    norm_num
    linarith
  | true =>
    norm_num
    linarith

theorem orthocentric_charge {vertices edges leaves occurrences excess : ℕ}
    (few_vertices : vertices ≤ 2 → occurrences ≤ 20)
    (nonedges : 3 ≤ vertices →
      2 * edges + (vertices - 2) * leaves ≤ vertices * (vertices - 1))
    (occurrence_count : 3 ≤ vertices → occurrences ≤ 4 * edges + 6 * leaves)
    (leaves_cap : leaves ≤ vertices)
    (excess_bound : 3 ≤ vertices → 2 * ((vertices - 1) * (vertices - 2)) ≤ excess) :
    occurrences ≤ 2 * excess + 20 := by
  by_cases few : vertices ≤ 2
  · have h := few_vertices few
    omega
  have lower : 3 ≤ vertices := by omega
  have hn := nonedges lower
  have ho := occurrence_count lower
  have hx := excess_bound lower
  rcases (show vertices = 3 ∨ vertices = 4 ∨ 5 ≤ vertices by omega) with rfl | rfl | large
  · norm_num at hn hx
    omega
  · norm_num at hn hx
    omega
  · have leaf_cost : 3 * leaves ≤ (vertices - 2) * leaves :=
      Nat.mul_le_mul_right leaves (by omega)
    have quadratic_cost : vertices * (vertices - 1) ≤ 2 * ((vertices - 1) * (vertices - 2)) := by
      calc
        vertices * (vertices - 1) ≤ (2 * (vertices - 2)) * (vertices - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((vertices - 1) * (vertices - 2)) := by ring
    omega

theorem total_orthocentric_charge {α : Type} (systems : Finset α)
    (occurrences excess : α → ℕ) (X : ℕ)
    (local_charge : ∀ s ∈ systems, occurrences s ≤ 2 * excess s + 20)
    (disjoint_triples : ∑ s ∈ systems, excess s ≤ X) :
    ∑ s ∈ systems, occurrences s ≤ 2 * X + 20 * systems.card := by
  calc
    ∑ s ∈ systems, occurrences s ≤ ∑ s ∈ systems, (2 * excess s + 20) :=
      Finset.sum_le_sum local_charge
    _ = 2 * (∑ s ∈ systems, excess s) + 20 * systems.card := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]
    _ ≤ 2 * X + 20 * systems.card := by omega

theorem joint_budget (D P H Q T E S Delta W X F K : ℕ)
    (triangles : T = Q + P + 5 * H)
    (deficit : 2 * T + D = 22644)
    (clean : E + 33 * Q = 435897 + Delta)
    (radii : 4 * T + 2 * E + 2 * K ≤ S)
    (packing : S + 18 * D ≤ 803862)
    (excess : W + 23310 = 8 * Q + X)
    (partial_cost : 2 * W + 3 * F ≤ 5 * Delta) :
    8 * X + 12 * F + 20 * K + 458 * D + 596 * P + 2980 * H ≤ 5802192 := by
  omega

theorem deficit_bound (D P H Q T X F K good bad : ℕ)
    (triangles : T = Q + P + 5 * H)
    (deficit : 2 * T + D = 22644)
    (budget : 8 * X + 12 * F + 20 * K + 458 * D + 596 * P + 2980 * H ≤ 5802192)
    (degree_three : 4 * Q ≤ good + bad + 15540 + 2 * X + 12 * F)
    (ordinary : good ≤ 20 * K + 4 * X)
    (orthocentric : bad ≤ 2 * X + 20 * H) :
    456 * D + 592 * P + 2940 * H ≤ 5772444 := by
  omega

theorem deficit_specializations {D P H T : ℕ}
    (parity : 2 * T + D = 22644)
    (bound : 456 * D + 592 * P + 2940 * H ≤ 5772444) :
    D ≤ 12658 ∧
      (154 ≤ P → D ≤ 12458) ∧
      (155 ≤ P → D ≤ 12456) ∧
      (158 ≤ P → D ≤ 12452) ∧
      (154 ≤ P → 1 ≤ H → D ≤ 12452) := by
  omega

end Erdos827JointBudget

#print axioms Erdos827JointBudget.high_face_budget
#print axioms Erdos827JointBudget.ordinary_six_charge
#print axioms Erdos827JointBudget.orthocentric_charge
#print axioms Erdos827JointBudget.total_orthocentric_charge
#print axioms Erdos827JointBudget.joint_budget
#print axioms Erdos827JointBudget.deficit_bound
#print axioms Erdos827JointBudget.deficit_specializations
