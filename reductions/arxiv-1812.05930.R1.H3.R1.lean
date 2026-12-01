import OMAReductions.R_arxiv_1812_05930_R1

/-! Run two approximation algorithms and keep the larger induced matching.
The first algorithm handles bipartite graphs with sufficient edge width, and
the second handles the other graphs. The larger output is recognized by the
number of true entries in its adjacency matrix. -/

namespace OMA.R_arxiv_1812_05930_R1_H3_R1

open OMA.S_arxiv_1812_05930

private def enoughWidth {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∃ (A B : Finset (Fin n)) (p q w : ℕ), G.IsBipartiteWith A B ∧
    (∀ v ∈ A, G.degree v ≤ p) ∧ (∀ v ∈ B, G.degree v ≤ q) ∧ 0 < w ∧
    (∀ e ∈ edges G, w ≤ (incidentBlock G e).card) ∧
    8 * p * q ≤ (5 * degreeBound G + 8) * w

private def selectLarger (a b : List Bool) : List Bool :=
  if a.countP id ≤ b.countP id then b else a

private def Poly (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f)

def H1 : Prop := ∀ f g : List Bool → List Bool, Poly f → Poly g →
  Poly (fun input => selectLarger (f input) (g input))

def H2 : Prop := ∃ f : List Bool → List Bool, Poly f ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ M, inducedMatching G M ∧
    f (graphBits G) = matchingBits M ∧
    (enoughWidth G → ∀ N, inducedMatching G N →
      (N.card : ℝ) ≤ ((5 / 8 : ℝ) * degreeBound G + 1) * M.card)

def H3 : Prop := ∃ (C : ℝ) (f : List Bool → List Bool), 0 ≤ C ∧ Poly f ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ M, inducedMatching G M ∧
    f (graphBits G) = matchingBits M ∧
    (¬ enoughWidth G → ∀ N, inducedMatching G N →
      (N.card : ℝ) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card)

section

private theorem countP_sum {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [List.countP_cons, hx, ih, Nat.add_comm]

private theorem matrix_count {n : ℕ} (f : Fin n → Fin n → Bool) :
    (matrixBits f).countP id = ∑ u : Fin n, ∑ v : Fin n, if f u v then 1 else 0 := by
  unfold matrixBits
  rw [List.countP_flatMap]
  simp only [Function.comp_apply, List.countP_map, countP_sum, id_eq,
    ← List.ofFn_eq_map, List.sum_ofFn]

private theorem matching_count {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM : M ⊆ edges G) :
    (matchingBits M).countP id = 2 * M.card := by
  classical
  let K := SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))
  have adj (u v : Fin n) : K.Adj u v ↔ s(u, v) ∈ M := by
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hm : s(u, v) ∈ M := h
    have h' : G.Adj u v := by simpa [edges] using hM hm
    exact h'.ne
  have hEdges : K.edgeFinset = M := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v => simpa using adj u v
  have rows (u : Fin n) :
      (∑ v : Fin n, if decide (s(u, v) ∈ M) then 1 else 0) = K.degree u := by
    have hfilter : (Finset.univ.filter fun v => s(u, v) ∈ M) = K.neighborFinset u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact (adj u v).symm
    rw [← K.card_neighborFinset_eq_degree, ← hfilter, Finset.card_filter]
    simp only [decide_eq_true_eq]
  unfold matchingBits
  rw [matrix_count]
  calc
    _ = ∑ u : Fin n, K.degree u := Finset.sum_congr rfl fun u _ => rows u
    _ = 2 * M.card := by simpa only [hEdges] using K.sum_degrees_eq_twice_card_edges

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1812_05930_R1.H3 := by
  intro combine hwide hnarrow
  obtain ⟨a, hpa, wa⟩ := hwide
  obtain ⟨C, b, hC, hpb, wb⟩ := hnarrow
  let D : ℝ := max 1 C
  have hD : 0 ≤ D := hC.trans (le_max_right _ _)
  refine ⟨D, fun input => selectLarger (a input) (b input), hD,
    combine a b hpa hpb, ?_⟩
  intro n G
  obtain ⟨A, ha, outA, approxA⟩ := wa n G
  obtain ⟨B, hb, outB, approxB⟩ := wb n G
  have liftBound (c : ℝ) (hc : c ≤ D) {X Y N : Finset (Sym2 (Fin n))}
      (hXY : X.card ≤ Y.card)
      (hNX : (N.card : ℝ) ≤ ((5 / 8 : ℝ) * degreeBound G + c) * X.card) :
      (N.card : ℝ) ≤ ((5 / 8 : ℝ) * degreeBound G + D) * Y.card := by
    have nonneg : 0 ≤ (5 / 8 : ℝ) * degreeBound G + D :=
      add_nonneg (by positivity) hD
    exact hNX.trans ((mul_le_mul_of_nonneg_right (add_le_add_left hc _)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hXY) nonneg))
  by_cases chooseB : (matchingBits A).countP id ≤ (matchingBits B).countP id
  · have hAB : A.card ≤ B.card := by
      rw [matching_count ha.1, matching_count hb.1] at chooseB
      omega
    refine ⟨B, hb, ?_, ?_⟩
    · simp only [selectLarger, outA, outB, if_pos chooseB]
    · intro N hN
      by_cases hG : enoughWidth G
      · exact liftBound 1 (le_max_left _ _) hAB (approxA hG N hN)
      · exact liftBound C (le_max_right _ _) le_rfl (approxB hG N hN)
  · have hBA : B.card ≤ A.card := by
      rw [matching_count ha.1, matching_count hb.1] at chooseB
      omega
    refine ⟨A, ha, ?_, ?_⟩
    · simp only [selectLarger, outA, outB, if_neg chooseB]
    · intro N hN
      by_cases hG : enoughWidth G
      · exact liftBound 1 (le_max_left _ _) le_rfl (approxA hG N hN)
      · exact liftBound C (le_max_right _ _) hBA (approxB hG N hN)

end OMA.R_arxiv_1812_05930_R1_H3_R1
