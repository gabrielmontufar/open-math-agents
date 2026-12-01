import OMAReductions.R_arxiv_1812_05930_R1

/-! Delete all edges touching a vertex set. A bipartite private-neighbor
cover in the remaining induced graph can certify the original fractional
value. Split the uncertified instances into bipartite and nonbipartite cases. -/

namespace OMA.R_arxiv_1812_05930_R1_H2_R2

open OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1

private noncomputable def widthMass {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Sym2 (Fin n) → ℝ) : ℝ :=
  ∑ e ∈ edges G, ((incidentBlock G e).card : ℝ) * x e

private def cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∃ v ∈ S, v ∈ e}

private def wideOnRight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ) (value factor : ℝ) : Prop :=
  ∃ (A B : Finset (Fin n)) (p : ℕ), Disjoint A B ∧
    (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
    (∀ v ∈ B, ∃ u ∈ A, G.Adj u v) ∧ (∀ u ∈ A, G.degree u ≤ p) ∧ 0 < p ∧
    ((edges G).card : ℝ) * ((p : ℝ) * value) ≤
      (factor * widthMass G x + (edges G).card) * B.card

private def certifiedCut {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Sym2 (Fin n) → ℝ) : Prop := by
  classical
  exact ∃ S : Finset (Fin n),
    (edges (cut G S)).Nonempty ∧
    wideOnRight (cut G S) x (∑ e ∈ edges G, x e) ((5 / 8 : ℝ) * degreeBound G + 1)

private def remaining {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  (∃ e ∈ edges G, ∃ f ∈ edges G, (incidentBlock G e).card ≠ (incidentBlock G f).card) ∧
  (∀ A B : Finset (Fin n), G.IsBipartiteWith A B →
    ∃ u ∈ A, 5 * degreeBound G < 8 * G.degree u)

def H1 : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], remaining G →
    G.IsBipartite → ∀ x, feasible G x → ¬ certifiedCut G x →
    ∃ M, inducedMatching G M ∧
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card

def H2 : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], remaining G →
    ¬ G.IsBipartite → ∀ x, feasible G x → ¬ certifiedCut G x →
    ∃ M, inducedMatching G M ∧
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card

section

private theorem cut_adj {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u v : Fin n) : (cut G S).Adj u v ↔ G.Adj u v ∧ u ∉ S ∧ v ∉ S := by
  simp only [cut, SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq]
  constructor
  · rintro ⟨adj, kept⟩
    exact ⟨adj, fun hu => kept ⟨u, hu, Sym2.mem_mk_left ..⟩,
      fun hv => kept ⟨v, hv, Sym2.mem_mk_right ..⟩⟩
  · rintro ⟨adj, hu, hv⟩
    refine ⟨adj, ?_⟩
    rintro ⟨w, hw, hmem⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hu hw
    · exact hv hw

private theorem cut_edges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    edges (cut G S) ⊆ edges G := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h : (cut G S).Adj u v := by simpa [edges] using he
    simpa [edges] using ((cut_adj G S u v).mp h).1

private theorem cut_endpoint {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {e : Sym2 (Fin n)} (he : e ∈ edges (cut G S)) {v : Fin n} (hv : v ∈ e) : v ∉ S := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h : (cut G S).Adj a b := by simpa [edges] using he
    obtain ⟨_, ha, hb⟩ := (cut_adj G S a b).mp h
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ha
    · exact hb

private theorem cut_feasible {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Sym2 (Fin n) → ℝ) (hx : feasible G x) : feasible (cut G S) x := by
  classical
  have sub := cut_edges G S
  refine ⟨fun e he => hx.1 e (sub he), ?_⟩
  intro e he
  have subBlock : incidentBlock (cut G S) e ⊆ incidentBlock G e := by
    intro f hf
    obtain ⟨edge, meet⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨sub edge, meet⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg subBlock
    (fun f hf _ => hx.1 f (Finset.mem_filter.mp hf).1)).trans (hx.2 e (sub he))

private theorem lift_matching {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {M : Finset (Sym2 (Fin n))} (hm : inducedMatching (cut G S) M) : inducedMatching G M := by
  obtain ⟨sub, h⟩ := induced_iff_endpoints.mp hm
  refine induced_iff_endpoints.mpr ⟨sub.trans (cut_edges G S), ?_⟩
  intro e he f hf u hu v hv adj
  exact h e he f hf u hu v hv ((cut_adj G S u v).mpr
    ⟨adj, cut_endpoint G S (sub he) hu, cut_endpoint G S (sub hf) hv⟩)

private theorem width_budget {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Sym2 (Fin n) → ℝ) (hx : feasible G x) : widthMass G x ≤ (edges G).card := by
  classical
  have sub (e : Sym2 (Fin n)) : incidentBlock G e ⊆ edges G := Finset.filter_subset ..
  have filt (e : Sym2 (Fin n)) :
      ((edges G).filter fun f => f ∈ incidentBlock G e) = incidentBlock G e := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hf => ⟨sub e hf, hf⟩⟩
  have sym (e f : Sym2 (Fin n)) (he : e ∈ edges G) (hf : f ∈ edges G) :
      f ∈ incidentBlock G e ↔ e ∈ incidentBlock G f := by
    simp [incidentBlock, he, hf, Finset.inter_comm]
  have total : (∑ e ∈ edges G, ∑ f ∈ incidentBlock G e, x f) = widthMass G x := by
    calc
      _ = ∑ e ∈ edges G, ∑ f ∈ edges G, if f ∈ incidentBlock G e then x f else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, filt]
      _ = ∑ f ∈ edges G, ∑ e ∈ edges G, if f ∈ incidentBlock G e then x f else 0 := Finset.sum_comm
      _ = widthMass G x := by
        unfold widthMass
        apply Finset.sum_congr rfl
        intro f hf
        calc
          _ = ∑ e ∈ edges G, if e ∈ incidentBlock G f then x f else 0 := by
            apply Finset.sum_congr rfl
            intro e he
            rw [sym e f he hf]
          _ = _ := by rw [← Finset.sum_filter, filt]; simp
  rw [← total]
  simpa using (Finset.sum_le_sum fun e he => hx.2 e he)

private theorem certified_case {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (nonempty : (edges G).Nonempty) (x : Sym2 (Fin n) → ℝ) (hx : feasible G x)
    (value factor : ℝ) (hF : 0 ≤ factor) (certificate : wideOnRight G x value factor) :
    ∃ M, inducedMatching G M ∧ value ≤ (factor + 1) * M.card := by
  classical
  obtain ⟨A, B, p, apart, cross, live, cap, hp, weight⟩ := certificate
  have sep := Finset.disjoint_left.mp apart
  have left : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
    intro u hu v hv h
    rcases cross u v h with h | h
    · exact sep hv h.2
    · exact sep hu h.1
  have right : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv h
    rcases cross u v h with h | h
    · exact sep h.1 hu
    · exact sep h.2 hv
  obtain ⟨M, hm, cover⟩ := induced_bipartite_private_cover G A B apart left right live cap
  have hsize : (0 : ℝ) < (edges G).card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have support : (p : ℝ) * value ≤ (factor + 1) * B.card := by
    apply le_of_mul_le_mul_left (a := ((edges G).card : ℝ)) _ hsize
    calc
      _ ≤ (factor * widthMass G x + (edges G).card) * B.card := weight
      _ ≤ (factor * (edges G).card + (edges G).card) * B.card :=
        mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left (width_budget G x hx) hF) _)
          (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨M, hm, ?_⟩
  apply le_of_mul_le_mul_left (a := (p : ℝ)) _ hp'
  calc
    _ ≤ (factor + 1) * B.card := support
    _ ≤ (factor + 1) * ((p : ℝ) * M.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast cover) (by linarith)
    _ = _ := by ring

private theorem certified_cut_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Sym2 (Fin n) → ℝ) (hx : feasible G x) (hw : certifiedCut G x) :
    ∃ M, inducedMatching G M ∧
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + 2) * M.card := by
  classical
  obtain ⟨S, hn, cert⟩ := hw
  obtain ⟨M, hm, bound⟩ := certified_case (cut G S) hn x (cut_feasible G S x hx)
    (∑ e ∈ edges G, x e) ((5 / 8 : ℝ) * degreeBound G + 1) (by positivity) cert
  refine ⟨M, lift_matching G S hm, ?_⟩
  convert bound using 1 <;> ring

end

theorem main : H1 → H2 → OMA.R_arxiv_1812_05930_R1.H2 := by
  intro h₁ h₂
  obtain ⟨A, hA, runA⟩ := h₁
  obtain ⟨B, _, runB⟩ := h₂
  let C : ℝ := max (max A B) 2
  have ca : A ≤ C := (le_max_left A B).trans (le_max_left _ _)
  have cb : B ≤ C := (le_max_right A B).trans (le_max_left _ _)
  have c2 : 2 ≤ C := le_max_right _ _
  refine ⟨C, hA.trans ca, ?_⟩
  intro n G inst mixed noLow x hx
  have raiseBound (d : ℝ) (hd : d ≤ C) {M : Finset (Sym2 (Fin n))}
      (h : (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + d) * M.card) :
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card :=
    h.trans (mul_le_mul_of_nonneg_right (add_le_add_left hd _) (Nat.cast_nonneg _))
  by_cases hw : certifiedCut G x
  · obtain ⟨M, hm, h⟩ := certified_cut_bound G x hx hw
    exact ⟨M, hm, raiseBound 2 c2 h⟩
  by_cases hb : G.IsBipartite
  · obtain ⟨M, hm, h⟩ := runA n G ⟨mixed, noLow⟩ hb x hx hw
    exact ⟨M, hm, raiseBound A ca h⟩
  · obtain ⟨M, hm, h⟩ := runB n G ⟨mixed, noLow⟩ hb x hx hw
    exact ⟨M, hm, raiseBound B cb h⟩

end OMA.R_arxiv_1812_05930_R1_H2_R2
