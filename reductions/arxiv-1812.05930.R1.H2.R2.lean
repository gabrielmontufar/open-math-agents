import OMAReductions.R_arxiv_1812_05930_R1

/-! A bipartite private-neighbor cover bounds the fractional instance when
its positive mass is concentrated on edges of sufficient incident width.
The remaining instances split into bipartite and nonbipartite cases. -/

namespace OMA.R_arxiv_1812_05930_R1_H2_R2

open OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1

private noncomputable def widthMass {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Sym2 (Fin n) → ℝ) : ℝ :=
  ∑ e ∈ edges G, ((incidentBlock G e).card : ℝ) * x e

private def wideOnRight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ) : Prop :=
  ∃ (A B : Finset (Fin n)) (p : ℕ), Disjoint A B ∧
    (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
    (∀ v ∈ B, ∃ u ∈ A, G.Adj u v) ∧ (∀ u ∈ A, G.degree u ≤ p) ∧ 0 < p ∧
    ((edges G).card : ℝ) * ((p : ℝ) * (∑ e ∈ edges G, x e)) ≤
      (((5 / 8 : ℝ) * degreeBound G + 1) * B.card) * widthMass G x

private def remaining {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  (∃ e ∈ edges G, ∃ f ∈ edges G, (incidentBlock G e).card ≠ (incidentBlock G f).card) ∧
  (∀ A B : Finset (Fin n), G.IsBipartiteWith A B →
    ∃ u ∈ A, 5 * degreeBound G < 8 * G.degree u)

def H1 : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], remaining G →
    G.IsBipartite → ∀ x, feasible G x → ¬ wideOnRight G x →
    ∃ M, inducedMatching G M ∧
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card

def H2 : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], remaining G →
    ¬ G.IsBipartite → ∀ x, feasible G x →
    ∃ M, inducedMatching G M ∧
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card

section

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
    (certificate : wideOnRight G x) :
    ∃ M, inducedMatching G M ∧
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + 1) * M.card := by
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
  let F : ℝ := (5 / 8 : ℝ) * degreeBound G + 1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ F * (B.card : ℝ) := mul_nonneg hF (Nat.cast_nonneg _)
  have hsize : (0 : ℝ) < (edges G).card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have support : (p : ℝ) * (∑ e ∈ edges G, x e) ≤ F * B.card := by
    apply le_of_mul_le_mul_left (a := ((edges G).card : ℝ)) _ hsize
    calc
      _ ≤ (F * B.card) * widthMass G x := weight
      _ ≤ (F * B.card) * (edges G).card := mul_le_mul_of_nonneg_left (width_budget G x hx) hB
      _ = _ := mul_comm _ _
  refine ⟨M, hm, ?_⟩
  apply le_of_mul_le_mul_left (a := (p : ℝ)) _ hp'
  calc
    _ ≤ F * B.card := support
    _ ≤ F * ((p : ℝ) * M.card) := mul_le_mul_of_nonneg_left (by exact_mod_cast cover) hF
    _ = _ := by dsimp [F]; ring

end

theorem main : H1 → H2 → OMA.R_arxiv_1812_05930_R1.H2 := by
  intro h₁ h₂
  obtain ⟨A, hA, runA⟩ := h₁
  obtain ⟨B, _, runB⟩ := h₂
  let C : ℝ := max (max A B) 1
  have ca : A ≤ C := (le_max_left A B).trans (le_max_left _ _)
  have cb : B ≤ C := (le_max_right A B).trans (le_max_left _ _)
  have c1 : 1 ≤ C := le_max_right _ _
  refine ⟨C, hA.trans ca, ?_⟩
  intro n G inst mixed noLow x hx
  have raiseBound (d : ℝ) (hd : d ≤ C) {M : Finset (Sym2 (Fin n))}
      (h : (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + d) * M.card) :
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card :=
    h.trans (mul_le_mul_of_nonneg_right (add_le_add_left hd _) (Nat.cast_nonneg _))
  by_cases hw : wideOnRight G x
  · have nonempty : (edges G).Nonempty := by
      obtain ⟨e, he, _⟩ := mixed
      exact ⟨e, he⟩
    obtain ⟨M, hm, h⟩ := certified_case G nonempty x hx hw
    exact ⟨M, hm, raiseBound 1 c1 h⟩
  by_cases hb : G.IsBipartite
  · obtain ⟨M, hm, h⟩ := runA n G ⟨mixed, noLow⟩ hb x hx hw
    exact ⟨M, hm, raiseBound A ca h⟩
  · obtain ⟨M, hm, h⟩ := runB n G ⟨mixed, noLow⟩ hb x hx
    exact ⟨M, hm, raiseBound B cb h⟩

end OMA.R_arxiv_1812_05930_R1_H2_R2
