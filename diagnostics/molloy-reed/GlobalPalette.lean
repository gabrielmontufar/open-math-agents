import Mathlib

/-!
A fixed proper vertex coloring cannot always be repaired by a single permutation
of its palette. For each permutation, one component contains a vertex whose
every incident edge agrees in color with its other endpoint after recoloring.
-/

namespace MolloyReedPalette

abbrev Palette (d : ℕ) := Option (ZMod d)

abbrev Vertex (d : ℕ) :=
  Equiv.Perm (Palette d) × Bool × ZMod d

def graph (d : ℕ) : SimpleGraph (Vertex d) where
  Adj u v := u.1 = v.1 ∧ u.2.1 ≠ v.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def edgeColor {d : ℕ} (u v : Vertex d) : Palette d :=
  some (u.2.2 + v.2.2)

def vertexColor {d : ℕ} (u : Vertex d) : Palette d :=
  u.1.symm (if u.2.1 then some u.2.2 else none)

theorem edgeColor_symmetric {d : ℕ} (u v : Vertex d) :
    edgeColor u v = edgeColor v u := by
  simp [edgeColor, add_comm]

theorem edgeColor_injectiveOn_neighbors {d : ℕ} {u v w : Vertex d}
    (hv : (graph d).Adj u v) (hw : (graph d).Adj u w)
    (h : edgeColor u v = edgeColor u w) : v = w := by
  change u.1 = v.1 ∧ u.2.1 ≠ v.2.1 at hv
  change u.1 = w.1 ∧ u.2.1 ≠ w.2.1 at hw
  refine Prod.ext (hv.1.symm.trans hw.1) (Prod.ext ?_ ?_)
  · cases hu : u.2.1 <;> cases hv' : v.2.1 <;> cases hw' : w.2.1 <;>
      simp_all
  · exact add_left_cancel (Option.some.inj h)

theorem vertexColor_proper {d : ℕ} {u v : Vertex d}
    (h : (graph d).Adj u v) : vertexColor u ≠ vertexColor v := by
  change u.1 = v.1 ∧ u.2.1 ≠ v.2.1 at h
  intro he
  have hcolors :
      (if u.2.1 then some u.2.2 else none) = (if v.2.1 then some v.2.2 else none) := by
    apply u.1.symm.injective
    simpa only [vertexColor, ← h.1] using he
  cases hu : u.2.1 <;> cases hv : v.2.1 <;> simp_all

theorem every_permutation_has_full_reject_degree (d : ℕ) [NeZero d]
    (σ : Equiv.Perm (Palette d)) :
    ∃ u : Vertex d, ∃ f : ZMod d ↪ Vertex d,
      (∀ j, (graph d).Adj u (f j) ∧
        σ (vertexColor (f j)) = edgeColor u (f j)) ∧
      (∀ v, (graph d).Adj u v → ∃ j, f j = v) := by
  let f : ZMod d ↪ Vertex d :=
    ⟨fun j => (σ, true, j), fun _ _ h => congrArg (fun v : Vertex d => v.2.2) h⟩
  refine ⟨(σ, false, 0), f, ?_, ?_⟩
  · intro j
    change (graph d).Adj (σ, false, 0) (σ, true, j) ∧
      σ (vertexColor (σ, true, j)) = edgeColor (σ, false, 0) (σ, true, j)
    simp [graph, vertexColor, edgeColor]
  · rintro ⟨p, side, j⟩ h
    have hp : σ = p := h.1
    have hs : false ≠ side := h.2
    cases side with
    | false => exact (hs rfl).elim
    | true => exact ⟨j, by simp [f, hp]⟩

end MolloyReedPalette
