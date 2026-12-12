import Mathlib
import BuchiSynchronization

/-!
# Joint finite-word and Büchi recognition

The construction uses Mathlib's NFA in both interpretations. Its synchronization
condition is the one proved in the companion module.
-/

universe u

namespace MO122546.Realization

variable {α σ τ χ : Type u}

def wordPrefix (w : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => wordPrefix w n ++ [w n]

def IsRun (A : NFA α σ) (w : ℕ → α) (r : ℕ → σ) : Prop :=
  r 0 ∈ A.start ∧ ∀ n, r (n + 1) ∈ A.step (r n) (w n)

def Often (P : ℕ → Prop) : Prop := ∀ N, ∃ n, N ≤ n ∧ P n

def buchiLanguage (A : NFA α σ) : Set (ℕ → α) :=
  {w | ∃ r : ℕ → σ, IsRun A w r ∧ Often (fun n => r n ∈ A.accept)}

def limitLanguage (L : Language α) : Set (ℕ → α) :=
  {w | Often (fun n => wordPrefix w n ∈ L)}

private theorem run_eval {A : NFA α σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : IsRun A w r) (n : ℕ) : r n ∈ A.eval (wordPrefix w n) := by
  induction n with
  | zero => simpa only [wordPrefix, NFA.eval_nil] using hr.1
  | succ n ih =>
    rw [wordPrefix, NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton]
    exact A.mem_stepSet.mpr ⟨r n, ih, hr.2 n⟩

theorem buchi_subset_limit (A : NFA α σ) : buchiLanguage A ⊆ limitLanguage A.accepts := by
  rintro w ⟨r, hr, hits⟩ N
  obtain ⟨n, nlarge, hn⟩ := hits N
  exact ⟨n, nlarge, A.mem_accepts.mpr ⟨r n, hn, run_eval hr n⟩⟩

theorem limit_monotone {L K : Language α} (h : L ≤ K) : limitLanguage L ⊆ limitLanguage K := by
  intro w hw N
  obtain ⟨n, nlarge, hn⟩ := hw N
  exact ⟨n, nlarge, h hn⟩

private def dfaState (D : DFA α σ) (w : ℕ → α) (n : ℕ) : σ :=
  D.eval (wordPrefix w n)

private theorem dfaState_succ (D : DFA α σ) (w : ℕ → α) (n : ℕ) :
    dfaState D w (n + 1) = D.step (dfaState D w n) (w n) := by
  simp only [dfaState, wordPrefix, DFA.eval, DFA.evalFrom_append_singleton]

theorem deterministic_buchi_eq_limit (D : DFA α σ) :
    buchiLanguage D.toNFA = limitLanguage D.accepts := by
  apply Set.Subset.antisymm
  · simpa only [D.toNFA_correct] using buchi_subset_limit D.toNFA
  · intro w hw
    refine ⟨dfaState D w, ⟨?_, ?_⟩, ?_⟩
    · exact Set.mem_singleton_iff.mpr rfl
    · intro n
      exact Set.mem_singleton_iff.mpr (dfaState_succ D w n)
    · intro N
      obtain ⟨n, nlarge, hn⟩ := hw N
      exact ⟨n, nlarge, D.mem_accepts.mp hn⟩

private noncomputable def test (P : Prop) : Bool := @decide P (Classical.propDecidable P)

@[simp] private theorem test_true (P : Prop) : test P = true ↔ P := by
  classical
  by_cases h : P <;> simp [test, h]

private theorem often_test (P : ℕ → Prop) :
    infinitelyOften (fun n => test (P n)) ↔ Often P := by
  simp only [infinitelyOften, Often, test_true]

abbrev ProductState (σ τ : Type u) := σ × τ × Bool

noncomputable def productPart (D : DFA α σ) (B : NFA α τ) : NFA α (ProductState σ τ) where
  start := {s | s.1 = D.start ∧ s.2.1 ∈ B.start ∧ s.2.2 = false}
  step s a := {t | t.1 = D.step s.1 a ∧ t.2.1 ∈ B.step s.2.1 a ∧
    t.2.2 = ((s.2.2 || test (s.2.1 ∈ B.accept)) && !(test (s.1 ∈ D.accept)))}
  accept := {s | (test (s.1 ∈ D.accept) && (s.2.2 || test (s.2.1 ∈ B.accept))) = true}

private theorem product_eval_state (D : DFA α σ) (B : NFA α τ) {x : List α}
    {q : ProductState σ τ} (hq : q ∈ (productPart D B).eval x) : q.1 = D.eval x := by
  induction x using List.reverseRecOn generalizing q with
  | nil => exact hq.1
  | append_singleton x a ih =>
    rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton] at hq
    obtain ⟨s, hs, hq⟩ := (productPart D B).mem_stepSet.mp hq
    have hs' : s.1 = D.evalFrom D.start x := ih hs
    rw [DFA.eval, DFA.evalFrom_append_singleton, ← hs']
    exact hq.1

theorem product_finite_subset (D : DFA α σ) (B : NFA α τ) :
    (productPart D B).accepts ≤ D.accepts := by
  intro x hx
  obtain ⟨q, ha, hq⟩ := (productPart D B).mem_accepts.mp hx
  have mark : (test (q.1 ∈ D.accept) && (q.2.2 || test (q.2.1 ∈ B.accept))) = true := ha
  have final : q.1 ∈ D.accept := (test_true _).mp (Bool.and_eq_true_iff.mp mark).1
  exact D.mem_accepts.mpr (product_eval_state D B hq ▸ final)

theorem product_buchi (D : DFA α σ) (B : NFA α τ) :
    buchiLanguage (productPart D B) = buchiLanguage B ∩ limitLanguage D.accepts := by
  ext w
  constructor
  · rintro ⟨run, hr, hits⟩
    let r (n : ℕ) := (run n).2.1
    let first (n : ℕ) := test (r n ∈ B.accept)
    let second (n : ℕ) := test (dfaState D w n ∈ D.accept)
    have first_state (n : ℕ) : (run n).1 = dfaState D w n := by
      induction n with
      | zero => exact hr.1.1
      | succ n ih =>
        calc
          (run (n + 1)).1 = D.step (run n).1 (w n) := (hr.2 n).1
          _ = dfaState D w (n + 1) := by rw [dfaState_succ, ih]
    have memory (n : ℕ) : (run n).2.2 = waiting first second n := by
      induction n with
      | zero => exact hr.1.2.2
      | succ n ih =>
        have step := (hr.2 n).2.2
        simpa only [waiting, first, second, r, ih, first_state n] using step
    have marked_often : infinitelyOften (marked first second) := by
      intro N
      obtain ⟨n, nlarge, hn⟩ := hits N
      have hit : (test ((run n).1 ∈ D.accept) &&
          ((run n).2.2 || test ((run n).2.1 ∈ B.accept))) = true := hn
      exact ⟨n, nlarge, by simpa only [marked, first, second, r, first_state n, memory n] using hit⟩
    obtain ⟨first_often, second_often⟩ := (infinitely_many_marks first second).mp marked_often
    refine ⟨⟨r, ⟨hr.1.2.1, fun n => (hr.2 n).2.1⟩, (often_test _).mp first_often⟩, ?_⟩
    simpa only [limitLanguage, Set.mem_ofPred_eq, DFA.mem_accepts, dfaState] using
      (often_test _).mp second_often
  · rintro ⟨⟨r, hr, first_often⟩, second_often⟩
    let first (n : ℕ) := test (r n ∈ B.accept)
    let second (n : ℕ) := test (dfaState D w n ∈ D.accept)
    let run (n : ℕ) : ProductState σ τ := (dfaState D w n, r n, waiting first second n)
    have dfa_often : Often (fun n => dfaState D w n ∈ D.accept) := by
      simpa only [limitLanguage, Set.mem_ofPred_eq, DFA.mem_accepts, dfaState] using second_often
    have marked_often := (infinitely_many_marks first second).mpr
      ⟨(often_test _).mpr first_often, (often_test _).mpr dfa_often⟩
    refine ⟨run, ⟨⟨rfl, hr.1, rfl⟩, ?_⟩, ?_⟩
    · intro n
      exact ⟨dfaState_succ D w n, hr.2 n, rfl⟩
    · intro N
      obtain ⟨n, nlarge, hn⟩ := marked_often N
      exact ⟨n, nlarge, hn⟩

private def withTerminal (D : DFA α σ) (s : σ) : Set (Option σ) :=
  {q | q = some s ∨ q = none ∧ s ∈ D.accept}

def finitePart (D : DFA α σ) : NFA α (Option σ) where
  start := withTerminal D D.start
  step
    | none, _ => ∅
    | some s, a => withTerminal D (D.step s a)
  accept := {none}

private theorem finite_stepSet (D : DFA α σ) (s : σ) (a : α) :
    (finitePart D).stepSet (withTerminal D s) a = withTerminal D (D.step s a) := by
  ext q
  rw [NFA.mem_stepSet]
  constructor
  · rintro ⟨t, ht, hq⟩
    rcases ht with rfl | ⟨rfl, _⟩
    · exact hq
    · exact False.elim hq
  · intro hq
    exact ⟨some s, Or.inl rfl, hq⟩

private theorem finite_evalFrom (D : DFA α σ) (s : σ) (x : List α) :
    (finitePart D).evalFrom (withTerminal D s) x = withTerminal D (D.evalFrom s x) := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih => simp only [NFA.evalFrom_cons, DFA.evalFrom_cons, finite_stepSet, ih]

theorem finitePart_accepts (D : DFA α σ) : (finitePart D).accepts = D.accepts := by
  ext x
  rw [NFA.mem_accepts, DFA.mem_accepts]
  change (∃ q ∈ ({none} : Set (Option σ)),
    q ∈ (finitePart D).evalFrom (withTerminal D D.start) x) ↔ D.eval x ∈ D.accept
  rw [finite_evalFrom]
  simp [withTerminal, DFA.eval]

theorem finitePart_buchi (D : DFA α σ) : buchiLanguage (finitePart D) = ∅ := by
  ext w
  constructor
  · rintro ⟨r, hr, hits⟩
    obtain ⟨n, _, hn⟩ := hits 0
    have terminal : r n = none := Set.mem_singleton_iff.mp hn
    have step := hr.2 n
    rw [terminal] at step
    exact False.elim step
  · intro empty
    exact False.elim empty

private def separated (S : Set σ) (T : Set τ) : Set (σ ⊕ τ)
  | .inl s => s ∈ S
  | .inr t => t ∈ T

@[simp] private theorem separated_left (S : Set σ) (T : Set τ) (s : σ) :
    Sum.inl s ∈ separated S T ↔ s ∈ S := Iff.rfl

@[simp] private theorem separated_right (S : Set σ) (T : Set τ) (t : τ) :
    Sum.inr t ∈ separated S T ↔ t ∈ T := Iff.rfl

private def sumPart (A : NFA α σ) (B : NFA α τ) : NFA α (σ ⊕ τ) where
  start := separated A.start B.start
  step
    | .inl s, a => separated (A.step s a) ∅
    | .inr t, a => separated ∅ (B.step t a)
  accept := separated A.accept B.accept

private theorem sum_stepSet (A : NFA α σ) (B : NFA α τ) (S : Set σ) (T : Set τ) (a : α) :
    (sumPart A B).stepSet (separated S T) a = separated (A.stepSet S a) (B.stepSet T a) := by
  ext q
  cases q <;> simp [NFA.mem_stepSet, sumPart, Sum.exists]

private theorem sum_evalFrom (A : NFA α σ) (B : NFA α τ) (S : Set σ) (T : Set τ) (x : List α) :
    (sumPart A B).evalFrom (separated S T) x = separated (A.evalFrom S x) (B.evalFrom T x) := by
  induction x generalizing S T with
  | nil => rfl
  | cons a x ih => simp only [NFA.evalFrom_cons, sum_stepSet, ih]

private theorem sum_accepts (A : NFA α σ) (B : NFA α τ) :
    (sumPart A B).accepts = A.accepts ⊔ B.accepts := by
  ext x
  rw [NFA.mem_accepts]
  change (∃ q ∈ separated A.accept B.accept,
    q ∈ (sumPart A B).evalFrom (separated A.start B.start) x) ↔ x ∈ A.accepts ∨ x ∈ B.accepts
  rw [sum_evalFrom]
  simp [Sum.exists, NFA.mem_accepts]

private theorem map_buchi {A : NFA α σ} {C : NFA α χ} (embed : σ → χ)
    (initial : ∀ s ∈ A.start, embed s ∈ C.start)
    (moves : ∀ s a t, t ∈ A.step s a → embed t ∈ C.step (embed s) a)
    (final : ∀ s ∈ A.accept, embed s ∈ C.accept) :
    buchiLanguage A ⊆ buchiLanguage C := by
  rintro w ⟨r, hr, hits⟩
  refine ⟨fun n => embed (r n), ⟨initial _ hr.1, fun n => moves _ _ _ (hr.2 n)⟩, ?_⟩
  intro N
  obtain ⟨n, nlarge, hn⟩ := hits N
  exact ⟨n, nlarge, final _ hn⟩

private theorem restrict_buchi {A : NFA α σ} {C : NFA α χ} (embed : σ → χ)
    (injective : Function.Injective embed)
    (initial : ∀ s, embed s ∈ C.start → s ∈ A.start)
    (moves : ∀ s a z, z ∈ C.step (embed s) a → ∃ t ∈ A.step s a, embed t = z)
    (final : ∀ s, embed s ∈ C.accept → s ∈ A.accept)
    {w : ℕ → α} {r : ℕ → χ} (hr : IsRun C w r) (hits : Often (fun n => r n ∈ C.accept))
    (entry : ∃ s, embed s = r 0) : w ∈ buchiLanguage A := by
  classical
  have support (n : ℕ) : ∃ s, embed s = r n := by
    induction n with
    | zero => exact entry
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      have step := hr.2 n
      rw [← hs] at step
      obtain ⟨t, _, ht⟩ := moves s _ _ step
      exact ⟨t, ht⟩
  let run (n : ℕ) := Classical.choose (support n)
  have lifted (n : ℕ) : embed (run n) = r n := Classical.choose_spec (support n)
  refine ⟨run, ⟨initial _ ?_, ?_⟩, ?_⟩
  · rw [lifted]
    exact hr.1
  · intro n
    have step : embed (run (n + 1)) ∈ C.step (embed (run n)) (w n) := by
      simpa only [lifted] using hr.2 n
    obtain ⟨t, ht, h⟩ := moves (run n) _ _ step
    exact injective h ▸ ht
  · intro N
    obtain ⟨n, nlarge, hn⟩ := hits N
    exact ⟨n, nlarge, final _ (by simpa only [lifted] using hn)⟩

private theorem left_moves (A : NFA α σ) (B : NFA α τ) (s : σ) (a : α) (z : σ ⊕ τ) :
    z ∈ (sumPart A B).step (.inl s) a ↔ ∃ t ∈ A.step s a, Sum.inl t = z := by
  cases z <;> simp [sumPart]

private theorem right_moves (A : NFA α σ) (B : NFA α τ) (s : τ) (a : α) (z : σ ⊕ τ) :
    z ∈ (sumPart A B).step (.inr s) a ↔ ∃ t ∈ B.step s a, Sum.inr t = z := by
  cases z <;> simp [sumPart]

private theorem sum_buchi (A : NFA α σ) (B : NFA α τ) :
    buchiLanguage (sumPart A B) = buchiLanguage A ∪ buchiLanguage B := by
  ext w
  constructor
  · rintro ⟨r, hr, hits⟩
    cases entry : r 0 with
    | inl s =>
      exact Or.inl (restrict_buchi Sum.inl Sum.inl_injective
        (fun _ hs => hs) (fun s a z => (left_moves A B s a z).mp)
        (fun _ hs => hs) hr hits ⟨s, entry.symm⟩)
    | inr t =>
      exact Or.inr (restrict_buchi Sum.inr Sum.inr_injective
        (fun _ ht => ht) (fun s a z => (right_moves A B s a z).mp)
        (fun _ ht => ht) hr hits ⟨t, entry.symm⟩)
  · rintro (ha | hb)
    · exact map_buchi (A := A) (C := sumPart A B) Sum.inl
        (fun _ hs => hs) (fun _ _ _ ht => ht) (fun _ hs => hs) ha
    · exact map_buchi (A := B) (C := sumPart A B) Sum.inr
        (fun _ hs => hs) (fun _ _ _ ht => ht) (fun _ hs => hs) hb

abbrev RealizationState (σ τ : Type u) := ProductState σ τ ⊕ Option σ

noncomputable def realize (D : DFA α σ) (B : NFA α τ) : NFA α (RealizationState σ τ) :=
  sumPart (productPart D B) (finitePart D)

theorem realize_accepts (D : DFA α σ) (B : NFA α τ) : (realize D B).accepts = D.accepts := by
  rw [realize, sum_accepts, finitePart_accepts]
  exact sup_eq_right.mpr (product_finite_subset D B)

theorem realize_buchi (D : DFA α σ) (B : NFA α τ) :
    buchiLanguage (realize D B) = buchiLanguage B ∩ limitLanguage D.accepts := by
  rw [realize, sum_buchi, product_buchi, finitePart_buchi, Set.union_empty]

theorem realization_card (σ τ : Type u) [Fintype σ] [Fintype τ] :
    Fintype.card (RealizationState σ τ) = 2 * Fintype.card σ * Fintype.card τ + Fintype.card σ + 1 := by
  simp [RealizationState, ProductState]
  ring

/-- The full criterion for simultaneous realization of a regular and a Büchi language. -/
theorem pair_iff [Finite σ] [Finite τ] (D : DFA α σ) (B : NFA α τ) :
    (∃ χ : Type u, Finite χ ∧ ∃ A : NFA α χ,
      A.accepts = D.accepts ∧ buchiLanguage A = buchiLanguage B) ↔
      buchiLanguage B ⊆ limitLanguage D.accepts := by
  constructor
  · rintro ⟨_, _, A, hfin, hbuchi⟩
    rw [← hfin, ← hbuchi]
    exact buchi_subset_limit A
  · intro h
    refine ⟨RealizationState σ τ, inferInstance, realize D B, realize_accepts D B, ?_⟩
    rw [realize_buchi]
    exact Set.inter_eq_left.mpr h

theorem regular_pair_iff [Finite τ] (L : Language α) (regular : L.IsRegular) (B : NFA α τ) :
    (∃ χ : Type u, Finite χ ∧ ∃ A : NFA α χ,
      A.accepts = L ∧ buchiLanguage A = buchiLanguage B) ↔
      buchiLanguage B ⊆ limitLanguage L := by
  obtain ⟨σ, finite, D, hD⟩ := Language.isRegular_iff.mp regular
  rw [← hD]
  exact pair_iff D B

/-- The targets for which finite-language inclusion always lifts to Büchi inclusion. -/
theorem inclusion_criterion [Finite σ] (B : NFA α σ) :
    (∀ (τ : Type u) [Finite τ] (A : NFA α τ),
      A.accepts ≤ B.accepts → buchiLanguage A ⊆ buchiLanguage B) ↔
      buchiLanguage B = limitLanguage B.accepts := by
  constructor
  · intro h
    classical
    let _ : Fintype σ := Fintype.ofFinite σ
    apply Set.Subset.antisymm (buchi_subset_limit B)
    have finite_inclusion : B.toDFA.toNFA.accepts ≤ B.accepts := by
      rw [B.toDFA.toNFA_correct, B.toDFA_correct]
    have incl := h (Set σ) B.toDFA.toNFA finite_inclusion
    simpa only [deterministic_buchi_eq_limit, B.toDFA_correct] using incl
  · intro full τ _ A h
    rw [full]
    exact (buchi_subset_limit A).trans (limit_monotone h)

end MO122546.Realization

#print axioms MO122546.Realization.deterministic_buchi_eq_limit
#print axioms MO122546.Realization.product_finite_subset
#print axioms MO122546.Realization.product_buchi
#print axioms MO122546.Realization.finitePart_accepts
#print axioms MO122546.Realization.finitePart_buchi
#print axioms MO122546.Realization.realize_accepts
#print axioms MO122546.Realization.realize_buchi
#print axioms MO122546.Realization.realization_card
#print axioms MO122546.Realization.regular_pair_iff
#print axioms MO122546.Realization.inclusion_criterion
