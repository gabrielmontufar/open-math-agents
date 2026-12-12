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

def prefix (w : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => prefix w n ++ [w n]

def IsRun (A : NFA α σ) (w : ℕ → α) (r : ℕ → σ) : Prop :=
  r 0 ∈ A.start ∧ ∀ n, r (n + 1) ∈ A.step (r n) (w n)

def Often (P : ℕ → Prop) : Prop := ∀ N, ∃ n, N ≤ n ∧ P n

def buchiLanguage (A : NFA α σ) : Set (ℕ → α) :=
  {w | ∃ r : ℕ → σ, IsRun A w r ∧ Often (fun n => r n ∈ A.accept)}

def limitLanguage (L : Language α) : Set (ℕ → α) :=
  {w | Often (fun n => prefix w n ∈ L)}

private theorem run_eval {A : NFA α σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : IsRun A w r) (n : ℕ) : r n ∈ A.eval (prefix w n) := by
  induction n with
  | zero => simpa only [prefix, NFA.eval_nil] using hr.1
  | succ n ih =>
    rw [prefix, NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton]
    exact A.mem_stepSet.mpr ⟨r n, ih, hr.2 n⟩

theorem buchi_subset_limit (A : NFA α σ) : buchiLanguage A ⊆ limitLanguage A.accepts := by
  rintro w ⟨r, hr, hits⟩ N
  obtain ⟨n, nlarge, hn⟩ := hits N
  exact ⟨n, nlarge, A.mem_accepts.mpr ⟨r n, hn, run_eval hr n⟩⟩

theorem limit_monotone {L K : Language α} (h : L ⊆ K) : limitLanguage L ⊆ limitLanguage K := by
  intro w hw N
  obtain ⟨n, nlarge, hn⟩ := hw N
  exact ⟨n, nlarge, h hn⟩

private def dfaState (D : DFA α σ) (w : ℕ → α) (n : ℕ) : σ :=
  D.eval (prefix w n)

private theorem dfaState_succ (D : DFA α σ) (w : ℕ → α) (n : ℕ) :
    dfaState D w (n + 1) = D.step (dfaState D w n) (w n) := by
  simp only [dfaState, prefix, DFA.eval, DFA.evalFrom_append_singleton]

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
  exact decide_eq_true_eq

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
    have hs' := ih hs
    rw [DFA.eval, DFA.evalFrom_append_singleton, ← hs']
    exact hq.1

theorem product_finite_subset (D : DFA α σ) (B : NFA α τ) :
    (productPart D B).accepts ⊆ D.accepts := by
  intro x hx
  obtain ⟨q, ha, hq⟩ := (productPart D B).mem_accepts.mp hx
  rw [DFA.mem_accepts, ← product_eval_state D B hq]
  exact (test_true _).mp (Bool.and_eq_true.mp ha).1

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
    simpa only [limitLanguage, Set.mem_setOf_eq, DFA.mem_accepts, dfaState] using
      (often_test _).mp second_often
  · rintro ⟨⟨r, hr, first_often⟩, second_often⟩
    let first (n : ℕ) := test (r n ∈ B.accept)
    let second (n : ℕ) := test (dfaState D w n ∈ D.accept)
    let run (n : ℕ) : ProductState σ τ := (dfaState D w n, r n, waiting first second n)
    have dfa_often : Often (fun n => dfaState D w n ∈ D.accept) := by
      simpa only [limitLanguage, Set.mem_setOf_eq, DFA.mem_accepts, dfaState] using second_often
    have marked_often := (infinitely_many_marks first second).mpr
      ⟨(often_test _).mpr first_often, (often_test _).mpr dfa_often⟩
    refine ⟨run, ⟨⟨rfl, hr.1, rfl⟩, ?_⟩, ?_⟩
    · intro n
      exact ⟨dfaState_succ D w n, hr.2 n, rfl⟩
    · intro N
      obtain ⟨n, nlarge, hn⟩ := marked_often N
      exact ⟨n, nlarge, hn⟩

end MO122546.Realization

#print axioms MO122546.Realization.deterministic_buchi_eq_limit
#print axioms MO122546.Realization.product_finite_subset
#print axioms MO122546.Realization.product_buchi
