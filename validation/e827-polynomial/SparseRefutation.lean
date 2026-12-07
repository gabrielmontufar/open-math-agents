import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos827Shape

structure Power where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

def Power.add (p q : Power) : Power :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d, p.e + q.e⟩

def Power.key (p : Power) : ℕ :=
  p.a + 16 * (p.b + 16 * (p.c + 16 * (p.d + 16 * p.e)))

noncomputable def Power.value (z : Fin 5 → ℝ) (p : Power) : ℝ :=
  z 0 ^ p.a * z 1 ^ p.b * z 2 ^ p.c * z 3 ^ p.d * z 4 ^ p.e

theorem Power.value_add (z : Fin 5 → ℝ) (p q : Power) :
    (p.add q).value z = p.value z * q.value z := by
  simp only [Power.add, Power.value, pow_add] <;> ring

theorem Power.value_pos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) (p : Power) :
    0 < p.value z := by
  exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (hz 0) _) (pow_pos (hz 1) _))
    (pow_pos (hz 2) _)) (pow_pos (hz 3) _)) (pow_pos (hz 4) _)

structure Term where
  power : Power
  coeff : ℤ

abbrev Poly := List Term

noncomputable def Term.value (z : Fin 5 → ℝ) (t : Term) : ℝ :=
  (t.coeff : ℝ) * t.power.value z

noncomputable def eval (z : Fin 5 → ℝ) (p : Poly) : ℝ :=
  (p.map (Term.value z)).sum

@[simp] theorem eval_nil (z : Fin 5 → ℝ) : eval z [] = 0 := rfl

@[simp] theorem eval_cons (z : Fin 5 → ℝ) (t : Term) (p : Poly) :
    eval z (t :: p) = t.value z + eval z p := rfl

@[simp] theorem eval_append (z : Fin 5 → ℝ) (p q : Poly) :
    eval z (p ++ q) = eval z p + eval z q := by simp [eval]

private theorem term_nonpos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) (t : Term)
    (ht : t.coeff ≤ 0) : t.value z ≤ 0 := by
  have hc : (t.coeff : ℝ) ≤ 0 := by exact_mod_cast ht
  exact mul_nonpos_of_nonpos_of_nonneg hc (Power.value_pos z hz t.power).le

private theorem eval_nonpos (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) (p : Poly)
    (hp : ∀ t ∈ p, t.coeff ≤ 0) : eval z p ≤ 0 := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    rw [eval_cons]
    exact add_nonpos (term_nonpos z hz t (hp t (by simp)))
      (ih fun u hu => hp u (List.mem_cons_of_mem _ hu))

private theorem eval_neg (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i) (p : Poly)
    (hp : ∀ t ∈ p, t.coeff ≤ 0) (hn : ∃ t ∈ p, t.coeff < 0) : eval z p < 0 := by
  induction p with
  | nil => simp at hn
  | cons t ts ih =>
    have hs : ∀ u ∈ ts, u.coeff ≤ 0 := fun u hu => hp u (List.mem_cons_of_mem _ hu)
    obtain ⟨u, hu, hc⟩ := hn
    rw [eval_cons]
    rcases List.mem_cons.mp hu with h | h
    · subst u
      have hh : (t.coeff : ℝ) < 0 := by exact_mod_cast hc
      have ht : t.value z < 0 := mul_neg_of_neg_of_pos hh (Power.value_pos z hz t.power)
      linarith [eval_nonpos z hz ts hs]
    · linarith [term_nonpos z hz t (hp t (by simp)), ih hs ⟨u, h, hc⟩]

/-- Merge the next term into the leading term when their full exponent vectors agree. -/
def pushTerm (acc : Poly) (t : Term) : Poly :=
  match acc with
  | [] => [t]
  | u :: rest =>
    if u.power = t.power then ⟨u.power, u.coeff + t.coeff⟩ :: rest
    else t :: u :: rest

private theorem eval_pushTerm (z : Fin 5 → ℝ) (acc : Poly) (t : Term) :
    eval z (pushTerm acc t) = eval z acc + t.value z := by
  cases acc with
  | nil => simp [pushTerm]
  | cons u rest =>
    by_cases h : u.power = t.power
    · simp only [pushTerm, h, if_true, eval_cons, Term.value, Int.cast_add] <;> ring
    · simp only [pushTerm, h, if_false, eval_cons] <;> ring

private theorem eval_fold (z : Fin 5 → ℝ) (p acc : Poly) :
    eval z (p.foldl pushTerm acc) = eval z acc + eval z p := by
  induction p generalizing acc with
  | nil => simp
  | cons t ts ih => simp [ih, eval_pushTerm, add_assoc]

private theorem eval_partition (z : Fin 5 → ℝ) (test : Term → Bool) (p : Poly) :
    eval z (p.filter test) + eval z (p.filter fun t => !test t) = eval z p := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    cases h : test t <;> simp [h] <;> linarith only [ih]

private def below (offset bit : ℕ) (t : Term) : Bool :=
  decide (t.power.key < offset + 2^bit)

/-- Partition by dyadic intervals. The depth decreases structurally in both calls. -/
def splitOrder : ℕ → ℕ → Poly → Poly
  | 0, _, p => p
  | _+1, _, [] => []
  | _+1, _, [t] => [t]
  | n+1, offset, t :: u :: rest =>
    splitOrder n offset ((t :: u :: rest).filter (below offset n)) ++
    splitOrder n (offset + 2^n) ((t :: u :: rest).filter fun v => !below offset n v)

theorem eval_splitOrder (z : Fin 5 → ℝ) (bits offset : ℕ) (p : Poly) :
    eval z (splitOrder bits offset p) = eval z p := by
  induction bits generalizing offset p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons t tail =>
      cases tail with
      | nil => rfl
      | cons u rest =>
        simp only [splitOrder, eval_append, ih]
        exact eval_partition z (below offset n) (t :: u :: rest)

def normalize (p : Poly) : Poly :=
  (splitOrder 20 0 p).foldl pushTerm []

theorem eval_normalize (z : Fin 5 → ℝ) (p : Poly) :
    eval z (normalize p) = eval z p := by
  unfold normalize
  rw [eval_fold, eval_nil, zero_add, eval_splitOrder]

structure Multiple where
  row : ℕ
  power : Power
  weight : ℤ

def getRow (rows : Array Poly) (i : ℕ) : Poly :=
  if hi : i < rows.size then rows[i] else []

def scale (m : Multiple) (p : Poly) : Poly :=
  p.map fun t => ⟨m.power.add t.power, m.weight * t.coeff⟩

def combine (rows : Array Poly) (ms : List Multiple) : Poly :=
  ms.flatMap fun m => scale m (getRow rows m.row)

private theorem eval_scale (z : Fin 5 → ℝ) (m : Multiple) (p : Poly) :
    eval z (scale m p) = (m.weight : ℝ) * m.power.value z * eval z p := by
  induction p with
  | nil => simp [scale]
  | cons t ts ih =>
    change Term.value z ⟨m.power.add t.power, m.weight * t.coeff⟩ + eval z (scale m ts) = _
    rw [ih, eval_cons]
    simp only [Term.value, Power.value_add, Int.cast_mul] <;> ring

private theorem combine_nonneg (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i)
    (rows : Array Poly) (ms : List Multiple)
    (hw : ∀ m ∈ ms, 0 ≤ m.weight)
    (hrows : ∀ i (hi : i < rows.size), 0 ≤ eval z rows[i]) :
    0 ≤ eval z (combine rows ms) := by
  induction ms with
  | nil => simp [combine]
  | cons m ms ih =>
    change 0 ≤ eval z (scale m (getRow rows m.row) ++ combine rows ms)
    rw [eval_append, eval_scale]
    have hw' : (0 : ℝ) ≤ m.weight := by exact_mod_cast hw m (by simp)
    have hr : 0 ≤ eval z (getRow rows m.row) := by
      by_cases hi : m.row < rows.size
      · simpa [getRow, hi] using hrows m.row hi
      · simp [getRow, hi]
    exact add_nonneg (mul_nonneg (mul_nonneg hw' (Power.value_pos z hz m.power).le) hr)
      (ih fun n hn => hw n (List.mem_cons_of_mem _ hn))

def check (rows : Array Poly) (ms : List Multiple) : Bool :=
  let p := normalize (combine rows ms)
  (ms.all (fun m => decide (0 ≤ m.weight)) && p.all (fun t => decide (t.coeff ≤ 0))) &&
    p.any (fun t => decide (t.coeff < 0))

/-- A checked integer linear combination of monomial multiples contradicts
nonnegativity of all rows on the positive orthant. -/
theorem refute (rows : Array Poly) (ms : List Multiple) (ok : check rows ms = true)
    (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i)
    (hrows : ∀ i (hi : i < rows.size), 0 ≤ eval z rows[i]) : False := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at ok
  have hgood := combine_nonneg z hz rows ms ok.1.1 hrows
  have hbad := eval_neg z hz (normalize (combine rows ms)) ok.1.2 ok.2
  rw [eval_normalize] at hbad
  exact (not_lt_of_ge hgood) hbad

/-- Merge two descending lists of terms, adding coefficients of equal powers.
If the fuel runs out, keep all remaining terms. Evaluation is preserved in either case. -/
def mergeTerms : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | fuel+1, t :: p, u :: q =>
    if t.power = u.power then ⟨t.power, t.coeff + u.coeff⟩ :: mergeTerms fuel p q
    else if u.power.key < t.power.key then t :: mergeTerms fuel p (u :: q)
    else u :: mergeTerms fuel (t :: p) q

private theorem eval_mergeTerms (z : Fin 5 → ℝ) (fuel : ℕ) (p q : Poly) :
    eval z (mergeTerms fuel p q) = eval z p + eval z q := by
  induction fuel generalizing p q with
  | zero => simp [mergeTerms]
  | succ n ih =>
    cases p with
    | nil => simp [mergeTerms]
    | cons t p =>
      cases q with
      | nil => simp [mergeTerms]
      | cons u q =>
        by_cases heq : t.power = u.power
        · simp only [mergeTerms, heq, if_true, eval_cons, ih, Term.value, Int.cast_add] <;> ring
        · by_cases hkey : u.power.key < t.power.key
          · simp only [mergeTerms, heq, if_false, hkey, if_true, eval_cons, ih] <;> ring
          · simp only [mergeTerms, heq, hkey, if_false, eval_cons, ih] <;> ring

/-- A checked step adds nonnegative monomial multiples to an accumulated sum. -/
theorem nonneg_after_chunk (rows : Array Poly) (ms : List Multiple) (before after : Poly)
    (fuel : ℕ) (step : mergeTerms fuel before (normalize (combine rows ms)) = after)
    (weights : (ms.all fun m => decide (0 ≤ m.weight)) = true)
    (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i)
    (hrows : ∀ i (hi : i < rows.size), 0 ≤ eval z rows[i]) (acc : 0 ≤ eval z before) :
    0 ≤ eval z after := by
  rw [← step, eval_mergeTerms, eval_normalize]
  simp only [List.all_eq_true, decide_eq_true_eq] at weights
  exact add_nonneg acc (combine_nonneg z hz rows ms weights hrows)

/-- Nonpositivity and a strictly negative coefficient contradict nonnegative evaluation. -/
theorem refute_of_nonneg (p : Poly) (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i)
    (coeffs : (p.all (fun t => decide (t.coeff ≤ 0)) &&
      p.any (fun t => decide (t.coeff < 0))) = true)
    (acc : 0 ≤ eval z p) : False := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at coeffs
  exact (not_lt_of_ge acc) (eval_neg z hz p coeffs.1 coeffs.2)

end Erdos827Shape
