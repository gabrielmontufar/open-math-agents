import Mathlib

/-! Segment summaries and their quadratic reuse in a maximum-weight rectangle search. -/

open Finset
open scoped BigOperators

namespace MO136421.Bands

def score (f : ℕ → ℝ) (l u : ℕ) : ℝ :=
  ∑ c ∈ Ico l u, f c

private theorem score_split (f : ℕ → ℝ) {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) :
    score f l m + score f m u = score f l u :=
  sum_Ico_consecutive f hl hu

@[simp] theorem score_empty (f : ℕ → ℝ) (l : ℕ) : score f l l = 0 := by
  simp [score]

@[simp] private theorem score_one (f : ℕ → ℝ) (l : ℕ) : score f l (l + 1) = f l := by
  have singleton : Ico l (l + 1) = {l} := by
    ext x
    simp only [mem_Ico, mem_singleton]
    omega
  simp [score, singleton]

structure Summary where
  total : ℝ
  bestPrefix : ℝ
  bestSuffix : ℝ
  best : ℝ

noncomputable def Summary.one (w : ℝ) : Summary := ⟨w, max 0 w, max 0 w, max 0 w⟩

noncomputable def Summary.merge (left right : Summary) : Summary where
  total := left.total + right.total
  bestPrefix := max left.bestPrefix (left.total + right.bestPrefix)
  bestSuffix := max right.bestSuffix (left.bestSuffix + right.total)
  best := max (max left.best right.best) (left.bestSuffix + right.bestPrefix)

structure Correct (f : ℕ → ℝ) (l u : ℕ) (s : Summary) : Prop where
  total : s.total = score f l u
  prefix_bound : ∀ x, l ≤ x → x ≤ u → score f l x ≤ s.bestPrefix
  prefix_witness : ∃ x, l ≤ x ∧ x ≤ u ∧ score f l x = s.bestPrefix
  suffix_bound : ∀ x, l ≤ x → x ≤ u → score f x u ≤ s.bestSuffix
  suffix_witness : ∃ x, l ≤ x ∧ x ≤ u ∧ score f x u = s.bestSuffix
  best_bound : ∀ x y, l ≤ x → x ≤ y → y ≤ u → score f x y ≤ s.best
  best_witness : ∃ x y, l ≤ x ∧ x ≤ y ∧ y ≤ u ∧ score f x y = s.best

private theorem one_correct (f : ℕ → ℝ) (l : ℕ) :
    Correct f l (l + 1) (Summary.one (f l)) := by
  have bound (x y : ℕ) (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ l + 1) :
      score f x y ≤ max 0 (f l) := by
    by_cases equal : x = y
    · subst y
      rw [score_empty]
      exact le_max_left _ _
    · have same_x : x = l := by omega
      have same_y : y = l + 1 := by omega
      rw [same_x, same_y, score_one]
      exact le_max_right _ _
  refine ⟨(score_one f l).symm, fun x h1 h2 => bound l x le_rfl h1 h2, ?_,
    fun x h1 h2 => bound x (l + 1) h1 h2 le_rfl, ?_, bound, ?_⟩
  · by_cases positive : 0 ≤ f l
    · exact ⟨l + 1, by omega, le_rfl, by simp [Summary.one, max_eq_right positive]⟩
    · exact ⟨l, le_rfl, by omega, by simp [Summary.one, max_eq_left (le_of_not_ge positive)]⟩
  · by_cases positive : 0 ≤ f l
    · exact ⟨l, le_rfl, by omega, by simp [Summary.one, max_eq_right positive]⟩
    · exact ⟨l + 1, by omega, le_rfl, by simp [Summary.one, max_eq_left (le_of_not_ge positive)]⟩
  · by_cases positive : 0 ≤ f l
    · exact ⟨l, l + 1, le_rfl, by omega, le_rfl, by simp [Summary.one, max_eq_right positive]⟩
    · exact ⟨l, l, le_rfl, le_rfl, by omega,
        by simp [Summary.one, max_eq_left (le_of_not_ge positive)]⟩

/-- A split summary carries both upper bounds and witnesses for its three extrema. -/
theorem merge_correct {f : ℕ → ℝ} {l m u : ℕ} {a b : Summary} (hl : l ≤ m) (hu : m ≤ u)
    (left : Correct f l m a) (right : Correct f m u b) : Correct f l u (a.merge b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a.total + b.total = score f l u
    rw [left.total, right.total, score_split f hl hu]
  · intro x hx hxu
    change score f l x ≤ max a.bestPrefix (a.total + b.bestPrefix)
    by_cases inside : x ≤ m
    · exact (left.prefix_bound x hx inside).trans (le_max_left _ _)
    · have across : m ≤ x := by omega
      rw [← score_split f hl across, ← left.total]
      exact (add_le_add (le_refl a.total) (right.prefix_bound x across hxu)).trans (le_max_right _ _)
  · change ∃ x, l ≤ x ∧ x ≤ u ∧ score f l x = max a.bestPrefix (a.total + b.bestPrefix)
    by_cases use_left : a.total + b.bestPrefix ≤ a.bestPrefix
    · obtain ⟨x, hx, hxm, attained⟩ := left.prefix_witness
      exact ⟨x, hx, hxm.trans hu, by rwa [max_eq_left use_left]⟩
    · obtain ⟨x, hmx, hxu, attained⟩ := right.prefix_witness
      refine ⟨x, hl.trans hmx, hxu, ?_⟩
      rw [max_eq_right (le_of_not_ge use_left), ← score_split f hl hmx, left.total, attained]
  · intro x hx hxu
    change score f x u ≤ max b.bestSuffix (a.bestSuffix + b.total)
    by_cases inside : m ≤ x
    · exact (right.suffix_bound x inside hxu).trans (le_max_left _ _)
    · have across : x ≤ m := by omega
      rw [← score_split f across hu, ← right.total]
      exact (add_le_add (left.suffix_bound x hx across) (le_refl b.total)).trans (le_max_right _ _)
  · change ∃ x, l ≤ x ∧ x ≤ u ∧ score f x u = max b.bestSuffix (a.bestSuffix + b.total)
    by_cases use_right : a.bestSuffix + b.total ≤ b.bestSuffix
    · obtain ⟨x, hmx, hxu, attained⟩ := right.suffix_witness
      exact ⟨x, hl.trans hmx, hxu, by rwa [max_eq_left use_right]⟩
    · obtain ⟨x, hx, hxm, attained⟩ := left.suffix_witness
      refine ⟨x, hx, hxm.trans hu, ?_⟩
      rw [max_eq_right (le_of_not_ge use_right), ← score_split f hxm hu, right.total, attained]
  · intro x y hx hxy hy
    change score f x y ≤ max (max a.best b.best) (a.bestSuffix + b.bestPrefix)
    by_cases in_left : y ≤ m
    · exact (left.best_bound x y hx hxy in_left).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · by_cases in_right : m ≤ x
      · exact (right.best_bound x y in_right hxy hy).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · have hxm : x ≤ m := by omega
        have hmy : m ≤ y := by omega
        rw [← score_split f hxm hmy]
        exact (add_le_add (left.suffix_bound x hx hxm) (right.prefix_bound y hmy hy)).trans
          (le_max_right _ _)
  · change ∃ x y, l ≤ x ∧ x ≤ y ∧ y ≤ u ∧
      score f x y = max (max a.best b.best) (a.bestSuffix + b.bestPrefix)
    by_cases use_cross : max a.best b.best ≤ a.bestSuffix + b.bestPrefix
    · obtain ⟨x, hx, hxm, suffix⟩ := left.suffix_witness
      obtain ⟨y, hmy, hy, pref⟩ := right.prefix_witness
      refine ⟨x, y, hx, hxm.trans hmy, hy, ?_⟩
      rw [max_eq_right use_cross, ← score_split f hxm hmy, suffix, pref]
    · have internal := le_of_not_ge use_cross
      rw [max_eq_left internal]
      by_cases use_left : b.best ≤ a.best
      · obtain ⟨x, y, hx, hxy, hy, attained⟩ := left.best_witness
        exact ⟨x, y, hx, hxy, hy.trans hu, by rwa [max_eq_left use_left]⟩
      · obtain ⟨x, y, hx, hxy, hy, attained⟩ := right.best_witness
        exact ⟨x, y, hl.trans hx, hxy, hy, by rwa [max_eq_right (le_of_not_ge use_left)]⟩

inductive Band : ℕ → ℕ → Type
  | leaf (l : ℕ) : Band l (l + 1)
  | join {l m u : ℕ} : Band l m → Band m u → Band l u

theorem Band.nonempty {l u : ℕ} (tree : Band l u) : l < u := by
  induction tree with
  | leaf k => omega
  | join _ _ left right => exact left.trans right

noncomputable def Band.evaluate (f : ℕ → ℝ) : {l u : ℕ} → Band l u → Summary
  | _, _, .leaf l => Summary.one (f l)
  | _, _, .join left right => (left.evaluate f).merge (right.evaluate f)

theorem Band.correct (f : ℕ → ℝ) {l u : ℕ} (tree : Band l u) :
    Correct f l u (tree.evaluate f) := by
  induction tree with
  | leaf k => exact one_correct f k
  | join left right lSpec rSpec => exact merge_correct left.nonempty.le right.nonempty.le lSpec rSpec

theorem Band.evaluate_congr {f g : ℕ → ℝ} {l u : ℕ} (tree : Band l u)
    (equal : ∀ c, l ≤ c → c < u → f c = g c) : tree.evaluate f = tree.evaluate g := by
  induction tree with
  | leaf k => exact congrArg Summary.one (equal k le_rfl (by omega))
  | join left right left_ih right_ih =>
    have left_eq := left_ih (fun c h1 h2 => equal c h1 (h2.trans right.nonempty))
    have right_eq := right_ih (fun c h1 h2 => equal c (left.nonempty.le.trans h1) h2)
    exact congrArg₂ Summary.merge left_eq right_eq

def Band.width {l u : ℕ} (_ : Band l u) : ℕ := u - l

def Band.Balanced : {l u : ℕ} → Band l u → Prop
  | _, _, .leaf _ => True
  | _, _, .join left right => left.Balanced ∧ right.Balanced ∧
    left.width ≤ right.width + 1 ∧ right.width ≤ left.width + 1

private theorem join_width {l m u : ℕ} (left : Band l m) (right : Band m u) :
    (left.join right).width = left.width + right.width := by
  have h1 := left.nonempty
  have h2 := right.nonempty
  simp only [Band.width]
  omega

/-- A balanced band exists on every nonempty interval of columns. -/
theorem exists_balanced (l n : ℕ) (positive : 0 < n) :
    ∃ tree : Band l (l + n), tree.Balanced := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases singleton : n = 1
    · subst n
      exact ⟨Band.leaf l, trivial⟩
    · let a := n / 2
      let b := n - a
      have ap : 0 < a := by dsimp [a]; omega
      have bp : 0 < b := by dsimp [a, b]; omega
      have an : a < n := by dsimp [a]; omega
      have bn : b < n := by dsimp [a, b]; omega
      have bound1 : a ≤ b + 1 := by dsimp [a, b]; omega
      have bound2 : b ≤ a + 1 := by dsimp [a, b]; omega
      obtain ⟨left, lb⟩ := ih a an l ap
      obtain ⟨right, rb⟩ := ih b bn (l + a) bp
      have joined : ∃ tree : Band l (l + a + b), tree.Balanced := by
        refine ⟨left.join right, lb, rb, ?_, ?_⟩
        · simpa only [Band.width, Nat.add_sub_cancel_left] using bound1
        · simpa only [Band.width, Nat.add_sub_cancel_left] using bound2
      have endpoint : l + a + b = l + n := by dsimp [a, b]; omega
      rwa [endpoint] at joined

/-- At a node of width k, charge k+1 table entries to each of k+1 refreshes. -/
def Band.tableWork : {l u : ℕ} → Band l u → ℕ
  | _, _, .leaf _ => 4
  | _, _, .join left right =>
    (left.width + right.width + 1) ^ 2 + left.tableWork + right.tableWork

private theorem split_work_bound (a b : ℕ) (ap : 0 < a) (bp : 0 < b)
    (ab : a ≤ b + 1) (ba : b ≤ a + 1) :
    (a + b + 1) ^ 2 + 5 * a ^ 2 + 5 * b ^ 2 ≤ 5 * (a + b) ^ 2 := by
  have shapes : a = b ∨ a = b + 1 ∨ b = a + 1 := by omega
  rcases shapes with same | add_one | add_one
  · subst a
    have square : b ≤ b * b := by simpa using Nat.mul_le_mul_right b bp
    nlinarith
  · subst a
    have square : b ≤ b * b := by simpa using Nat.mul_le_mul_right b bp
    nlinarith
  · subst b
    have square : a ≤ a * a := by simpa using Nat.mul_le_mul_right a ap
    nlinarith

/-- All refreshes of a balanced tree require only quadratic many table-entry operations. -/
theorem Band.tableWork_bound {l u : ℕ} (tree : Band l u) (balanced : tree.Balanced) :
    tree.tableWork ≤ 5 * tree.width ^ 2 := by
  induction tree with
  | leaf k => simp [Band.tableWork, Band.width]
  | join left right left_ih right_ih =>
    obtain ⟨lb, rb, ab, ba⟩ := balanced
    have ap : 0 < left.width := Nat.sub_pos_of_lt left.nonempty
    have bp : 0 < right.width := Nat.sub_pos_of_lt right.nonempty
    have lcost := left_ih lb
    have rcost := right_ih rb
    rw [Band.tableWork, join_width]
    exact (Nat.add_le_add (Nat.add_le_add_left lcost _) rcost).trans
      (split_work_bound _ _ ap bp ab ba)

def below (rows : ℕ → ℕ) (l u cutoff : ℕ) : Finset ℕ :=
  (Ico l u).filter (fun c => rows c < cutoff)

theorem below_card_split (rows : ℕ → ℕ) {l m u : ℕ} (hlm : l ≤ m) (hmu : m ≤ u)
    (cutoff : ℕ) :
    (below rows l u cutoff).card =
      (below rows l m cutoff).card + (below rows m u cutoff).card := by
  have combined : below rows l u cutoff = below rows l m cutoff ∪ below rows m u cutoff := by
    ext c
    simp only [below, mem_union, mem_filter, mem_Ico]
    omega
  rw [combined, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro c hx hy
  simp only [below, mem_filter, mem_Ico] at hx hy
  omega

private theorem below_count_injective (rows : ℕ → ℕ) (l u j k : ℕ)
    (same : (below rows l u j).card = (below rows l u k).card) :
    below rows l u j = below rows l u k := by
  have mono : Monotone (below rows l u) := by
    intro j k h c hc
    have entry := mem_filter.mp hc
    exact mem_filter.mpr ⟨entry.1, entry.2.trans_le h⟩
  rcases le_total j k with h | h
  · exact eq_of_subset_of_card_le (mono h) same.ge
  · exact (eq_of_subset_of_card_le (mono h) same.le).symm

def windowWeight (rows : ℕ → ℕ) (weights : ℕ → ℝ) (lo hi col : ℕ) : ℝ :=
  if lo ≤ rows col ∧ rows col < hi then weights col else 0

/-- An upper threshold can be represented by the number of local points below it. -/
theorem same_count_same_summary (rows : ℕ → ℕ) (weights : ℕ → ℝ) {l u : ℕ}
    (tree : Band l u) (low j k : ℕ) (counts : (below rows l u j).card = (below rows l u k).card) :
    tree.evaluate (windowWeight rows weights low j) = tree.evaluate (windowWeight rows weights low k) := by
  have sets := below_count_injective rows l u j k counts
  apply tree.evaluate_congr
  intro c hc hcu
  have same : c ∈ below rows l u j ↔ c ∈ below rows l u k := by rw [sets]
  have mask : rows c < j ↔ rows c < k := by simpa [below, mem_Ico, hc, hcu] using same
  simp only [windowWeight, mask]

/-- A band with no point on the departing row keeps all of its cached summaries. -/
theorem same_summary_without_departure (rows : ℕ → ℕ) (weights : ℕ → ℝ) {l u : ℕ}
    (tree : Band l u) (low high : ℕ) (outside : ∀ c, l ≤ c → c < u → rows c ≠ low) :
    tree.evaluate (windowWeight rows weights low high) =
      tree.evaluate (windowWeight rows weights (low + 1) high) := by
  apply tree.evaluate_congr
  intro c hc hu
  have away := outside c hc hu
  have same : low ≤ rows c ↔ low + 1 ≤ rows c := by omega
  simp only [windowWeight, same]

section Matrix

variable {n : ℕ}

def permutationMatrix (perm : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if perm i = j then 1 else 0

noncomputable def weightedMatrix (perm : Equiv.Perm (Fin n)) (weights : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal weights * permutationMatrix perm

theorem weightedMatrix_entry (perm : Equiv.Perm (Fin n)) (weights : Fin n → ℝ) (i j : Fin n) :
    weightedMatrix perm weights i j = if perm i = j then weights i else 0 := by
  classical
  rw [weightedMatrix, Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases same : perm i = j <;> simp [Matrix.diagonal, permutationMatrix, same]
  · intro k _ hk
    simp [Matrix.diagonal, Ne.symm hk]
  · simp

def rowAt (perm : Equiv.Perm (Fin n)) (col : ℕ) : ℕ :=
  if inside : col < n then (perm.symm ⟨col, inside⟩).val else n

noncomputable def weightAt (perm : Equiv.Perm (Fin n)) (weights : Fin n → ℝ) (col : ℕ) : ℝ :=
  if inside : col < n then weights (perm.symm ⟨col, inside⟩) else 0

noncomputable def rectangleValue (M : Matrix (Fin n) (Fin n) ℝ)
    (lo hi l u : ℕ) : ℝ :=
  ∑ j : Fin n, if l ≤ j.val ∧ j.val < u then
    ∑ i : Fin n, if lo ≤ i.val ∧ i.val < hi then M i j else 0
  else 0

private theorem column_value (perm : Equiv.Perm (Fin n)) (weights : Fin n → ℝ)
    (lo hi : ℕ) (j : Fin n) :
    (∑ i : Fin n, if lo ≤ i.val ∧ i.val < hi then weightedMatrix perm weights i j else 0) =
      windowWeight (rowAt perm) (weightAt perm weights) lo hi j.val := by
  classical
  rw [Finset.sum_eq_single (perm.symm j)]
  · simp [weightedMatrix_entry, rowAt, weightAt, j.isLt, windowWeight]
  · intro i _ other
    have different : perm i ≠ j := fun equality =>
      other (perm.injective (equality.trans (perm.apply_symm_apply j).symm))
    simp [weightedMatrix_entry, different]
  · simp

private theorem column_reindex (f : ℕ → ℝ) (l u : ℕ) (hu : u ≤ n) :
    score f l u = ∑ j : Fin n, if l ≤ j.val ∧ j.val < u then f j.val else 0 := by
  let incl : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have matched : ((univ : Finset (Fin n)).filter
      (fun j => l ≤ j.val ∧ j.val < u)).map incl = Ico l u := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hk
      exact mem_Ico.mpr (mem_filter.mp hj).2
    · intro hk
      obtain ⟨hkl, hku⟩ := mem_Ico.mp hk
      exact mem_map.mpr ⟨⟨k, hku.trans_le hu⟩, mem_filter.mpr ⟨mem_univ _, hkl, hku⟩, rfl⟩
  rw [score, ← matched, sum_map, sum_filter]
  rfl

theorem rectangle_eq_band (perm : Equiv.Perm (Fin n)) (weights : Fin n → ℝ)
    (lo hi l u : ℕ) (hu : u ≤ n) :
    rectangleValue (weightedMatrix perm weights) lo hi l u =
      score (windowWeight (rowAt perm) (weightAt perm weights) lo hi) l u := by
  rw [column_reindex _ l u hu]
  unfold rectangleValue
  exact sum_congr rfl (fun j _ => by rw [column_value])

def rowWindows (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)).product (range (n + 1))).filter (fun p => p.1 < p.2)

private theorem mem_rowWindows {p : ℕ × ℕ} : p ∈ rowWindows n ↔ p.1 < p.2 ∧ p.2 ≤ n := by
  constructor
  · intro h
    obtain ⟨inside, ordered⟩ := mem_filter.mp h
    have second_lt : p.2 < n + 1 := mem_range.mp (mem_product.mp inside).2
    exact ⟨ordered, by omega⟩
  · rintro ⟨ordered, upper⟩
    exact mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ordered⟩

theorem rowWindows_card_bound (n : ℕ) : (rowWindows n).card ≤ (n + 1) ^ 2 := by
  calc
    (rowWindows n).card ≤ ((range (n + 1)).product (range (n + 1))).card :=
      card_le_card (filter_subset _ _)
    _ = (n + 1) ^ 2 := by rw [product_eq_sprod, card_product, card_range, pow_two]

/-- With at least two rows, a single off-permutation cell witnesses the value zero. -/
theorem zero_rectangle (perm : Equiv.Perm (Fin n)) (weights : Fin n → ℝ) (large : 2 ≤ n) :
    ∃ lo hi l u, lo < hi ∧ hi ≤ n ∧ l < u ∧ u ≤ n ∧
      rectangleValue (weightedMatrix perm weights) lo hi l u = 0 := by
  let r : Fin n := ⟨1, by omega⟩
  let j := perm r
  refine ⟨0, 1, j.val, j.val + 1, by omega, by omega, by omega, j.isLt, ?_⟩
  rw [rectangle_eq_band _ _ _ _ _ _ j.isLt, score_one]
  simp [windowWeight, rowAt, j, r, j.isLt]

theorem singleton_rectangle (perm : Equiv.Perm (Fin 1)) (weights : Fin 1 → ℝ) :
    rectangleValue (weightedMatrix perm weights) 0 1 0 1 = weights 0 := by
  rw [rectangle_eq_band _ _ _ _ _ _ le_rfl, score_one]
  have same : perm.symm (0 : Fin 1) = 0 := Subsingleton.elim _ _
  simp [windowWeight, rowAt, weightAt, same]

theorem singleton_optimal (perm : Equiv.Perm (Fin 1)) (weights : Fin 1 → ℝ)
    (lo hi l u : ℕ) (hl : lo < hi) (hh : hi ≤ 1) (hu : l < u) (hup : u ≤ 1) :
    rectangleValue (weightedMatrix perm weights) lo hi l u = weights 0 := by
  have lo_zero : lo = 0 := by omega
  have hi_one : hi = 1 := by omega
  have l_zero : l = 0 := by omega
  have u_one : u = 1 := by omega
  simpa only [lo_zero, hi_one, l_zero, u_one] using singleton_rectangle perm weights

/-- The quadratic sweep over row windows has a witness that is an optimal nonempty rectangle. -/
theorem optimum_from_scan (perm : Equiv.Perm (Fin n)) (weights : Fin n → ℝ)
    (tree : Band 0 n) (large : 2 ≤ n) :
    ∃ w ∈ rowWindows n, ∃ lo hi l u,
      lo < hi ∧ hi ≤ n ∧ l < u ∧ u ≤ n ∧
      rectangleValue (weightedMatrix perm weights) lo hi l u =
        (tree.evaluate (windowWeight (rowAt perm) (weightAt perm weights) w.1 w.2)).best ∧
      ∀ a b c d, a < b → b ≤ n → c < d → d ≤ n →
        rectangleValue (weightedMatrix perm weights) a b c d ≤
          rectangleValue (weightedMatrix perm weights) lo hi l u := by
  let weight (w : ℕ × ℕ) := windowWeight (rowAt perm) (weightAt perm weights) w.1 w.2
  let scan (w : ℕ × ℕ) := (tree.evaluate (weight w)).best
  have windows : (rowWindows n).Nonempty := ⟨(0, 1), mem_rowWindows.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨w, hw, maximal⟩ := Finset.exists_max_image (rowWindows n) scan windows
  have any_rectangle (a b c d : ℕ) (ab : a < b) (bn : b ≤ n) (cd : c < d) (dn : d ≤ n) :
      rectangleValue (weightedMatrix perm weights) a b c d ≤ scan w := by
    rw [rectangle_eq_band _ _ _ _ _ _ dn]
    have bandBound := (tree.correct (weight (a, b))).best_bound c d (Nat.zero_le _) cd.le dn
    exact bandBound.trans (maximal (a, b) (mem_rowWindows.mpr ⟨ab, bn⟩))
  obtain ⟨l, u, _, lu, un, attains⟩ := (tree.correct (weight w)).best_witness
  by_cases empty : l = u
  · subst u
    have zero_scan : scan w = 0 := attains.symm.trans (score_empty _ _)
    obtain ⟨a, b, c, d, ab, bn, cd, dn, zero⟩ := zero_rectangle perm weights large
    refine ⟨w, hw, a, b, c, d, ab, bn, cd, dn, zero.trans zero_scan.symm, ?_⟩
    intro a' b' c' d' ab' bn' cd' dn'
    rw [zero, ← zero_scan]
    exact any_rectangle a' b' c' d' ab' bn' cd' dn'
  · have lt : l < u := lt_of_le_of_ne lu empty
    have equals_scan : rectangleValue (weightedMatrix perm weights) w.1 w.2 l u = scan w :=
      (rectangle_eq_band perm weights w.1 w.2 l u un).trans attains
    have win := mem_rowWindows.mp hw
    refine ⟨w, hw, w.1, w.2, l, u, win.1, win.2, lt, un, equals_scan, ?_⟩
    intro a b c d ab bn cd dn
    rw [equals_scan]
    exact any_rectangle a b c d ab bn cd dn

end Matrix

end MO136421.Bands

#print axioms MO136421.Bands.merge_correct
#print axioms MO136421.Bands.Band.correct
#print axioms MO136421.Bands.exists_balanced
#print axioms MO136421.Bands.Band.tableWork_bound
#print axioms MO136421.Bands.below_card_split
#print axioms MO136421.Bands.same_count_same_summary
#print axioms MO136421.Bands.same_summary_without_departure
#print axioms MO136421.Bands.rectangle_eq_band
#print axioms MO136421.Bands.singleton_rectangle
#print axioms MO136421.Bands.singleton_optimal
#print axioms MO136421.Bands.rowWindows_card_bound
#print axioms MO136421.Bands.optimum_from_scan
