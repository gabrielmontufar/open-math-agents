import RadiusProblemDefinitions
import RadiusPrincipiaDefinitions
import Erdos827OctahedralIncidence

open DistinctCircumradii
open EuclideanGeometry
open scoped Classical

namespace Erdos827RadiusBridge

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def coords (p : Plane) : Pt := (p 0, p 1)

noncomputable def planePoint (p : Pt) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p.1 else p.2)

theorem coords_planePoint (p : Pt) : coords (planePoint p) = p := by
  cases p
  rfl

theorem coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem sqdist_coords (p q : Plane) :
    sqdist (coords p) (coords q) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [sqdist, coords, Real.dist_eq, sq_abs]

private theorem eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (squares : x ^ 2 = y ^ 2) : x = y := by
  have h : (x - y) * (x + y) = 0 := by linear_combination squares
  rcases mul_eq_zero.mp h with h | h <;> linarith

private theorem dist_eq_of_sqdist {p : Plane} {o : Pt} {r : ℝ} (hr : 0 ≤ r)
    (h : sqdist o (coords p) = r ^ 2) : dist p (planePoint o) = r := by
  apply eq_of_sq_eq_nonneg dist_nonneg hr
  rw [dist_comm p (planePoint o), ← sqdist_coords, coords_planePoint, h]

theorem on_circle_triangle_iff (a b c : Plane) (r : ℝ) (hnonneg : 0 ≤ r) :
    Erdos827.OnCircleOfRadius {a, b, c} r ↔
      CircumRadiusSq (coords a) (coords b) (coords c) (r ^ 2) := by
  classical
  constructor
  · rintro ⟨o, ho⟩
    have at_sq (p : Plane) (hp : p ∈ ({a, b, c} : Finset Plane)) :
        sqdist (coords o) (coords p) = r ^ 2 := by
      rw [sqdist_coords, dist_comm o p, ho p hp]
    exact ⟨coords o, at_sq a (by simp), at_sq b (by simp), at_sq c (by simp)⟩
  · rintro ⟨o, ha, hb, hc⟩
    refine ⟨planePoint o, ?_⟩
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact dist_eq_of_sqdist hnonneg ha
    · exact dist_eq_of_sqdist hnonneg hb
    · exact dist_eq_of_sqdist hnonneg hc

theorem common_circle_of_common_squared_radius {I : Type}
    (a b c : I → Plane) (rho : ℝ) (nonempty : Nonempty I)
    (h : ∀ i, CircumRadiusSq (coords (a i)) (coords (b i)) (coords (c i)) rho) :
    ∃ r : ℝ, ∀ i, Erdos827.OnCircleOfRadius {a i, b i, c i} r := by
  obtain ⟨i₀⟩ := nonempty
  obtain ⟨p, hp, _, _⟩ := h i₀
  have hrho : 0 ≤ rho := by
    rw [← hp]
    unfold sqdist
    positivity
  refine ⟨Real.sqrt rho, fun i => ?_⟩
  apply (on_circle_triangle_iff (a i) (b i) (c i) _ (Real.sqrt_nonneg _)).2
  rw [Real.sq_sqrt hrho]
  exact h i

noncomputable def fourPoints (p : Fin 4 → Plane) : Finset Plane :=
  Finset.univ.image p

theorem fourPoints_card {p : Fin 4 → Plane} (inj : Function.Injective p) :
    (fourPoints p).card = 4 := by
  calc
    _ = (Finset.univ : Finset (Fin 4)).card := Finset.card_image_of_injective _ inj
    _ = 4 := by simp

noncomputable def omittedTriangle (p : Fin 4 → Plane) (i : Fin 4) : Finset Plane :=
  (Finset.univ.erase i).image p

private theorem omit_eq_erase {p : Fin 4 → Plane} (inj : Function.Injective p) (i : Fin 4) :
    omittedTriangle p i = (fourPoints p).erase (p i) := by
  classical
  ext a
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_erase.mpr
      ⟨fun eq => (Finset.mem_erase.mp hj).1 (inj eq),
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  · intro h
    obtain ⟨neq, mem⟩ := Finset.mem_erase.mp h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨fun eq => neq (congrArg p eq), Finset.mem_univ _⟩, rfl⟩

private theorem omit_subset (p : Fin 4 → Plane) (i : Fin 4) : omittedTriangle p i ⊆ fourPoints p := by
  classical
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

private theorem omit_card {p : Fin 4 → Plane} (inj : Function.Injective p) (i : Fin 4) :
    (omittedTriangle p i).card = 3 := by
  classical
  rw [omittedTriangle, Finset.card_image_of_injective _ inj]
  simp

private theorem omit_injective {p : Fin 4 → Plane} (inj : Function.Injective p) :
    Function.Injective (omittedTriangle p) := by
  classical
  intro i j h
  by_contra neq
  have mem_j : p i ∈ omittedTriangle p j :=
    Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨neq, Finset.mem_univ _⟩, rfl⟩
  rw [← h, omit_eq_erase inj] at mem_j
  exact (Finset.mem_erase.mp mem_j).1 rfl

private theorem every_triple_is_omit {p : Fin 4 → Plane} (inj : Function.Injective p)
    (S : Finset Plane) (sub : S ⊆ fourPoints p) (card : S.card = 3) :
    ∃ i, S = omittedTriangle p i := by
  classical
  have whole_card := fourPoints_card inj
  have diff_card : (fourPoints p \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub, whole_card, card]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp diff_card
  have v_diff : v ∈ fourPoints p \ S := by rw [hv]; simp
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp v_diff).1
  refine ⟨i, ?_⟩
  rw [omit_eq_erase inj, hi]
  ext a
  constructor
  · intro ha
    refine Finset.mem_erase.mpr ⟨?_, sub ha⟩
    intro eq
    subst a
    exact (Finset.mem_sdiff.mp v_diff).2 ha
  · intro ha
    obtain ⟨neq, mem⟩ := Finset.mem_erase.mp ha
    by_contra! not_in
    have in_difference : a ∈ fourPoints p \ S := Finset.mem_sdiff.mpr ⟨mem, not_in⟩
    rw [hv] at in_difference
    exact neq (Finset.mem_singleton.mp in_difference)

theorem omitted_face_iff (p : Fin 4 → Plane) (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
    Erdos827.OnCircleOfRadius (omittedTriangle p i) r ↔
      face (coords (p 0)) (coords (p 1)) (coords (p 2)) (coords (p 3)) i (r ^ 2) := by
  classical
  fin_cases i
  · have erase_zero : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    simpa [omittedTriangle, erase_zero, face] using on_circle_triangle_iff (p 1) (p 2) (p 3) r hr
  · have erase_one : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    simpa [omittedTriangle, erase_one, face] using on_circle_triangle_iff (p 0) (p 2) (p 3) r hr
  · have erase_two : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    simpa [omittedTriangle, erase_two, face] using on_circle_triangle_iff (p 0) (p 1) (p 3) r hr
  · have erase_three : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    simpa [omittedTriangle, erase_three, face] using on_circle_triangle_iff (p 0) (p 1) (p 2) r hr

private theorem squared_radius_nonneg {a b c : Pt} {r : ℝ}
    (h : CircumRadiusSq a b c r) : 0 ≤ r := by
  obtain ⟨o, h, _, _⟩ := h
  rw [← h]
  unfold sqdist
  positivity

private theorem face_radius_nonneg {a b c d : Pt} {i : Fin 4} {r : ℝ}
    (h : face a b c d i r) : 0 ≤ r := by
  fin_cases i <;> exact squared_radius_nonneg h

theorem four_distinct_iff (p : Fin 4 → Plane) (inj : Function.Injective p) :
    Erdos827.HasDistinctCircumradii (fourPoints p) ↔
      FourDistinct (coords (p 0)) (coords (p 1)) (coords (p 2)) (coords (p 3)) := by
  classical
  constructor
  · intro metric i j neq r s hi hj eq
    subst s
    have nonneg := face_radius_nonneg hi
    let radius := Real.sqrt r
    have squared : radius ^ 2 = r := Real.sq_sqrt nonneg
    have hrad : 0 ≤ radius := Real.sqrt_nonneg _
    have ci : Erdos827.OnCircleOfRadius (omittedTriangle p i) radius :=
      (omitted_face_iff p i radius hrad).mpr (by rwa [squared])
    have cj : Erdos827.OnCircleOfRadius (omittedTriangle p j) radius :=
      (omitted_face_iff p j radius hrad).mpr (by rwa [squared])
    exact metric _ (omit_subset p i) _ (omit_subset p j) (omit_card inj i) (omit_card inj j)
      (fun e => neq (omit_injective inj e)) radius ci cj
  · intro coordinate A hA B hB hcardA hcardB neq r ha hb
    obtain ⟨i, rfl⟩ := every_triple_is_omit inj A hA hcardA
    obtain ⟨j, rfl⟩ := every_triple_is_omit inj B hB hcardB
    have hrad : 0 ≤ r := by
      obtain ⟨o, ho⟩ := ha
      obtain ⟨a, hm⟩ := Finset.card_pos.mp (by omega : 0 < (omittedTriangle p i).card)
      rw [← ho a hm]
      exact dist_nonneg
    have hne : i ≠ j := fun h => neq (congrArg (omittedTriangle p) h)
    exact coordinate i j hne _ _
      ((omitted_face_iff p i r hrad).mp ha) ((omitted_face_iff p j r hrad).mp hb) rfl

theorem collinear_of_cross_zero {a b c : Plane} (different : a ≠ b)
    (zero : cross (coords a) (coords b) (coords c) = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  have determinant :
      (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) :=
    sub_eq_zero.mp zero
  have exists_scale :
      ∃ t : ℝ, c 0 - a 0 = t * (b 0 - a 0) ∧ c 1 - a 1 = t * (b 1 - a 1) := by
    by_cases nonzero : b 0 - a 0 ≠ 0
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_, ?_⟩
      · field_simp
      · field_simp
        nlinarith only [determinant]
    · have zero_x : b 0 - a 0 = 0 := not_ne_iff.mp nonzero
      have nonzero_y : b 1 - a 1 ≠ 0 := by
        intro zero_y
        apply different
        apply coords_injective
        exact Prod.ext (sub_eq_zero.mp zero_x).symm (sub_eq_zero.mp zero_y).symm
      rw [zero_x, zero_mul] at determinant
      have cx : c 0 - a 0 = 0 := (mul_eq_zero.mp determinant.symm).resolve_left nonzero_y
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_, ?_⟩
      · rw [zero_x, cx, mul_zero]
      · field_simp
  obtain ⟨t, ht₀, ht₁⟩ := exists_scale
  have hc : c = t • (b - a) + a := by
    apply coords_injective
    apply Prod.ext
    · change c 0 = t * (b 0 - a 0) + a 0
      linarith only [ht₀]
    · change c 1 = t * (b 1 - a 1) + a 1
      linarith only [ht₁]
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨t, by simpa only [vadd_eq_add] using hc⟩

private theorem solve_two_equations {u v x y : ℝ} (p q : ℝ)
    (nonsingular : u * y - v * x ≠ 0) :
    ∃ s t : ℝ, u * s + v * t = p ∧ x * s + y * t = q := by
  let det := u * y - v * x
  have hdet : det ≠ 0 := nonsingular
  refine ⟨(p * y - v * q) / det, (u * q - p * x) / det, ?_, ?_⟩
  · calc
      _ = (u * (p * y - v * q) + v * (u * q - p * x)) / det := by ring
      _ = (p * det) / det := by
        rw [show u * (p * y - v * q) + v * (u * q - p * x) = p * det by
          dsimp [det]
          ring]
      _ = p := by field_simp [hdet]
  · calc
      _ = (x * (p * y - v * q) + y * (u * q - p * x)) / det := by ring
      _ = (q * det) / det := by
        rw [show x * (p * y - v * q) + y * (u * q - p * x) = q * det by
          dsimp [det]
          ring]
      _ = q := by field_simp [hdet]

private theorem squared_circumcenter {a b c : Pt} (h : cross a b c ≠ 0) :
    ∃ o : Pt, sqdist o b = sqdist o a ∧ sqdist o c = sqdist o a := by
  let u := b.1 - a.1
  let v := b.2 - a.2
  let x := c.1 - a.1
  let y := c.2 - a.2
  obtain ⟨s, t, hb, hc⟩ := solve_two_equations (u := u) (v := v) (x := x) (y := y)
    ((u ^ 2 + v ^ 2) / 2) ((x ^ 2 + y ^ 2) / 2) h
  refine ⟨(a.1 + s, a.2 + t), ?_, ?_⟩
  · dsimp [u, v] at hb
    simp only [sqdist]
    linear_combination -2 * hb
  · dsimp [x, y] at hc
    simp only [sqdist]
    linear_combination -2 * hc

private theorem det4_as_power (a b c d o : Pt)
    (hb : sqdist o b = sqdist o a) (hc : sqdist o c = sqdist o a) :
    det4 a b c d = (sqdist o a - sqdist o d) * cross a b c := by
  calc
    det4 a b c d = sqdist o a * cross b c d - sqdist o b * cross a c d
        + sqdist o c * cross a b d - sqdist o d * cross a b c := by
      unfold det4 sqdist cross
      ring
    _ = (sqdist o a - sqdist o d) * cross a b c := by
      rw [hb, hc]
      unfold cross
      ring

theorem det4_zero_iff_four_on_circle (a b c d : Plane)
    (nondegenerate : cross (coords a) (coords b) (coords c) ≠ 0) :
    det4 (coords a) (coords b) (coords c) (coords d) = 0 ↔
      ∃ r : ℝ, Erdos827.OnCircleOfRadius {a, b, c, d} r := by
  classical
  constructor
  · intro zero
    obtain ⟨o, hb, hc⟩ := squared_circumcenter nondegenerate
    have power := det4_as_power (coords a) (coords b) (coords c) (coords d) o hb hc
    rw [zero] at power
    have hd := (sub_eq_zero.mp ((mul_eq_zero.mp power.symm).resolve_right nondegenerate)).symm
    let r := Real.sqrt (sqdist o (coords a))
    have hSq : r ^ 2 = sqdist o (coords a) := by
      apply Real.sq_sqrt
      unfold sqdist
      positivity
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    refine ⟨r, planePoint o, ?_⟩
    intro p hp
    apply dist_eq_of_sqdist hr
    rw [hSq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · exact hb
    · exact hc
    · exact hd
  · rintro ⟨r, o, equidistant⟩
    have sd (p : Plane) (hp : p ∈ ({a, b, c, d} : Finset Plane)) :
        sqdist (coords o) (coords p) = r ^ 2 := by
      rw [sqdist_coords, dist_comm o p, equidistant p hp]
    have eA := sd a (by simp)
    have eB := sd b (by simp)
    have eC := sd c (by simp)
    have eD := sd d (by simp)
    rw [det4_as_power (coords a) (coords b) (coords c) (coords d) (coords o)
      (eB.trans eA.symm) (eC.trans eA.symm), eA, eD, sub_self, zero_mul]

private def fourIndices {N : ℕ} (i j k l : Fin N) : Fin 4 → Fin N := ![i, j, k, l]

private theorem fourIndices_injective {N : ℕ} {i j k l : Fin N}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    Function.Injective (fourIndices i j k l) := by
  intro a b eq
  fin_cases a <;> fin_cases b <;> simp [fourIndices] at eq ⊢ <;> omega

private theorem fourPoints_select {N : ℕ} (p : Fin N → Plane) (i j k l : Fin N) :
    fourPoints (p ∘ fourIndices i j k l) = {p i, p j, p k, p l} := by
  classical
  ext a
  constructor
  · intro h
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
    fin_cases w <;> simp [fourIndices]
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩

private theorem cross_nonzero_of_no_three {N : ℕ} {p : Fin N → Plane}
    (inj : Function.Injective p)
    (no_three : NonTrilinear (Set.range p))
    {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    cross (coords (p i)) (coords (p j)) (coords (p k)) ≠ 0 := by
  intro zero
  have hab : p i ≠ p j := fun eq => (ne_of_lt hij) (inj eq)
  have hbc : p j ≠ p k := fun eq => (ne_of_lt hjk) (inj eq)
  have hac : p i ≠ p k := fun eq => (ne_of_lt (lt_trans hij hjk)) (inj eq)
  exact no_three (Set.mem_range_self i) (Set.mem_range_self j) (Set.mem_range_self k)
    hab hbc hac (collinear_of_cross_zero hab zero)

theorem general_position_coords {N : ℕ} (p : Fin N → Plane)
    (inj : Function.Injective p)
    (position : InGeneralPosition (Set.range p)) :
    GeneralPosition (coords ∘ p) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij eq
    exact (ne_of_lt hij) (inj (coords_injective eq))
  · intro i j k hij hjk zero
    exact cross_nonzero_of_no_three inj position.1 hij hjk zero
  · intro i j k l hij hjk hkl zero
    let select := p ∘ fourIndices i j k l
    have select_inj : Function.Injective select := inj.comp (fourIndices_injective hij hjk hkl)
    have sub : (↑(fourPoints select) : Set Plane) ⊆ Set.range p := by
      intro a ha
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (show a ∈ fourPoints select from ha)
      exact ⟨fourIndices i j k l m, hm⟩
    have card : (↑(fourPoints select) : Set Plane).ncard = 4 := by
      simpa using fourPoints_card select_inj
    obtain ⟨r, o, ho⟩ :=
      (det4_zero_iff_four_on_circle (p i) (p j) (p k) (p l)
        (cross_nonzero_of_no_three inj position.1 hij hjk)).mp zero
    apply position.2 _ sub card
    apply cospherical_iff_exists_sphere.mpr
    refine ⟨⟨o, r⟩, ?_⟩
    intro a ha
    change dist a o = r
    have in_finset : a ∈ fourPoints select := ha
    apply ho a
    simpa only [select, fourPoints_select] using in_finset

theorem every_quadruple_repeats_coords {N : ℕ} (p : Fin N → Plane)
    (inj : Function.Injective p)
    (complete : ∀ T ⊆ (Finset.univ.image p), T.card = 4 →
      ¬ Erdos827.HasDistinctCircumradii T) :
    EveryQuadrupleRepeats (coords ∘ p) := by
  classical
  intro i j k l hij hjk hkl distinct
  let select := p ∘ fourIndices i j k l
  have select_inj : Function.Injective select := inj.comp (fourIndices_injective hij hjk hkl)
  have sub : fourPoints select ⊆ Finset.univ.image p := by
    intro a ha
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨fourIndices i j k l m, Finset.mem_univ _, hm⟩
  apply complete _ sub (fourPoints_card select_inj)
  apply (four_distinct_iff select select_inj).mpr
  exact distinct

theorem metric_octahedral_families {p : Fin 6 → Plane} (h : OctahedralSix (coords ∘ p)) :
    ∃ (e : Fin 3 → Fin 2 → Fin 6) (r : ℝ),
      Function.Bijective (fun s : Fin 3 × Fin 2 => e s.1 s.2) ∧
      ∀ a b c : Fin 2, Erdos827.OnCircleOfRadius
        {p (e 0 a), p (e 1 b), p (e 2 c)} r := by
  obtain ⟨e, rho, indexed, radii⟩ := h
  have radius_sq (s : Fin 2 × Fin 2 × Fin 2) :
      CircumRadiusSq (coords (p (e 0 s.1))) (coords (p (e 1 s.2.1)))
        (coords (p (e 2 s.2.2))) rho := radii s.1 s.2.1 s.2.2
  obtain ⟨r, hr⟩ := common_circle_of_common_squared_radius
    (fun s : Fin 2 × Fin 2 × Fin 2 => p (e 0 s.1))
    (fun s => p (e 1 s.2.1)) (fun s => p (e 2 s.2.2)) rho ⟨(0, 0, 0)⟩ radius_sq
  exact ⟨e, r, indexed, fun a b c => hr (a, b, c)⟩

theorem metric_central_six {p : Fin 6 → Plane} (h : CentralSix (coords ∘ p)) :
    ∃ o : Plane, ∀ x ∈ Set.range p, o + o - x ∈ Set.range p := by
  obtain ⟨o, reflect⟩ := h
  have o₀ : planePoint o 0 = o.1 := congrArg Prod.fst (coords_planePoint o)
  have o₁ : planePoint o 1 = o.2 := congrArg Prod.snd (coords_planePoint o)
  refine ⟨planePoint o, ?_⟩
  rintro a ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := reflect i
  refine ⟨j, coords_injective ?_⟩
  have identity :
      coords (planePoint o + planePoint o - p i) = refl2 o (coords (p i)) := by
    apply Prod.ext
    · change planePoint o 0 + planePoint o 0 - p i 0 = 2 * o.1 - p i 0
      rw [o₀]
      ring
    · change planePoint o 1 + planePoint o 1 - p i 1 = 2 * o.2 - p i 1
      rw [o₁]
      ring
  exact hj.trans identity.symm

theorem classify_metric_complete_six (p : Fin 6 → Plane)
    (inj : Function.Injective p)
    (position : InGeneralPosition (Set.range p))
    (complete : ∀ T ⊆ (Finset.univ.image p), T.card = 4 →
      ¬ Erdos827.HasDistinctCircumradii T)
    (classify : ∀ q : Fin 6 → Pt, GeneralPosition q → EveryQuadrupleRepeats q →
      OctahedralSix q)
    (centralize : ∀ q : Fin 6 → Pt, GeneralPosition q → OctahedralSix q → CentralSix q) :
    (∃ o : Plane, ∀ x ∈ Set.range p, o + o - x ∈ Set.range p) ∧
    (∃ (e : Fin 3 → Fin 2 → Fin 6) (r : ℝ),
      Function.Bijective (fun s : Fin 3 × Fin 2 => e s.1 s.2) ∧
      ∀ a b c : Fin 2, Erdos827.OnCircleOfRadius
        {p (e 0 a), p (e 1 b), p (e 2 c)} r) := by
  have coordinate_position := general_position_coords p inj position
  have octahedral :=
    classify (coords ∘ p) coordinate_position (every_quadruple_repeats_coords p inj complete)
  exact ⟨metric_central_six (centralize (coords ∘ p) coordinate_position octahedral),
    metric_octahedral_families octahedral⟩

theorem metric_midpoint_free (S : Finset Plane)
    (no_three : NonTrilinear (S : Set Plane)) :
    Erdos827OctahedralIncidence.MidpointFree S := by
  intro a ha b hb c hc hab hbc hac middle
  apply no_three ha hb hc hab hbc hac
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · subst p
    exact ⟨0, by simp⟩
  · subst p
    exact ⟨1, by simp [vadd_eq_add]⟩
  · subst p
    refine ⟨2, ?_⟩
    rw [two_smul, vadd_eq_add]
    calc
      c = (a + c) - a := by abel
      _ = (b + b) - a := by rw [middle]
      _ = (b - a) + (b - a) + a := by abel

open Erdos827OctahedralIncidence in
theorem metric_octahedral_witnesses {p : Fin 6 → Plane} (inj : Function.Injective p)
    {e : Fin 3 → Fin 2 → Fin 6} {r : ℝ}
    (indexed : Function.Bijective (fun s : Fin 3 × Fin 2 => e s.1 s.2))
    (circles : ∀ a b c : Fin 2,
      Erdos827.OnCircleOfRadius {p (e 0 a), p (e 1 b), p (e 2 c)} r) :
    ∃ W : Finset (Finset (Finset Plane)), W.card = 12 ∧
      ∀ w ∈ W, ∃ A B : Finset Plane, w = {A, B} ∧
        A ⊆ Finset.univ.image p ∧ B ⊆ Finset.univ.image p ∧
        A.card = 3 ∧ B.card = 3 ∧ (A ∩ B).card = 1 ∧ (A ∪ B).card = 5 ∧
        Erdos827.OnCircleOfRadius A r ∧ Erdos827.OnCircleOfRadius B r := by
  classical
  let bit (b : Bool) : Fin 2 := if b then 1 else 0
  have bit_injective : Function.Injective bit := by
    intro a b h
    cases a <;> cases b <;> simp [bit] at h ⊢
  let label (u : Fin 3 × Bool) := p (e u.1 (bit u.2))
  have label_injective : Function.Injective label := by
    intro u v h
    have eq : (u.1, bit u.2) = (v.1, bit v.2) := indexed.1 (inj h)
    have same_first : u.1 = v.1 := congrArg (Prod.fst : Fin 3 × Fin 2 → Fin 3) eq
    have same_bit : bit u.2 = bit v.2 := congrArg (Prod.snd : Fin 3 × Fin 2 → Fin 2) eq
    exact Prod.ext same_first (bit_injective same_bit)
  have in_six (a : SignChoice) : transversal label a ⊆ Finset.univ.image p := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨e i (bit (a i)), Finset.mem_univ _, rfl⟩
  have on_circle (a : SignChoice) : Erdos827.OnCircleOfRadius (transversal label a) r := by
    have indices : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    simpa [transversal, indices, label] using circles (bit (a 0)) (bit (a 1)) (bit (a 2))
  refine ⟨witnesses label, witnesses_card label_injective, ?_⟩
  intro w hw
  obtain ⟨v, hv, hw₀⟩ := Finset.mem_image.mp hw
  let A := transversal label v.1
  let B := transversal label v.2
  have hA := transversal_card label_injective v.1
  have hB := transversal_card label_injective v.2
  have hi : (A ∩ B).card = 1 :=
    (inter_transversals_card label_injective v.1 v.2).trans ((Finset.mem_filter.mp hv).2).1
  have hu : (A ∪ B).card = 5 := by
    change A.card = 3 at hA
    change B.card = 3 at hB
    have balance := Finset.card_union_add_card_inter A B
    omega
  exact ⟨A, B, hw₀.symm, in_six v.1, in_six v.2, hA, hB, hi, hu,
    on_circle v.1, on_circle v.2⟩

end Erdos827RadiusBridge

#print axioms Erdos827RadiusBridge.on_circle_triangle_iff
#print axioms Erdos827RadiusBridge.common_circle_of_common_squared_radius
#print axioms Erdos827RadiusBridge.four_distinct_iff
#print axioms Erdos827RadiusBridge.collinear_of_cross_zero
#print axioms Erdos827RadiusBridge.det4_zero_iff_four_on_circle
#print axioms Erdos827RadiusBridge.general_position_coords
#print axioms Erdos827RadiusBridge.every_quadruple_repeats_coords
#print axioms Erdos827RadiusBridge.metric_octahedral_families
#print axioms Erdos827RadiusBridge.metric_central_six
#print axioms Erdos827RadiusBridge.classify_metric_complete_six
#print axioms Erdos827RadiusBridge.metric_midpoint_free
#print axioms Erdos827RadiusBridge.metric_octahedral_witnesses
