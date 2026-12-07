import OMAReductions.R_mse_3040258_R1

open Filter Topology Cardinal

theorem OMA.disproof : ¬ (OMA.R_mse_3040258_R1.H1) := by
  classical
  let Rep := {f : ℝ → ℝ → ℝ //
    ∃ g h : ℕ → ℝ → ℝ, ∀ x y : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n x * h n y)
        atTop (nhds (f x y))}
  let build (s : Set ℝ) : Rep := ⟨
    fun x _ => if x ∈ s then 1 else 0, by
      refine ⟨fun n x => if n = 0 then (if x ∈ s then 1 else 0) else 0,
        fun _ _ => 1, ?_⟩
      intro x y
      apply tendsto_const_nhds.congr'
      refine eventually_atTop.2 ⟨1, fun N hN => ?_⟩
      have h0 : 0 ∈ Finset.range N := Finset.mem_range.2 hN
      change (if x ∈ s then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.range N, (if n = 0 then (if x ∈ s then 1 else 0) else 0) * 1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro n _ hn
        simp [hn]
      · intro hn
        exact (hn h0).elim⟩
  have hinj : Function.Injective build := by
    intro s t h
    ext x
    have he := congrArg (fun f : Rep => f.val x 0) h
    change (if x ∈ s then (1 : ℝ) else 0) =
      (if x ∈ t then (1 : ℝ) else 0) at he
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all
  have hlarge : Cardinal.mk ℝ < Cardinal.mk (Set ℝ) := by
    calc
      Cardinal.mk ℝ < 2 ^ Cardinal.mk ℝ := Cardinal.cantor _
      _ = Cardinal.mk (Set ℝ) := Cardinal.mk_set.symm
  change ¬ Cardinal.mk Rep ≤ Cardinal.mk ℝ
  intro h
  exact hlarge.not_ge ((Cardinal.mk_le_of_injective hinj).trans h)
