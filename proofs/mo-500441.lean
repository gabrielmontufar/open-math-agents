import OMAStatements.S_mo_500441
theorem OMA.solution : type_of% @OMA.S_mo_500441.main := by
  intro R G _ σ τ _ _ _ p Hom A _ _ D X Xp v t F V a b hp hd
  refine ⟨fun x ⟨y, e⟩ => e ▸ ⟨⟨F y, rfl⟩, ⟨V y, (b y).trans (a y).symm⟩⟩, ?_⟩
  have hr u : D v u ∈ F.range := ⟨t.symm u, by rw [← hd]; simp⟩
  refine ⟨.ofBijective ((D v).codRestrict F.range hr) ⟨fun x y h => ?_, fun ⟨z, x, hx⟩ => ⟨t x, Subtype.ext ((hd x).trans hx)⟩⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := t.surjective x; obtain ⟨y, rfl⟩ := t.surjective y
  have h := congrArg Subtype.val h; simp only [LinearMap.codRestrict_apply, hd] at h
  exact congrArg t (hp ((a x).symm.trans ((congrArg V h).trans (a y))))
