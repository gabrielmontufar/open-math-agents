import OMAStatements.S_arxiv_2101_08619
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := fun _ _ _ _ ⟨s, hs⟩ =>
  ⟨fun ⟨f, g, h⟩ => ⟨f, g, fun u v e => ⟨fun q => (h u v e).1 (by simp [q]), (h u v e).2⟩⟩,
   fun ⟨f, g, h⟩ => ⟨fun u => (s u, (f u).2), g, fun u v e => ⟨hs u v e, (h u v e).2⟩⟩⟩
