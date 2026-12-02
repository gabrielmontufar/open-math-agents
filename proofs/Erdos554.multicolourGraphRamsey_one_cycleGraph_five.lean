import FormalConjectures.ErdosProblems.«554»


theorem OMA.solution : type_of% @Erdos554.multicolourGraphRamsey_one_cycleGraph_five :=
  IsLeast.csInf_eq ⟨fun _ ↦ ⟨0, .of_le fun _ _ h ↦ by simp [h.ne, Fin.eq_zero]⟩,
    fun _ hn ↦ let ⟨_, ⟨f⟩⟩ := hn fun _ ↦ 0; Fin.le_of_embedding f.toEmbedding⟩
