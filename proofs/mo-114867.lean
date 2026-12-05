import OMAStatements.S_mo_114867
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_114867.main := fun A =>
  ⟨fun H U V hU hV ⟨x, hx, xu⟩ ⟨y, hy, yv⟩ => by
    by_contra h
    rcases H Uᶜ Vᶜ hU.isClosed_compl hV.isClosed_compl (fun z hz => by by_contra c; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at c; exact h ⟨z, ⟨hz, c.1⟩, c.2⟩) with a | a
    exacts [a hx xu, a hy yv],
   fun H F G hF hG s => by
    by_contra h
    simp only [not_or, Set.not_subset] at h
    obtain ⟨⟨x, hx, xf⟩, y, hy, yg⟩ := h
    obtain ⟨z, ⟨hz, zf⟩, zg⟩ := H _ _ hF.isOpen_compl hG.isOpen_compl ⟨x, hx, xf⟩ ⟨y, hy, yg⟩
    exact (s hz).elim zf zg⟩
