import OMAStatements.S_mo_280398
open OMA.S_mo_280398
theorem OMA.solution : type_of% @OMA.S_mo_280398.main := by
  rintro C m V tc hV ⟨e, ev, E⟩ hs ⟨O, ho⟩ ac ht
  obtain ⟨s, sv, sd⟩ := hs e ev
  obtain ⟨a, av, ad⟩ := hs s sv
  have oo : OrdLike m O := ⟨fun t h u hu => let ⟨tv, tt, tm⟩ := (ho t).1 h; (ho u).2 ⟨hV t tv u hu, tm u hu, fun v hv => tm v (tt u hu v hv)⟩, fun t h => ((ho t).1 h).2.1⟩
  refine ⟨a, av, fun ⟨x, z, hx, hz, hs⟩ => ?_, fun h => ac O (h O (.inl oo)) ((ht O).1 O ((ho O).2 ⟨h O (.inl oo), oo⟩))⟩
  have ha := hs a ((hx a).2 ⟨av, .inr rfl⟩)
  rcases hz with hz | hz
  · exact E e ((ad e).1 (hz.2 a ((ht z).2.2 z (fun _ h => h) hz.1 a ha) s ((ad s).2 rfl) e ((sd e).2 rfl)) ▸ (sd e).2 rfl)
  · exact ac a av (hz ▸ ha)
