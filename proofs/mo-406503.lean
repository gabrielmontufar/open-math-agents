import OMAStatements.S_mo_406503
open CategoryTheory OMA.S_mo_406503
theorem OMA.solution : type_of% @OMA.S_mo_406503.main :=
  ⟨fun _ _ => ⟨⟨inferInstance⟩, fun _ _ f _ => ⟨⟨fun ⟨η⟩ => LocallyDiscrete.eq_of_hom η, by rintro rfl; exact ⟨𝟙 f⟩⟩, inferInstance⟩⟩,
   ⟨⟨inferInstance⟩, fun _ _ f _ => ⟨fun ⟨η⟩ => Discrete.eq_of_hom η, by rintro rfl; exact ⟨𝟙 (Discrete.mk f)⟩⟩⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ ⟨α⟩ ⟨β⟩ => by
     obtain rfl : _ = _ := Discrete.eq_of_hom α; obtain rfl : _ = _ := Discrete.eq_of_hom β; exact ⟨𝟙 _⟩,
   fun _ _ _ _ _ _ _ _ => ⟨fun _ _ _ _ α β => ⟨NatTrans.hcomp α β⟩, fun _ _ _ _ α β => ⟨NatTrans.prod α β⟩⟩,
   fun _ _ _ _ j _ _ _ _ h => congrArg (·.app j) h⟩
