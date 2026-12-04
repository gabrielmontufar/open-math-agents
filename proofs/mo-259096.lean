import OMAStatements.S_mo_259096
import Mathlib
open OMA.S_mo_259096
theorem OMA.solution : type_of% @OMA.S_mo_259096.main := fun {R M P} _ _ _ _ _ q hq f hf => by
  let S := relations q f
  refine ⟨S.liftQ (q.comp (LinearMap.snd R M P)) (by rintro _ ⟨k, rfl⟩; exact k.2), fun _ _ => rfl, LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun m hm => ?_),
    le_antisymm (by rintro _ ⟨m, rfl⟩; exact map_zero q) fun w hw => ?_, fun m => let ⟨p, hp⟩ := hq m; ⟨S.mkQ (0, p), hp⟩,
    fun ⟨r, hr⟩ => hf ⟨(r.comp S.mkQ).comp (LinearMap.inr R M P), LinearMap.ext fun k => (congrArg r ((Submodule.Quotient.eq S).2 ⟨k, by ext <;> simp⟩)).trans (LinearMap.congr_fun hr (f k))⟩⟩
  · obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero S).1 hm
    simp [Prod.ext_iff] at hk
    simp [← hk.1, hk.2]
  · obtain ⟨⟨m, p⟩, rfl⟩ := S.mkQ_surjective w
    exact ⟨m + f ⟨p, hw⟩, (Submodule.Quotient.eq S).2 ⟨-⟨p, hw⟩, by ext <;> simp⟩⟩
