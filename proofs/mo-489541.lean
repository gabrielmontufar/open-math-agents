import OMAStatements.S_mo_489541
import Mathlib
open OMA.S_mo_489541
theorem OMA.solution : type_of% @OMA.S_mo_489541.main := by
  constructor
  · let B : P → P → P := fun x y => (0, det x y)
    refine ⟨B, ?_, ?_, ?_, ?_, ?_, fun U s t ⟨hs, es⟩ ⟨ht, et⟩ => ⟨continuousOn_const.prodMk ((hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)), fun h k => by change B (s 1) (t 1) = twist (B (s 0) (t 0)); rw [es h k, et h k]; ext <;> simp [twist, B, det] <;> ring⟩,
      fun _ => (1, 0), fun r => (0, 1 - 2 * r), ⟨continuousOn_const, by simp [twist]⟩, ⟨by fun_prop, by norm_num [twist]⟩, by norm_num [B, det, Prod.ext_iff]⟩
    all_goals intros; ext <;> simp [B, det] <;> ring
  rintro ⟨s, t, ⟨hs, es⟩, ⟨ht, et⟩, hn⟩
  have hc : ContinuousOn (fun r => det (s r) (t r)) I := (hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)
  have he : det (s 1) (t 1) = -det (s 0) (t 0) := by rw [es (by norm_num) (by norm_num), et (by norm_num) (by norm_num)]; simp [det, twist]; ring
  obtain ⟨r, hr, e⟩ : (0:ℝ) ∈ (fun r => det (s r) (t r)) '' I := by
    rcases le_total (det (s 0) (t 0)) 0 with h | h
    exacts [intermediate_value_Icc zero_le_one hc ⟨h, by linarith⟩, intermediate_value_Icc' zero_le_one hc ⟨by linarith, by linarith⟩]
  exact hn r hr e
