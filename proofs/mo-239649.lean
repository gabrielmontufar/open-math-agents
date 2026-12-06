import OMAStatements.S_mo_239649
open Complex

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hsub : f / g - z = (f - z * g) / g := by
    field_simp [hg]
    <;> ring
  have hgp : 0 < normSq g := normSq_pos.mpr hg
  have hzp : 0 < 1 + normSq z := by
    linarith [normSq_nonneg z]
  have hfp : 0 < normSq f + normSq g := by
    linarith [normSq_nonneg f]
  have hdp : 0 < 1 + normSq f / normSq g := by
    linarith [div_nonneg (normSq_nonneg f) hgp.le]
  rw [hsub, normSq_div, normSq_div]
  field_simp [hgp.ne', hzp.ne', hfp.ne', hdp.ne']
  <;> ring_nf
  <;> field_simp [hfp.ne']
  <;> ring
