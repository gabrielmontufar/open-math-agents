import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H1_R1

private theorem checkSix {α : Type} {f : α → Bool} {a b c d e g : α}
    (ha : f a = true) (hb : f b = true) (hc : f c = true)
    (hd : f d = true) (he : f e = true) (hg : f g = true) :
    [a, b, c, d, e, g].all f = true := by
  simp only [List.all_cons, List.all_nil, ha, hb, hc, hd, he, hg, Bool.true_and]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H1_R1.H3 := by
  unfold OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H1_R1.H3
  refine checkSix ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    as_aux_lemma =>
      decide +kernel
