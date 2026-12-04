import OMAStatements.S_oeis_a323741
open OMA.S_oeis_a323741
theorem OMA.solution : type_of% @OMA.S_oeis_a323741.main := by
  have k (n p) (hp : p.Prime) (h : p < (2*n+1)^2) : a n + p ≤ (2*n+1)^2 := by
    have := Nat.le_findGreatest (n := (2*n+1)^2-1) (by omega) hp
    unfold a; omega
  constructor <;> intro h n _ <;> [obtain ⟨p, hp, l, u⟩ := h (2*n) (by omega); obtain ⟨⟨p, hp, l, u⟩, -⟩ := h (2*n+1) (by omega)] <;> nlinarith [k n p hp u, @Nat.add_sub_cancel (2*n) 1]
