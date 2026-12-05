import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Four binary isometries give a smaller primitive representation in parts of the
strict residual cone for A287616. The two denominator-seven moves are recorded
in desk note #1422008. Two more moves of denominators thirteen and seventeen
repair the pentagonal residue.
The signed two- and three-step moves enlarge the covered part of the interior cone.
The remaining cases distinguish alignment and the two nonaligned residue pairs modulo three.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- The inverse equations force every common output divisor to divide the
denominator. The fixed coordinate and the first output exclude that prime. -/
private theorem primitive_pair {p u v c x y : ℕ} (hp : Nat.Prime p)
    (hprim : u.gcd (v.gcd c) = 1) (a b e f : ℤ)
    (hu : (p : ℤ) * (u : ℤ) = a * (x : ℤ) + b * (y : ℤ))
    (hv : (p : ℤ) * (v : ℤ) = e * (x : ℤ) + f * (y : ℤ))
    (hsafe : c % p ≠ 0 ∨ x % p ≠ 0) : x.gcd (y.gcd c) = 1 := by
  let d := x.gcd (y.gcd c)
  have hd : d ∣ x.gcd (y.gcd c) := Nat.dvd_refl _
  obtain ⟨hdx, hdcY⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨hdy, hdc⟩ := Nat.dvd_gcd_iff.mp hdcY
  have hX := Int.natCast_dvd_natCast.mpr hdx
  have hY := Int.natCast_dvd_natCast.mpr hdy
  have hdu : d ∣ p * u := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul, hu]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hX) (Int.dvd_mul_of_dvd_right hY)
  have hdv : d ∣ p * v := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul, hv]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hX) (Int.dvd_mul_of_dvd_right hY)
  have hdc' := Nat.dvd_trans hdc (Nat.dvd_mul_left c p)
  have hscale := Nat.dvd_gcd hdu (Nat.dvd_gcd hdv hdc')
  have hdp : d ∣ p := by simpa [Nat.gcd_mul_left, hprim] using hscale
  rcases (Nat.dvd_prime hp).mp hdp with h | h
  · exact h
  · have hc0 := Nat.dvd_iff_mod_eq_zero.mp (h ▸ hdc : p ∣ c)
    have hx0 := Nat.dvd_iff_mod_eq_zero.mp (h ▸ hdx : p ∣ x)
    exact False.elim (hsafe.elim (fun hne => hne hc0) (fun hne => hne hx0))

private theorem output_safe {p x a c : ℕ} (hx : p * x = a)
    (h : c % p ≠ 0 ∨ a % (p * p) ≠ 0) : c % p ≠ 0 ∨ x % p ≠ 0 := by
  rcases h with hc | ha
  · exact Or.inl hc
  · right
    intro hx0
    apply ha
    rw [← hx]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.mul_dvd_mul_left p
      (Nat.dvd_iff_mod_eq_zero.mpr hx0))

private theorem uv_seven {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5) (hbound : v < u)
    (h : (u + 4 * v) % 7 = 0) (hsafe : w % 7 ≠ 0 ∨ (u + 4 * v) % 49 ≠ 0) :
    ∃ x y : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd w) = 1 ∧ x % 2 = 1 ∧ y % 6 = 1 := by
  let x := (u + 4 * v) / 7
  let y := (12 * u - v) / 7
  have hx : 7 * x = u + 4 * v := by dsimp [x]; omega
  have hy : 7 * y + v = 12 * u := by
    have hnum : 12 * u - v = 12 * (u + 4 * v) - 49 * v := by omega
    have hmod : (12 * u - v) % 7 = 0 := by rw [hnum, ← hx]; omega
    dsimp [y]
    omega
  have hx' : 7 * (x : ℤ) = (u : ℤ) + 4 * v := by omega
  have hy' : 7 * (y : ℤ) = 12 * (u : ℤ) - v := by omega
  have hnorm : 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 15 * ((u : ℤ) + 4 * v)^2 + 5 * (12 * (u : ℤ) - v)^2 =
        49 * (15 * (u : ℤ)^2 + 5 * (v : ℤ)^2) := by ring
    rw [← hx', ← hy'] at hi
    apply Int.ofNat.inj
    grind
  have hg : x.gcd (y.gcd w) = 1 :=
    primitive_pair (by decide : Nat.Prime 7) hp 1 4 12 (-1) (by omega) (by omega)
      (output_safe hx hsafe)
  exact ⟨x, y, hnorm.trans hn, hg, by omega, by omega⟩

private theorem uw_seven {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hw : w % 10 = 9)
    (hbound : 2 * w < 5 * u)
    (h : (2 * u + 3 * w) % 7 = 0) (hsafe : v % 7 ≠ 0 ∨ (2 * u + 3 * w) % 49 ≠ 0) :
    ∃ x z : ℕ, 15 * x ^ 2 + 5 * v ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (v.gcd z) = 1 ∧ x % 2 = 1 ∧ z % 10 = 1 := by
  let x := (2 * u + 3 * w) / 7
  let z := (15 * u - 2 * w) / 7
  have hx : 7 * x = 2 * u + 3 * w := by dsimp [x]; omega
  have hz : 7 * z + 2 * w = 15 * u := by
    have hnum : 15 * u - 2 * w = 4 * (2 * u + 3 * w) + 7 * u - 14 * w := by omega
    have hmod : (15 * u - 2 * w) % 7 = 0 := by rw [hnum, ← hx]; omega
    dsimp [z]
    omega
  have hx' : 7 * (x : ℤ) = 2 * (u : ℤ) + 3 * w := by omega
  have hz' : 7 * (z : ℤ) = 15 * (u : ℤ) - 2 * w := by omega
  have hnorm : 15 * x ^ 2 + 5 * v ^ 2 + 3 * z ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 15 * (2 * (u : ℤ) + 3 * w)^2 + 3 * (15 * (u : ℤ) - 2 * w)^2 =
        49 * (15 * (u : ℤ)^2 + 3 * (w : ℤ)^2) := by ring
    rw [← hx', ← hz'] at hi
    apply Int.ofNat.inj
    grind
  have hp' : u.gcd (w.gcd v) = 1 := by rwa [Nat.gcd_comm w v]
  have hg : x.gcd (z.gcd v) = 1 :=
    primitive_pair (by decide : Nat.Prime 7) hp' 2 3 15 (-2) (by omega) (by omega)
      (output_safe hx hsafe)
  exact ⟨x, z, hnorm.trans hn, by rwa [Nat.gcd_comm v z], by omega, by omega⟩

private theorem uv_thirteen {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5) (hbound : v < u)
    (h : (11 * u - 4 * v) % 13 = 0)
    (hsafe : w % 13 ≠ 0 ∨ (11 * u - 4 * v) % 169 ≠ 0) :
    ∃ x y : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd w) = 1 ∧ x % 2 = 1 ∧ y % 6 = 1 := by
  let x := (11 * u - 4 * v) / 13
  let y := (12 * u + 11 * v) / 13
  have hx : 13 * x = 11 * u - 4 * v := by dsimp [x]; omega
  have hy : 13 * y = 12 * u + 11 * v := by
    have hnum : 12 * u + 11 * v + 13 * (5 * u - 3 * v) = 7 * (11 * u - 4 * v) := by
      omega
    have hmod : (12 * u + 11 * v) % 13 = 0 := by rw [← hx] at hnum; omega
    dsimp [y]
    omega
  have hx' : 13 * (x : ℤ) = 11 * (u : ℤ) - 4 * v := by omega
  have hy' : 13 * (y : ℤ) = 12 * (u : ℤ) + 11 * v := by omega
  have hnorm : 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 15 * (11 * (u : ℤ) - 4 * v)^2 + 5 * (12 * (u : ℤ) + 11 * v)^2 =
        169 * (15 * (u : ℤ)^2 + 5 * (v : ℤ)^2) := by ring
    rw [← hx', ← hy'] at hi
    apply Int.ofNat.inj
    grind
  have hg : x.gcd (y.gcd w) = 1 :=
    primitive_pair (by decide : Nat.Prime 13) hp 11 4 (-12) 11 (by omega) (by omega)
      (output_safe hx hsafe)
  exact ⟨x, y, hnorm.trans hn, hg, by omega, by omega⟩

private theorem vw_seventeen {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hv : v % 6 = 5) (hw : w % 10 = 9)
    (hbound : 5 * v < w) (h : (7 * v + 12 * w) % 17 = 0)
    (hsafe : u % 17 ≠ 0 ∨ (7 * v + 12 * w) % 289 ≠ 0) :
    ∃ y z : ℕ, 15 * u ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      u.gcd (y.gcd z) = 1 ∧ y % 6 = 1 ∧ z % 2 = 1 := by
  let y := (7 * v + 12 * w) / 17
  let z := (7 * w - 20 * v) / 17
  have hy : 17 * y = 7 * v + 12 * w := by dsimp [y]; omega
  have hz : 17 * z + 20 * v = 7 * w := by
    have hnum : 7 * w - 20 * v = 2 * (7 * v + 12 * w) - 17 * (2 * v + w) := by
      omega
    have hmod : (7 * w - 20 * v) % 17 = 0 := by rw [hnum, ← hy]; omega
    dsimp [z]
    omega
  have hy' : 17 * (y : ℤ) = 7 * (v : ℤ) + 12 * w := by omega
  have hz' : 17 * (z : ℤ) = 7 * (w : ℤ) - 20 * v := by omega
  have hnorm : 15 * u ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 5 * (7 * (v : ℤ) + 12 * w)^2 + 3 * (7 * (w : ℤ) - 20 * v)^2 =
        289 * (5 * (v : ℤ)^2 + 3 * (w : ℤ)^2) := by ring
    rw [← hy', ← hz'] at hi
    apply Int.ofNat.inj
    grind
  have hp' : v.gcd (w.gcd u) = 1 := by rwa [← Nat.gcd_assoc, Nat.gcd_comm (v.gcd w) u]
  have hg : y.gcd (z.gcd u) = 1 :=
    primitive_pair (by decide : Nat.Prime 17) hp' 7 (-12) 20 7 (by omega) (by omega)
      (output_safe hy hsafe)
  rw [← Nat.gcd_assoc, Nat.gcd_comm (y.gcd z) u] at hg
  exact ⟨y, z, hnorm.trans hn, hg, by omega, by omega⟩

private theorem uncovered {a b p : ℕ}
    (h : ¬ (a % p = 0 ∧ (b % p ≠ 0 ∨ a % (p * p) ≠ 0))) (ha : a % p = 0) :
    b % p = 0 ∧ a % (p * p) = 0 :=
  ⟨Classical.byContradiction (fun hb => h ⟨ha, Or.inl hb⟩),
    Classical.byContradiction (fun hb => h ⟨ha, Or.inr hb⟩)⟩

private theorem unaligned_residues {u v w : ℕ} (hv : v % 6 = 5)
    (huw : (u + w) % 3 ≠ 0) (huv : (u + v + 2 * w) % 3 ≠ 0)
    (h : u % 3 ≠ w % 3) :
    (u % 3 = 0 ∧ w % 3 = 1) ∨ (u % 3 = 2 ∧ w % 3 = 0) := by
  have huCases : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hwCases : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases huCases with hu0 | hu1 | hu2 <;>
    rcases hwCases with hw0 | hw1 | hw2 <;> omega

open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1 (drop_repair)

private theorem drop_regret_or_height {n u v w x y z : ℕ}
    (hq : 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23)
    (hu : u % 2 = 1) (hv : v % 6 = 5) (hw : w % 10 = 9)
    (huv : u % 4 = v % 4) (huw : (u + w) % 3 ≠ 0)
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (hchange : x % 4 ≠ y % 4 ∨ (x + z) % 3 = 0 ∨ x + y + z < u + v + w) :
    let rank := fun x y z : ℕ =>
      let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
      let b := if odd ∧ y % 6 = 1 then 0 else 1
      let c := if odd ∧ z % 10 = 1 then 0 else 1
      let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
        (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
      s * (3 * (120 * n + 23) + 1) + x + y + z
    rank x y z < rank u v w := by
  let weight := fun a b c : ℕ =>
    let odd := a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1
    let dv := if odd ∧ b % 6 = 1 then 0 else 1
    let dw := if odd ∧ c % 10 = 1 then 0 else 1
    5 * (dv + dw) + (if odd ∧ a % 4 ≠ b % 4 then 0 else dv) +
      (if (a + c) % 3 = 0 then 0 else dw) + (if odd then 0 else 2)
  have hvOdd : v % 2 = 1 := by omega
  have hwOdd : w % 2 = 1 := by omega
  have old : weight u v w = 12 := by simp [weight, hu, hvOdd, hwOdd, hv, hw, huv, huw]
  change weight x y z * (3 * (120 * n + 23) + 1) + x + y + z <
    weight u v w * (3 * (120 * n + 23) + 1) + u + v + w
  have strict (h : weight x y z < 12) :
      weight x y z * (3 * (120 * n + 23) + 1) + x + y + z <
        weight u v w * (3 * (120 * n + 23) + 1) + u + v + w := by
    have hxx := Nat.le_self_pow (by decide : 2 ≠ 0) x
    have hyy := Nat.le_self_pow (by decide : 2 ≠ 0) y
    have hzz := Nat.le_self_pow (by decide : 2 ≠ 0) z
    have hsize : x + y + z < 3 * (120 * n + 23) + 1 := by omega
    have hscale := Nat.mul_le_mul_right (3 * (120 * n + 23) + 1)
      (show weight x y z + 1 ≤ weight u v w by omega)
    rw [Nat.add_mul, Nat.one_mul] at hscale
    omega
  rcases hchange with hd | hd | hd
  · apply strict
    simp [weight, hx, hy, hz, hd] <;> split_ifs <;> decide
  · apply strict
    simp [weight, hx, hy, hz, hd] <;> split_ifs <;> decide
  · have hmax : weight x y z ≤ 12 := by
      simp [weight, hx, hy, hz] <;> split_ifs <;> decide
    have hscale := Nat.mul_le_mul_right (3 * (120 * n + 23) + 1)
      (show weight x y z ≤ weight u v w by omega)
    omega

private theorem uw_negative {n a b w : ℕ}
    (hn : 15 * a ^ 2 + 5 * b ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : a.gcd (b.gcd w) = 1) (ha : a % 2 = 1) (hw : w % 10 = 9)
    (halign : a % 3 = w % 3) (hwindow : 5 * a < 2 * w) :
    ∃ x z : ℕ, 15 * x ^ 2 + 5 * b ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (b.gcd z) = 1 ∧ x % 2 = 1 ∧ z % 10 = 1 := by
  let x := (2 * a + w) / 3
  let z := (2 * w - 5 * a) / 3
  have hx : 3 * x = 2 * a + w := by dsimp [x]; omega
  have hz : 3 * z + 5 * a = 2 * w := by dsimp [z]; omega
  have hx' : 3 * (x : ℤ) = 2 * (a : ℤ) + w := by omega
  have hz' : 3 * (z : ℤ) = 2 * (w : ℤ) - 5 * a := by omega
  have heq : 15 * x ^ 2 + 5 * b ^ 2 + 3 * z ^ 2 = 15 * a ^ 2 + 5 * b ^ 2 + 3 * w ^ 2 := by
    have hi : 15 * (2 * (a : ℤ) + w) ^ 2 + 3 * (2 * (w : ℤ) - 5 * a) ^ 2 =
        9 * (15 * (a : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2) := by ring
    rw [← hx', ← hz'] at hi
    apply Int.ofNat.inj
    grind
  have hq := heq.trans hn
  refine ⟨x, z, hq, ?_, by omega, by omega⟩
  apply ElementaryChambers.primitive_from_scaled_inverse
    (d := 3) (u := (a : ℤ)) (v := (b : ℤ)) (w := (w : ℤ))
    (a := (x : ℤ)) (b := (b : ℤ)) (c := (z : ℤ))
    (Or.inr (Or.inl rfl)) hq (by simpa using hp) rfl rfl rfl
  intro p px pb pz
  have hinvA : 3 * (a : ℤ) = 2 * (x : ℤ) - z := by omega
  have hinvW : 3 * (w : ℤ) = 5 * (x : ℤ) + 2 * z := by omega
  exact ⟨hinvA ▸ Int.dvd_sub (Int.dvd_mul_of_dvd_right px) pz,
    Int.dvd_mul_of_dvd_right pb,
    hinvW ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right px) (Int.dvd_mul_of_dvd_right pz)⟩

private theorem vw_positive {n a b w : ℕ}
    (hn : 15 * a ^ 2 + 5 * b ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : a.gcd (b.gcd w) = 1) (hb : b % 2 = 1)
    (halign : b % 8 = w % 8) (hwindow : w ≤ 5 * b) :
    ∃ y z : ℕ, 15 * a ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      a.gcd (y.gcd z) = 1 ∧ 4 * y = b + 3 * w ∧ 4 * z + w = 5 * b ∧
      y % 2 = 1 ∧ z % 2 = 1 := by
  let y := (b + 3 * w) / 4
  let z := (5 * b - w) / 4
  have hy : 4 * y = b + 3 * w := by dsimp [y]; omega
  have hz : 4 * z + w = 5 * b := by dsimp [z]; omega
  have hy' : 4 * (y : ℤ) = (b : ℤ) + 3 * w := by omega
  have hz' : 4 * (z : ℤ) = 5 * (b : ℤ) - w := by omega
  have heq : 15 * a ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 15 * a ^ 2 + 5 * b ^ 2 + 3 * w ^ 2 := by
    have hi : 5 * ((b : ℤ) + 3 * w) ^ 2 + 3 * (5 * (b : ℤ) - w) ^ 2 =
        16 * (5 * (b : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2) := by ring
    rw [← hy', ← hz'] at hi
    apply Int.ofNat.inj
    grind
  have hq := heq.trans hn
  refine ⟨y, z, hq, ?_, hy, hz, by omega, by omega⟩
  apply ElementaryChambers.primitive_from_scaled_inverse
    (d := 4) (u := (a : ℤ)) (v := (b : ℤ)) (w := (w : ℤ))
    (a := (a : ℤ)) (b := (y : ℤ)) (c := (z : ℤ))
    (Or.inr (Or.inr rfl)) hq (by simpa using hp) rfl rfl rfl
  intro p pa py pz
  have hinvB : 4 * (b : ℤ) = (y : ℤ) + 3 * z := by omega
  have hinvW : 4 * (w : ℤ) = 5 * (y : ℤ) - z := by omega
  exact ⟨Int.dvd_mul_of_dvd_right pa,
    hinvB ▸ Int.dvd_add py (Int.dvd_mul_of_dvd_right pz),
    hinvW ▸ Int.dvd_sub (Int.dvd_mul_of_dvd_right py) pz⟩

/-- If the second signed coordinate is negative, its absolute value repairs the residue modulo six. -/
private theorem uv_negative {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (huv : u % 4 = v % 4) (hbound : 3 * u < v) :
    ∃ x y : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd w) = 1 ∧ x % 2 = 1 ∧ y % 6 = 1 := by
  obtain ⟨hq, hg⟩ := ElementaryChambers.pair_uv u v w 1 (Or.inl rfl) (by omega) n hn hp
  simp only [Int.mul_one] at hq hg
  let x := ((u : ℤ) + v) / 2
  let y := (3 * (u : ℤ) - v) / 2
  change 15 * x.natAbs ^ 2 + 5 * y.natAbs ^ 2 + 3 * w ^ 2 = 120 * n + 23 at hq
  change x.natAbs.gcd (y.natAbs.gcd w) = 1 at hg
  have hx : 2 * x = (u : ℤ) + v := by dsimp [x]; omega
  have hy : 2 * y = 3 * (u : ℤ) - v := by dsimp [y]; omega
  have hyneg : y < 0 := by omega
  have hxo := ElementaryChambers.natAbs_odd (z := x) (by omega)
  have hy6 : y.natAbs % 6 = 1 := by
    rcases Int.natAbs_eq_iff.mp (rfl : y.natAbs = y.natAbs) with hpos | hneg <;> omega
  exact ⟨x.natAbs, y.natAbs, hq, hg, hxo, hy6⟩

private theorem sum_mod_three {s w : ℕ}
    (h : (6 * s + 2 * w) % 18 = (2 * w) % 18) : s % 3 = 0 := by
  have hleft := Nat.mod_add_div (6 * s + 2 * w) 18
  have hright := Nat.mod_add_div (2 * w) 18
  rw [h] at hleft
  omega

private theorem uv_residues {u v w a b : ℕ}
    (ha : 2 * a = u + v) (hb : 2 * b + v = 3 * u) (hv : v % 6 = 5)
    (huv : u % 4 = v % 4) (hmod : (u + w) % 3 = 1) (hbo : b % 2 = 1) :
    a % 3 = w % 3 ∧ a % 4 = b % 4 ∧ b % 6 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · clear hb huv hbo
    omega
  · clear hv hmod hbo
    omega
  · clear ha huv hmod
    omega

private theorem odd_of_ten {t : ℕ} (h : t % 10 = 1 ∨ t % 10 = 9) : t % 2 = 1 := by
  rcases h with h | h <;> omega

private theorem odd_of_six {t : ℕ} (h : t % 6 = 1) : t % 2 = 1 := by omega

private theorem uv_uw_outside {a u v w : ℕ}
    (ha : 2 * a = u + v) (hw : 2 * w ≤ 5 * a) (h : 5 * (u + v) < 4 * w) : False := by
  omega

private theorem uw_after_uv_mod_eight {a x w : ℕ}
    (hx : 3 * x = 2 * a + w) (hxa : x % 4 = a % 4) : (2 * a) % 8 = (2 * w) % 8 := by
  have haw : a % 4 = w % 4 := by omega
  change (2 * a) % (2 * 4) = (2 * w) % (2 * 4)
  simp only [Nat.mul_mod_mul_left, haw]

private theorem uv_uw_heights {u v w a b x z : ℕ}
    (ha : 2 * a = u + v) (hb : 2 * b + v = 3 * u)
    (hx : 3 * x = 2 * a + w) (hz : 3 * z + 2 * w = 5 * a) :
    6 * (x + z) + 2 * w = 7 * (u + v) ∧
      (5 * u < v + 4 * w ↔ x + b + z < u + v + w) ∧
      (3 * v + 2 * w < u ↔ 3 * x < b) ∧
      (u + v < 2 * w ↔ 2 * x + z < u + v + w) := by
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> omega

private theorem uv_coordinate_sum {x y a b : ℕ}
    (hx : 2 * a = x + y) (hy : 2 * b + y = 3 * x) : a + b = 2 * x := by omega

set_option maxHeartbeats 600000 in
/-- Take the first two coordinate change, then the first-third change.
When neither regret drops, a third first-two change covers two additional height regions. -/
private theorem uv_uw_descent {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 9) (huv : u % 4 = v % 4) (hbound : v ≤ 3 * u)
    (hmod : (u + w) % 3 = 1)
    (htest : 5 * (u + v) < 4 * w ∨ (u + v) % 8 ≠ (2 * w) % 8 ∨
      (7 * (u + v)) % 18 = (2 * w) % 18 ∨ 5 * u < v + 4 * w ∨
      3 * v + 2 * w < u ∨ u + v < 2 * w) :
    let rank := fun x y z : ℕ =>
      let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
      let b := if odd ∧ y % 6 = 1 then 0 else 1
      let c := if odd ∧ z % 10 = 1 then 0 else 1
      let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
        (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
      s * (3 * (120 * n + 23) + 1) + x + y + z
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w := by
  have hne : (u + w) % 3 ≠ 0 := by simp [hmod]
  obtain ⟨a, b, hq, hg, ha, hb, hao, hbo⟩ :=
    ElementaryChambers.uv_positive hn hp hu huv hbound
  obtain ⟨halign, hab, hb5⟩ := uv_residues ha hb hv huv hmod hbo
  by_cases hlarge : 5 * a < 2 * w
  · obtain ⟨x, z, hq2, hg2, hx, hz⟩ := uw_negative hq hg hao hw halign hlarge
    exact ⟨x, b, z, hq2, hg2,
      drop_repair hq2 hu hv hw huv hne hx hbo (odd_of_ten (Or.inl hz)) (Or.inr hz)⟩
  have hsmall : 2 * w ≤ 5 * a := Nat.le_of_not_lt hlarge
  obtain ⟨x, z, hq2, hg2, hx, hz, hxo, hz9⟩ :=
    ElementaryChambers.uw_positive hq hg hao hw halign hsmall
  have hzo := odd_of_ten (Or.inr hz9)
  have hdrop (h : x % 4 ≠ b % 4 ∨ (x + z) % 3 = 0 ∨ x + b + z < u + v + w) :=
    drop_regret_or_height hq2 hu hv hw huv hne hxo hbo hzo h
  by_cases hd : x % 4 ≠ b % 4
  · exact ⟨x, b, z, hq2, hg2, hdrop (Or.inl hd)⟩
  have hx4 : x % 4 = b % 4 := Classical.byContradiction hd
  obtain ⟨hs, hheight, hboundary, hthirdHeight⟩ := uv_uw_heights ha hb hx hz
  rcases htest with h | h | h | h | hthird
  · exact False.elim (uv_uw_outside ha hsmall h)
  · have heq := uw_after_uv_mod_eight hx (hx4.trans hab.symm)
    exact False.elim (h (by simpa only [ha] using heq))
  · rw [← hs] at h
    have hsum : (x + z) % 3 = 0 := sum_mod_three h
    exact ⟨x, b, z, hq2, hg2, hdrop (Or.inr (Or.inl hsum))⟩
  · exact ⟨x, b, z, hq2, hg2, hdrop (Or.inr (Or.inr (hheight.mp h)))⟩
  · by_cases hbnd : 3 * x < b
    · obtain ⟨x3, y3, hq3, hg3, hxo3, hy6⟩ := uv_negative hq2 hg2 hxo hb5 hx4 hbnd
      exact ⟨x3, y3, z, hq3, hg3,
        drop_repair hq3 hu hv hw huv hne hxo3 (odd_of_six hy6) hzo (Or.inl hy6)⟩
    · have hsmall' : b ≤ 3 * x := Nat.le_of_not_lt hbnd
      obtain ⟨x3, y3, hq3, hg3, hx3, hy3, hxo3, hyo3⟩ :=
        ElementaryChambers.uv_positive hq2 hg2 hxo hx4 hsmall'
      have htest' : u + v < 2 * w := hthird.resolve_left (fun h => hbnd (hboundary.mp h))
      have hshort : x3 + y3 + z < u + v + w := by
        rw [uv_coordinate_sum hx3 hy3]
        exact hthirdHeight.mp htest'
      exact ⟨x3, y3, z, hq3, hg3,
        drop_regret_or_height hq3 hu hv hw huv hne hxo3 hyo3 hzo
          (Or.inr (Or.inr hshort))⟩

/-- The first-two change aligns the last two coordinates modulo eight. -/
private theorem uv_vw_descent {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 9) (huv : u % 4 = v % 4) (huw : (u + w) % 3 ≠ 0)
    (hbound : v < u ∧ 2 * w < 5 * u)
    (hmod : (3 * u) % 16 = (v + 2 * w) % 16)
    (htest : (u + w) % 3 = 2 ∨ (3 * u) % 32 ≠ (v + 2 * w) % 32 ∨
      7 * u < 5 * v + 2 * w) :
    let rank := fun x y z : ℕ =>
      let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
      let b := if odd ∧ y % 6 = 1 then 0 else 1
      let c := if odd ∧ z % 10 = 1 then 0 else 1
      let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
        (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
      s * (3 * (120 * n + 23) + 1) + x + y + z
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w := by
  obtain ⟨a, b, hq, hg, ha, hb, hao, hbo⟩ :=
    ElementaryChambers.uv_positive hn hp hu huv (by omega)
  have h8 : b % 8 = w % 8 := by omega
  have hwbound : w ≤ 5 * b := by omega
  obtain ⟨y, z, hq2, hg2, hy, hz, hyo, hzo⟩ := vw_positive hq hg hbo h8 hwbound
  refine ⟨a, y, z, hq2, hg2, drop_regret_or_height hq2 hu hv hw huv huw hao hyo hzo ?_⟩
  rcases htest with h | h | h
  · have hsum : 8 * (a + z) + v + 2 * w = 19 * u := by omega
    exact Or.inr (Or.inl (by omega))
  · left
    have hab : a % 4 = b % 4 := by omega
    intro heq
    have hby : b % 4 = y % 4 := hab.symm.trans heq
    rw [← hb] at h
    omega
  · exact Or.inr (Or.inr (by omega))


/-- Apply the positive change in the first two coordinates before the
signed denominator-eight repair. -/
private theorem uv_then_eighth {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 9) (halign : u % 4 = v % 4) (hbound : v ≤ 3 * u)
    (htest : (3 * u) % 32 = (v + 6 * w) % 32 ∨ (3 * u + 6 * w) % 32 = v % 32) :
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧
      x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧ (y % 6 = 1 ∨ z % 10 = 1) := by
  obtain ⟨a, b, hq, hg, _, hb, hao, hbo⟩ :=
    ElementaryChambers.uv_positive hn hp hu halign hbound
  have hb5 : b % 6 = 5 := by omega
  have h8 : b % 16 = (3 * w) % 16 ∨ (b + 3 * w) % 16 = 0 := by
    rcases htest with hpos | hneg
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact EighthChambers.repair8 hq hg hao hb5 hw h8

/-- The positive first-third change preserves the bad third residue.
The opposite-sign denominator-eight move can then repair it. -/
private theorem uw_then_eighth {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 9) (halign : u % 3 = w % 3) (hbound : 2 * w ≤ 5 * u)
    (htest : (v + 5 * u) % 16 = (2 * w) % 16) :
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧
      x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧ (y % 6 = 1 ∨ z % 10 = 1) := by
  obtain ⟨a, c, hq, hg, _, hc, hao, hc9⟩ :=
    ElementaryChambers.uw_positive hn hp hu hw halign hbound
  have h8 : (v + 3 * c) % 16 = 0 := by omega
  exact EighthChambers.repair8 hq hg hao hv hc9 (Or.inr h8)


/-- Aligned residues, for which the parent provides the stronger height and congruence restrictions. -/
def H1 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
    let b := if odd ∧ y % 6 = 1 then 0 else 1
    let c := if odd ∧ z % 10 = 1 then 0 else 1
    let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
      (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
    s * (3 * (120 * n + 23) + 1) + x + y + z
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 → u.gcd (v.gcd w) = 1 →
  u % 2 = 1 → w % 10 = 9 → v % 6 = 5 → u % 4 = v % 4 → (u + w) % 3 ≠ 0 →
  v % 8 ≠ w % 8 → v % 16 ≠ (3 * w) % 16 → (v + 3 * w) % 16 ≠ 0 →
  (v + w) % 8 ≠ 0 → (u + v + 2 * w) % 3 ≠ 0 → (3 * u + 2 * w) % 16 ≠ v % 16 →
  (∀ U W t : ℤ, U.natAbs = u → W.natAbs = w → 23 * t = 15 * U + 5 * (v : ℤ) + 3 * W →
    ¬ ((23 : ℤ) ∣ U - 2 * t ∧ (23 : ℤ) ∣ (v : ℤ) - 2 * t ∧ (23 : ℤ) ∣ W - 2 * t) →
    rank u v w ≤ rank (U - 2 * t).natAbs ((v : ℤ) - 2 * t).natAbs (W - 2 * t).natAbs) →
  (v < u ∧ 2 * w < 5 * u ∧ 5 * v < w) →
  ((u + 4 * v) % 7 = 0 → w % 7 = 0 ∧ (u + 4 * v) % 49 = 0) →
  ((2 * u + 3 * w) % 7 = 0 → v % 7 = 0 ∧ (2 * u + 3 * w) % 49 = 0) →
  ((11 * u - 4 * v) % 13 = 0 → w % 13 = 0 ∧ (11 * u - 4 * v) % 169 = 0) →
  ((7 * v + 12 * w) % 17 = 0 → u % 17 = 0 ∧ (7 * v + 12 * w) % 289 = 0) →
  ((u + w) % 3 = 1 → 4 * w ≤ 5 * (u + v) ∧ (u + v) % 8 = (2 * w) % 8 ∧
    (7 * (u + v)) % 18 ≠ (2 * w) % 18 ∧ v + 4 * w ≤ 5 * u ∧ u ≤ 3 * v + 2 * w ∧ 2 * w ≤ u + v) →
  ((3 * u) % 16 = (v + 2 * w) % 16 →
    (u + w) % 3 ≠ 2 ∧ (3 * u) % 32 = (v + 2 * w) % 32 ∧ 5 * v + 2 * w ≤ 7 * u) →
  (3 * u) % 32 ≠ (v + 6 * w) % 32 → (3 * u + 6 * w) % 32 ≠ v % 32 →
  (u % 3 = w % 3 → (v + 5 * u) % 16 ≠ (2 * w) % 16) →
  u % 3 = w % 3 → w ≤ u → w % 4 = v % 4 → (7 * u) % 9 ≠ w % 9 →
  (3 * v + 5 * u) % 24 ≠ (2 * w) % 24 →
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w

/-- The residual case with the first coordinate divisible by three. -/
def H2 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
    let b := if odd ∧ y % 6 = 1 then 0 else 1
    let c := if odd ∧ z % 10 = 1 then 0 else 1
    let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
      (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
    s * (3 * (120 * n + 23) + 1) + x + y + z
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 → u.gcd (v.gcd w) = 1 →
  u % 2 = 1 → w % 10 = 9 → v % 6 = 5 → u % 4 = v % 4 → (u + w) % 3 ≠ 0 →
  v % 8 ≠ w % 8 → v % 16 ≠ (3 * w) % 16 → (v + 3 * w) % 16 ≠ 0 →
  (v + w) % 8 ≠ 0 → (u + v + 2 * w) % 3 ≠ 0 → (3 * u + 2 * w) % 16 ≠ v % 16 →
  (∀ U W t : ℤ, U.natAbs = u → W.natAbs = w → 23 * t = 15 * U + 5 * (v : ℤ) + 3 * W →
    ¬ ((23 : ℤ) ∣ U - 2 * t ∧ (23 : ℤ) ∣ (v : ℤ) - 2 * t ∧ (23 : ℤ) ∣ W - 2 * t) →
    rank u v w ≤ rank (U - 2 * t).natAbs ((v : ℤ) - 2 * t).natAbs (W - 2 * t).natAbs) →
  (v < u ∧ 2 * w < 5 * u ∧ 5 * v < w) →
  ((u + 4 * v) % 7 = 0 → w % 7 = 0 ∧ (u + 4 * v) % 49 = 0) →
  ((2 * u + 3 * w) % 7 = 0 → v % 7 = 0 ∧ (2 * u + 3 * w) % 49 = 0) →
  ((11 * u - 4 * v) % 13 = 0 → w % 13 = 0 ∧ (11 * u - 4 * v) % 169 = 0) →
  ((7 * v + 12 * w) % 17 = 0 → u % 17 = 0 ∧ (7 * v + 12 * w) % 289 = 0) →
  ((u + w) % 3 = 1 → 4 * w ≤ 5 * (u + v) ∧ (u + v) % 8 = (2 * w) % 8 ∧
    (7 * (u + v)) % 18 ≠ (2 * w) % 18 ∧ v + 4 * w ≤ 5 * u ∧ u ≤ 3 * v + 2 * w ∧ 2 * w ≤ u + v) →
  ((3 * u) % 16 = (v + 2 * w) % 16 →
    (u + w) % 3 ≠ 2 ∧ (3 * u) % 32 = (v + 2 * w) % 32 ∧ 5 * v + 2 * w ≤ 7 * u) →
  (3 * u) % 32 ≠ (v + 6 * w) % 32 → (3 * u + 6 * w) % 32 ≠ v % 32 →
  (u % 3 = w % 3 → (v + 5 * u) % 16 ≠ (2 * w) % 16) →
  u % 3 = 0 → w % 3 = 1 →
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w

/-- The residual case with the third coordinate divisible by three. -/
def H3 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
    let b := if odd ∧ y % 6 = 1 then 0 else 1
    let c := if odd ∧ z % 10 = 1 then 0 else 1
    let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
      (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
    s * (3 * (120 * n + 23) + 1) + x + y + z
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 → u.gcd (v.gcd w) = 1 →
  u % 2 = 1 → w % 10 = 9 → v % 6 = 5 → u % 4 = v % 4 → (u + w) % 3 ≠ 0 →
  v % 8 ≠ w % 8 → v % 16 ≠ (3 * w) % 16 → (v + 3 * w) % 16 ≠ 0 →
  (v + w) % 8 ≠ 0 → (u + v + 2 * w) % 3 ≠ 0 → (3 * u + 2 * w) % 16 ≠ v % 16 →
  (∀ U W t : ℤ, U.natAbs = u → W.natAbs = w → 23 * t = 15 * U + 5 * (v : ℤ) + 3 * W →
    ¬ ((23 : ℤ) ∣ U - 2 * t ∧ (23 : ℤ) ∣ (v : ℤ) - 2 * t ∧ (23 : ℤ) ∣ W - 2 * t) →
    rank u v w ≤ rank (U - 2 * t).natAbs ((v : ℤ) - 2 * t).natAbs (W - 2 * t).natAbs) →
  (v < u ∧ 2 * w < 5 * u ∧ 5 * v < w) →
  ((u + 4 * v) % 7 = 0 → w % 7 = 0 ∧ (u + 4 * v) % 49 = 0) →
  ((2 * u + 3 * w) % 7 = 0 → v % 7 = 0 ∧ (2 * u + 3 * w) % 49 = 0) →
  ((11 * u - 4 * v) % 13 = 0 → w % 13 = 0 ∧ (11 * u - 4 * v) % 169 = 0) →
  ((7 * v + 12 * w) % 17 = 0 → u % 17 = 0 ∧ (7 * v + 12 * w) % 289 = 0) →
  ((u + w) % 3 = 1 → 4 * w ≤ 5 * (u + v) ∧ (u + v) % 8 = (2 * w) % 8 ∧
    (7 * (u + v)) % 18 ≠ (2 * w) % 18 ∧ v + 4 * w ≤ 5 * u ∧ u ≤ 3 * v + 2 * w ∧ 2 * w ≤ u + v) →
  ((3 * u) % 16 = (v + 2 * w) % 16 →
    (u + w) % 3 ≠ 2 ∧ (3 * u) % 32 = (v + 2 * w) % 32 ∧ 5 * v + 2 * w ≤ 7 * u) →
  (3 * u) % 32 ≠ (v + 6 * w) % 32 → (3 * u + 6 * w) % 32 ≠ v % 32 →
  (u % 3 = w % 3 → (v + 5 * u) % 16 ≠ (2 * w) % 16) →
  u % 3 = 2 → w % 3 = 0 →
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w

theorem main : H1 → H2 → H3 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n u v w
  try dsimp only
  intro hn hp hu hw hv huv huw h8 h16 hplus16 hplus8 _hvu hsum hmix halign hreflect hcone
  have hvOdd : v % 2 = 1 := by omega
  have hwOdd : w % 2 = 1 := by omega
  by_cases huv7 : (u + 4 * v) % 7 = 0 ∧ (w % 7 ≠ 0 ∨ (u + 4 * v) % 49 ≠ 0)
  · obtain ⟨x, y, hq, hg, hx, hy⟩ := uv_seven hn hp hu hv hcone.1 huv7.1 huv7.2
    exact ⟨x, y, w, hq, hg, drop_repair hq hu hv hw huv huw hx (by omega) hwOdd (Or.inl hy)⟩
  by_cases huw7 : (2 * u + 3 * w) % 7 = 0 ∧ (v % 7 ≠ 0 ∨ (2 * u + 3 * w) % 49 ≠ 0)
  · obtain ⟨x, z, hq, hg, hx, hz⟩ := uw_seven hn hp hu hw hcone.2.1 huw7.1 huw7.2
    exact ⟨x, v, z, hq, hg, drop_repair hq hu hv hw huv huw hx hvOdd (by omega) (Or.inr hz)⟩
  by_cases huv13 : (11 * u - 4 * v) % 13 = 0 ∧ (w % 13 ≠ 0 ∨ (11 * u - 4 * v) % 169 ≠ 0)
  · obtain ⟨x, y, hq, hg, hx, hy⟩ := uv_thirteen hn hp hu hv hcone.1 huv13.1 huv13.2
    exact ⟨x, y, w, hq, hg, drop_repair hq hu hv hw huv huw hx (by omega) hwOdd (Or.inl hy)⟩
  by_cases hvw17 : (7 * v + 12 * w) % 17 = 0 ∧ (u % 17 ≠ 0 ∨ (7 * v + 12 * w) % 289 ≠ 0)
  · obtain ⟨y, z, hq, hg, hy, hz⟩ := vw_seventeen hn hp hv hw hcone.2.2 hvw17.1 hvw17.2
    exact ⟨u, y, z, hq, hg, drop_repair hq hu hv hw huv huw hu (by omega) hz (Or.inl hy)⟩
  by_cases hcompUw : (u + w) % 3 = 1 ∧ (5 * (u + v) < 4 * w ∨ (u + v) % 8 ≠ (2 * w) % 8 ∨
      (7 * (u + v)) % 18 = (2 * w) % 18 ∨ 5 * u < v + 4 * w ∨
      3 * v + 2 * w < u ∨ u + v < 2 * w)
  · exact uv_uw_descent hn hp hu hv hw huv (by have := hcone.1; omega) hcompUw.1 hcompUw.2
  by_cases hcompVw : (3 * u) % 16 = (v + 2 * w) % 16 ∧
      ((u + w) % 3 = 2 ∨ (3 * u) % 32 ≠ (v + 2 * w) % 32 ∨ 7 * u < 5 * v + 2 * w)
  · exact uv_vw_descent hn hp hu hv hw huv huw ⟨hcone.1, hcone.2.1⟩ hcompVw.1 hcompVw.2
  by_cases hcompEight : (3 * u) % 32 = (v + 6 * w) % 32 ∨ (3 * u + 6 * w) % 32 = v % 32
  · obtain ⟨x, y, z, hq, hg, hx, hy, hz, hrep⟩ :=
      uv_then_eighth hn hp hu hv hw huv (by have := hcone.1; omega) hcompEight
    exact ⟨x, y, z, hq, hg, drop_repair hq hu hv hw huv huw hx hy hz hrep⟩
  by_cases huwEight : u % 3 = w % 3 ∧ (v + 5 * u) % 16 = (2 * w) % 16
  · obtain ⟨x, y, z, hq, hg, hx, hy, hz, hrep⟩ :=
      uw_then_eighth hn hp hu hv hw huwEight.1 (Nat.le_of_lt hcone.2.1) huwEight.2
    exact ⟨x, y, z, hq, hg, drop_repair hq hu hv hw huv huw hx hy hz hrep⟩
  have rUw (hs : (u + w) % 3 = 1) : 4 * w ≤ 5 * (u + v) ∧ (u + v) % 8 = (2 * w) % 8 ∧
      (7 * (u + v)) % 18 ≠ (2 * w) % 18 ∧ v + 4 * w ≤ 5 * u ∧
      u ≤ 3 * v + 2 * w ∧ 2 * w ≤ u + v := by
    have hno : ¬ (5 * (u + v) < 4 * w ∨ (u + v) % 8 ≠ (2 * w) % 8 ∨
        (7 * (u + v)) % 18 = (2 * w) % 18 ∨ 5 * u < v + 4 * w ∨
        3 * v + 2 * w < u ∨ u + v < 2 * w) := fun h => hcompUw ⟨hs, h⟩
    push Not at hno
    exact hno
  have rVw (he : (3 * u) % 16 = (v + 2 * w) % 16) :
      (u + w) % 3 ≠ 2 ∧ (3 * u) % 32 = (v + 2 * w) % 32 ∧ 5 * v + 2 * w ≤ 7 * u := by
    have hno : ¬ ((u + w) % 3 = 2 ∨ (3 * u) % 32 ≠ (v + 2 * w) % 32 ∨
        7 * u < 5 * v + 2 * w) := fun h => hcompVw ⟨he, h⟩
    push Not at hno
    exact hno
  have rEightPos : (3 * u) % 32 ≠ (v + 6 * w) % 32 := fun h => hcompEight (Or.inl h)
  have rEightNeg : (3 * u + 6 * w) % 32 ≠ v % 32 := fun h => hcompEight (Or.inr h)
  have rUwEight (he : u % 3 = w % 3) : (v + 5 * u) % 16 ≠ (2 * w) % 16 :=
    fun h => huwEight ⟨he, h⟩
  have h8ne : v % 8 ≠ w % 8 := fun heq => (Nat.not_lt_of_ge (h8 heq)) hcone.2.2
  have r7u := @uncovered (u + 4 * v) w 7 huv7
  have r7w := @uncovered (2 * u + 3 * w) v 7 huw7
  have r13 := @uncovered (11 * u - 4 * v) w 13 huv13
  have r17 := @uncovered (7 * v + 12 * w) u 17 hvw17
  by_cases heq : u % 3 = w % 3
  · obtain ⟨hwle, hw4, hw9, hw24⟩ := halign heq
    exact h1 n u v w hn hp hu hw hv huv huw h8ne h16 hplus16 hplus8 hsum hmix hreflect hcone
      r7u r7w r13 r17 rUw rVw rEightPos rEightNeg rUwEight heq hwle hw4 hw9 hw24
  · rcases unaligned_residues hv huw hsum heq with ⟨hu0, hw1⟩ | ⟨hu2, hw0⟩
    · exact h2 n u v w hn hp hu hw hv huv huw h8ne h16 hplus16 hplus8 hsum hmix hreflect hcone
        r7u r7w r13 r17 rUw rVw rEightPos rEightNeg rUwEight hu0 hw1
    · exact h3 n u v w hn hp hu hw hv huv huw h8ne h16 hplus16 hplus8 hsum hmix hreflect hcone
        r7u r7w r13 r17 rUw rVw rEightPos rEightNeg rUwEight hu2 hw0

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
