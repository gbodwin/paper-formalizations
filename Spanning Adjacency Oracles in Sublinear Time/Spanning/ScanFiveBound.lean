import Spanning.ScanRounding

namespace Spanning.Scan
open Finset Color Multi
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {n : ℕ} {G H : Graph (Vertex n)} {hn : 2 ≤ n} {r : K}

theorem degree_five (rp : 0 < r) (h : property G hn .five ⌈r⌉₊ H) :
    let L := (Nat.clog 2 n : K)
    let δ := (delta G hn (base .five n) : K)
    Spanner G H 5 ∧ (H.card : K) ≤ 4*(n:K)^2/δ^2+
      (L+1)*(n+4000000*(n:K)^2*L^2/δ^2 + 2000000*(n:K)^2*L^2/(r*δ)) := by
  intro L δ
  have dp : 0 < δ := Nat.cast_pos.mpr (delta_range G hn .five).1
  have lp : 1 ≤ L := by
    have t : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
    dsimp [L]
    exact_mod_cast t
  have b := (Nat.cast_le (α := K)).mpr h.2
  simp only [totalBudget,budget,power] at b
  push_cast at b
  change (⌈r⌉₊:K)*δ^2*H.card ≤ 4*⌈r⌉₊*(n:K)^2+(L+1)*
    (⌈r⌉₊*δ^2*n+400*(n:K)^2*(100*L)^2*⌈r⌉₊+200*(n:K)^2*(100*L)^2*δ) at b
  refine ⟨h.1,?_⟩
  have g : δ^2*(H.card : K) ≤
      4*(n:K)^2+(L+1)*(δ^2*n+4000000*(n:K)^2*L^2) + ((L+1)*2000000*(n:K)^2*L^2*δ)/r := by
    apply rescale rp (Nat.le_ceil r) (by positivity)
    linarith
  apply le_of_mul_le_mul_left _ (pow_pos dp 2)
  apply g.trans
  exact le_of_eq (by field_simp; ring)

end Spanning.Scan
