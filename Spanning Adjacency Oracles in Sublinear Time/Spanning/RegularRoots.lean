import Spanning.RegularLaw

namespace Spanning.Regular
open Finset Color
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {G : Graph (Vertex n)} {D C r : K}

/-- Includes the edgeless case, where the palette need never be used. -/
structure Band (G : Graph (Vertex n)) (D C : K) : Prop where
  cp : 1 ≤ C
  dp : 0 ≤ D
  lower : ∀ v, D ≤ C*(deg G v : K)
  upper : ∀ v, (deg G v : K) ≤ C*D

noncomputable def options (G : Graph (Vertex n)) (D C r : K) :=
  if r ≤ C*D then runs G ⌈D⌉₊ ⌈C⌉₊ ⌈r⌉₊ else
    ({(fun _ => 0,fun _ => ∅)} : Finset (Choices n))

def mult3 (n : ℕ) (C : K) :=
  let c := (⌈C⌉₊ : K)
  C^2+(c*c+426*c*(c+1))*Nat.clog 2 n

def mult5 (n : ℕ) (C : K) :=
  let c := (⌈C⌉₊ : K)
  C^2+(c+1)*(426*c*Nat.clog 2 n)^2

omit [FloorSemiring K] in
theorem applicable (p : Band G D C) (rp : 1 ≤ r) (le : r ≤ C*D) :
    Parameters G D C r := by
  refine ⟨p.cp,?_,rp,le,p.lower,p.upper⟩
  by_contra! z
  have q := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans p.cp) z
  linarith

omit [FloorSemiring K] in
theorem below (p : Band G D C) (lt : C*D < r) :
    D < r ∧ (G.card : K) ≤ n*r := by
  have a := (le_mul_of_one_le_left p.dp p.cp).trans_lt lt
  refine ⟨a,?_⟩
  apply (Nat.cast_le.mpr (Scan.edges_le G)).trans
  rw [Scan.volume,Nat.cast_sum]
  simpa using (sum_le_sum (s := univ) fun v _ => (p.upper v).trans lt.le)

theorem root_three {z : Choices n} (rp : 1 ≤ r) (sq : r^2 = n)
    (g : guarantee3 G D C r z) : (result3 G D C z).card ≤ mult3 n C*n*r := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le rp)
  apply g.2.trans
  change mult3 n C * (n:K)^2 ≤ _
  exact le_of_eq (by rw [← sq]; ring)

theorem root_five {z : Choices n} (p : Parameters G D C r) (cb : r^3 = n)
    (g : guarantee5 G D C r z) : (result5 G D C z).card ≤ n + C*mult5 n C*n*r := by
  have rp := zero_lt_one.trans_le p.rp
  have dp := p.dp
  have cp := zero_lt_one.trans_le p.cp
  have m : 0 ≤ mult5 n C := by unfold mult5; dsimp only; positivity
  apply le_of_mul_le_mul_left _ (mul_pos dp rp)
  apply g.2.trans
  rw [mul_add]
  apply add_le_add_right
  change mult5 n C * (n:K)^2 ≤ _
  have b := mul_le_mul_of_nonneg_right p.bound
    (show 0 ≤ mult5 n C * n * r^2 by positivity)
  calc
    _ = r * (mult5 n C * n * r^2) := by rw [← cb]; ring
    _ ≤ C*D * (mult5 n C * n * r^2) := b
    _ = _ := by ring

end Spanning.Regular
