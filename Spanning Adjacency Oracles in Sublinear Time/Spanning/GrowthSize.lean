import Spanning.GrowthTime

namespace Spanning.Stage
open Multi Color Scan GeneralRead Scales
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {d s δ r b : K}

def threeFactor (n : ℕ) := 4+(Nat.clog 2 n+1)*(2001*Nat.clog 2 n)
def fiveFactor (n : ℕ) := 4+(Nat.clog 2 n+1)*(1+4000000*(Nat.clog 2 n)^2)

theorem tradeoff_poly :
    Poly (fun n => 2*multiplier (Nat.clog 2 n)) ∧ Poly threeFactor ∧ Poly fiveFactor := by
  have p := logarithm.add (constant 1)
  exact ⟨(constant 2).mul general_poly,
    (constant 4).add (p.mul ((constant 2001).mul logarithm)),
    (constant 4).add (p.mul ((constant 1).add ((constant 4000000).mul (logarithm.power 2))))⟩

theorem bound_three (n : ℕ) (δ : K) (rp : 1 ≤ r) :
    let L := (Nat.clog 2 n:K)
    4*(n:K)^2/δ+(L+1)*(2001*(n:K)^2*L/δ+1000*(n:K)^2*L/r) ≤
      threeFactor n*((n:K)^2/δ+(n:K)^2/r) := by
  intro L
  let x := (n:K)^2/δ
  let y := (n:K)^2/r
  have yp : 0 ≤ y := div_nonneg (sq_nonneg _) (zero_le_one.trans rp)
  have lp : 0 ≤ L := Nat.cast_nonneg _
  have t : 0 ≤ (4+(L+1)*(1001*L))*y := by positivity
  calc
    _ = (threeFactor n:K)*(x+y)-(4+(L+1)*(1001*L))*y := by
      unfold x y threeFactor L
      push_cast
      ring
    _ ≤ _ := sub_le_self _ t

theorem bound_five (n : ℕ) (dp : 0 < δ) (rp : 1 ≤ r) :
    let L := (Nat.clog 2 n:K)
    4*(n:K)^2/δ^2+
      (L+1)*(n+4000000*(n:K)^2*L^2/δ^2+2000000*(n:K)^2*L^2/(r*δ)) ≤
        fiveFactor n*((n:K)^2/δ^2+(n:K)^2/(r*δ)+n) := by
  intro L
  let x := (n:K)^2/δ^2
  let y := (n:K)^2/(r*δ)
  have xp : 0 ≤ x := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have yp : 0 ≤ y := div_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans rp) dp.le)
  have lp : 0 ≤ L := Nat.cast_nonneg _
  have t : 0 ≤ (L+1)*x+(4+(L+1)*(1+2000000*L^2))*y+(4+(L+1)*(4000000*L^2))*n :=
    by positivity
  calc
    _ = (fiveFactor n:K)*(x+y+n)-
        ((L+1)*x+(4+(L+1)*(1+2000000*L^2))*y+(4+(L+1)*(4000000*L^2))*n) := by
      unfold x y fiveFactor L
      push_cast
      ring
    _ ≤ _ := sub_le_self _ t

end Spanning.Stage
