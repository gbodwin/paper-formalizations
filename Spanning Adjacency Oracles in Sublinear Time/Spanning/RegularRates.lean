import Spanning.GrowthPrices
import Spanning.RootRun

namespace Spanning.Price
open Scales Regular

def factor3 (c n : ℕ) := c^2+(c*c+426*c*(c+1))*Nat.clog 2 n

def factor5 (c n : ℕ) := c^2+(c+1)*(426*c*Nat.clog 2 n)^2

def workFactor (c n : ℕ) := 2 + 2 * overhead c (Nat.clog 2 n)

def edgeFactor (m : Mode) (c n : ℕ) :=
  match m with
  | .three => factor3 c n
  | .five => factor5 c n

def rootFactor (m : Mode) (c n : ℕ) :=
  match m with
  | .three => factor3 c n
  | .five => 1+c*factor5 c n

theorem rates_poly (m : Mode) (c : ℕ) :
    Poly (workFactor c) ∧ Poly (edgeFactor m c) ∧ Poly (rootFactor m c) ∧
      Poly (fun n => 15*height n+24) := by
  have a : Poly (factor3 c) := (constant (c^2)).add
    ((constant (c*c+426*c*(c+1))).mul logarithm)
  have b : Poly (factor5 c) := (constant (c^2)).add
    ((constant (c+1)).mul (((constant (426*c)).mul logarithm).power 2))
  refine ⟨(constant 2).add ((constant 2).mul (regular_poly c)),?_,?_,
    ((constant 15).mul height_poly).add (constant 24)⟩
  · cases m
    · exact a
    · exact b
  · cases m
    · exact a
    · exact (constant 1).add ((constant c).mul b)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {C r : K}

theorem mult_bound (n : ℕ) (cp : 1 ≤ C) :
    mult3 n C ≤ (factor3 ⌈C⌉₊ n:K) ∧ mult5 n C ≤ (factor5 ⌈C⌉₊ n:K) := by
  have z := pow_le_pow_left₀ (zero_le_one.trans cp) (Nat.le_ceil C) 2
  unfold mult3 mult5 factor3 factor5
  push_cast
  exact ⟨add_le_add z le_rfl,add_le_add z le_rfl⟩

theorem regular_fee (hn : 1 < n) (C : K) (rp : 1 ≤ r) :
    cap n C r + 1 ≤ (workFactor ⌈C⌉₊ n:K) * (n*r) := by
  have h := one_le_mul_of_one_le_of_one_le
    (show (1:K) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) rp
  unfold cap workFactor
  push_cast
  linarith

end Spanning.Price
