import ReachabilityPreservers.ShortDual

namespace ReachabilityPreservers.Short.LP
open Finset
abbrev Col (I J : Type*) := Option (Option ((I ⊕ I) ⊕ (J ⊕ J)))
abbrev Eqn (I J : Type*) := Option (Option (J ⊕ I))
variable {I J : Type*} [Fintype I] [Fintype J] {B : ℕ} {L : LP I J}

def pack {R : Type*} (d v : R) (p n : I → R) (z s : J → R) : Col I J → R
  | none => d
  | some none => v
  | some (some (.inl (.inl i))) => p i
  | some (some (.inl (.inr i))) => n i
  | some (some (.inr (.inl j))) => z j
  | some (some (.inr (.inr j))) => s j

def primal (y : Col I J → ℚ) (i : I) :=
  y (some (some (.inl (.inl i)))) - y (some (some (.inl (.inr i))))
def dual (y : Col I J → ℚ) (j : J) := y (some (some (.inr (.inl j))))
def extra (y : Col I J → ℚ) (j : J) := y (some (some (.inr (.inr j))))

def row (d v : ℤ) (a : I → ℤ) (z s : J → ℤ) := pack d v a (fun i => -a i) z s

theorem calc_row (d v : ℤ) (a : I → ℤ) (z s : J → ℤ) (y : Col I J → ℚ) :
    val (row d v a z s) y = d*y none + v*y (some none) +
      val a (primal y) + val z (dual y) + val s (extra y) := by
  simp only [val,Fintype.sum_option,Fintype.sum_sum_type,row,pack,primal,dual,extra,
    Int.cast_neg,neg_mul,sum_neg_distrib,mul_sub,sum_sub_distrib]
  ring

variable [DecidableEq J]
def system (L : LP I J) : Eqn I J → Col I J → ℤ
  | none => row 0 (-1) L.c 0 0
  | some none => row 0 1 0 L.b 0
  | some (some (.inl j)) => row (L.b j) 0 (L.a j) 0 (fun k => if j=k then -1 else 0)
  | some (some (.inr i)) => row (-L.c i) 0 0 (fun j => L.a j i) 0

def fits (L : LP I J) (B : ℕ) := 1 ≤ B ∧ (∀ j i, (L.a j i).natAbs ≤ B) ∧
  (∀ j, (L.b j).natAbs ≤ B) ∧ ∀ i, (L.c i).natAbs ≤ B

omit [Fintype I] [Fintype J] in
theorem coefficients (f : L.fits B) (j : Eqn I J) (i : Col I J) :
    (L.system j i).natAbs ≤ B := by
  obtain ⟨h,a,b,c⟩ := f
  rcases j with _|(_|(j|i')) <;> rcases i with _|(_|((u|u)|(u|u))) <;>
    simp [system,row,pack,h,a,b,c]
  split <;> simp [h]

theorem identities (y : Col I J → ℚ) (e : y none = 1) :
    (∀ j, val (L.system j) y = 0) ↔
    val L.c (primal y) = y (some none) ∧ val L.b (dual y) + y (some none) = 0 ∧
    (∀ j, L.slack j (primal y) = extra y j) ∧
    (∀ i, val (fun j => L.a j i) (dual y) = L.c i) := by
  have zeroI : val (0 : I → ℤ) (primal y) = 0 := by simp [val]
  have zeroJ : ∀ w : J → ℚ, val 0 w = 0 := fun w => by simp [val]
  have unit (j : J) : val (fun k => if j=k then -1 else 0) (extra y) = -extra y j := by
    simp [val,ite_mul]
  simp only [Option.forall,Sum.forall,system,calc_row,e,zeroI,zeroJ,unit,
    Int.cast_neg,Int.cast_zero,Int.cast_one,mul_one,zero_mul,neg_mul,one_mul,zero_add,add_zero]
  simp only [slack,add_comm]
  grind
end ReachabilityPreservers.Short.LP
