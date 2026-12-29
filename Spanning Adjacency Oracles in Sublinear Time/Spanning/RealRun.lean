import Spanning.SizeReal
import Spanning.PolyCost

namespace Spanning.Price
open Regular Prepare Finset Shuffle
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {I : Input n} {D C r : K}

abbrev Seed (n : ℕ) (C r : K) := Coins n ⌈C⌉₊ ⌈r⌉₊

/-- The cutoff bit and the three rounded parameters can be supplied
before the graph is read. One comparison branches on the bit. -/
noncomputable def runReal (m : Mode) (p : Parameters I.graph D C r) (x : Seed n C r) :
    Memory.CPU.Task (Regular.Query n) :=
  if cutoff m n D then ⟨none,1⟩ else
    let a := run I m (margins p).2.1 ⌈C⌉₊ ⌈r⌉₊ x
    ⟨a.val,a.steps+1⟩

def cap (n : ℕ) (C r : K) := 1+(n:K)*r*2*(overhead ⌈C⌉₊ (Nat.clog 2 n):K)

def Successful (I : Input n) (m : Mode) (D C r : K) (q : Memory.CPU.Task (Regular.Query n)) :=
  (q.steps:K) ≤ cap n C r ∧ ∃ H, Decodes m I q.val H ∧ Sized I.graph m D C r H

theorem cap_one (n : ℕ) (C : K) (p : 1 ≤ r) : 1 ≤ cap n C r := by
  unfold cap
  have h := zero_lt_one.trans_le p
  exact le_add_of_nonneg_right (by positivity)

theorem cap_ok (hn : 1 < n) (C : K) (p : 1 ≤ r) :
    ((total n ⌈C⌉₊ ⌈r⌉₊:ℕ):K)+1 ≤ cap n C r := by
  have a := (Nat.cast_le (α := K)).mpr (polynomial (Nat.zero_lt_of_lt hn)
    (Nat.ceil_pos.mpr (zero_lt_one.trans_le p)) ⌈C⌉₊)
  rw [add_comm,cap]
  apply add_le_add le_rfl
  rw [Nat.cast_mul,Nat.cast_mul] at a
  apply a.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have q := Nat.ceil_lt_add_one (zero_le_one.trans p)
  linarith

theorem run_success (hn : 1 < n) (m : Mode) (p : Parameters I.graph D C r) (x : Seed n C r)
    (pass : Success I m ⌈D⌉₊ ⌈C⌉₊ ⌈r⌉₊ (run I m (margins p).2.1 ⌈C⌉₊ ⌈r⌉₊ x)) :
    Successful I m D C r (runReal m p x) := by
  rw [runReal]
  split
  · exact ⟨by simpa using cap_one n C p.rp,I.graph,direct m I,low_size p (by assumption)⟩
  · obtain ⟨t,H,h,q⟩ := pass
    refine ⟨?_,H,h,rounded p q⟩
    simp only [Nat.cast_add,Nat.cast_one]
    exact le_trans (add_le_add ((Nat.cast_le (α := K)).mpr t) le_rfl) (cap_ok hn C p.rp)

end Spanning.Price
