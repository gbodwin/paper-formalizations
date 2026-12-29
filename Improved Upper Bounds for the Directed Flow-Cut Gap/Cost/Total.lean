import Cost.Batch
namespace Directed.Serial
open Maker Adaptive Difference Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {m : ℕ} {L : ℝ}

def tapeBound (n C : ℕ) :=
  3*(((n+1)*(C+1))*(n^2*(n^2+(2*n+3)))+(n+1)*(C+1))
def polynomial (n C : ℕ) := (n+1)*(C+1)*(n^2*stageFee n)+rate n*tapeBound n C

theorem limits {n : ℕ} (hn : 0 < n) (C : ℕ) :
    lengthBound n C ≤ tapeBound n C ∧ bill n C (lengthBound n C) ≤ polynomial n C := by
  have l : n.log2 ≤ n := ((Nat.log2_lt hn.ne').mpr Nat.lt_two_pow_self).le
  have a : lengthBound n C ≤ tapeBound n C := by
    unfold lengthBound limitBits Fair.height Fair.budget rounds tapeBound
    gcongr
  refine ⟨a,?_⟩
  unfold bill polynomial rounds
  gcongr

theorem certified (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : L ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (C : ℕ) :
    let n := Fintype.card V
    let z := out G ⌈L⌉₊ C
    let b := lengthBound n C
    b ≤ tapeBound n C ∧
    (∀ t, (z t).1 = deliver G ⌈L⌉₊ C t ∧ Program.Transversal G L (z t).1 ∧
      (t.length = b → (z t).2 ≤ polynomial n C)) ∧
    Fair.Code.fair b (fun t => if tooLarge n m L (z t).1 then 1 else 0) ≤ 1/(n:ℝ)^C := by
  intro n z b
  obtain ⟨u,v⟩ := measured G hn hl hu he C
  obtain ⟨k,q⟩ := limits (show 0 < n by unfold n; omega) C
  have same := agree G (Nat.ceil_pos.mpr (zero_lt_one.trans_le hl)) (Nat.ceil_le.mpr hu) C
  refine ⟨k,fun t => ⟨(same t).1,(u t).1,fun h => ?_⟩,v⟩
  apply (u t).2.trans
  rw [h]
  exact q
end Directed.Serial
