import Spanning.KFair
import Spanning.KError

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R f m : ℕ} {A : Type} {I : Input n} {a : Frame n L} {o : Order n}
  {z : RunState (Vertex n)} {M : Machine n}

def resetFee (n L : ℕ) := 2*n*(12*L+19)+12
def sampleFee (n L k : ℕ) := drawCost L + scanPrice n k
def unitFee (n L Q j k : ℕ) := Single.scale n L + (3*Q*j)*sampleFee n L k
def balance (L Q j k f : ℕ) (z : RunState (Vertex n)) :=
  6 + f*(7*L+21) + (L-z.b)*resetFee n L + credits L z*unitFee n L Q j k

theorem new_index (h : Limits n L R) (yes : a.b < L)
    (v : Built I o a.b (f+1) a.cells a.heap M z.cur) :
    (commitStage I o a none).steps ≤ resetFee n L := by
  have tag : Tags L (ready o a) := fun x => ((fields v.safe (space h)).2.2.2 x).2
  have c := Single.build_time h o (ready o a) tag I yes
  simp only [commitStage,changeCells,incr_eq (space h) yes,resetFee]
  unfold ready at c
  simp only [Nat.succ_eq_add_one] at c
  omega

theorem price_split (n L Q j k b : ℕ) :
    lengthAt Q j b * sampleFee n L k + 2^b*Single.scale n L ≤
      2^b*unitFee n L Q j k := by
  rw [unitFee,Nat.mul_add,Nat.add_comm,← Nat.mul_assoc (2^b) (3*Q*j)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (charge_length Q j b))

end Spanning.CertRead
