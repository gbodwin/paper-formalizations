import Spanning.KPay

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R f : ℕ} {I : Input n} {a : Frame n L} {o : Order n}
  {z : RunState (Vertex n)} {M : Machine n}

theorem one_step (h : Limits n L R) (yes : a.b < L) (eq : a.b = z.b)
    (v : Built I o a.b (f+1) a.cells a.heap M z.cur)
    (Q j k : ℕ) (e : Option (Edge n))
    (ok : ∀ x, e = some x → x ∈ successes I.graph z.cur z.b) :
    7*L+21 + lengthAt Q j a.b * sampleFee n L k + (commitStage I o a e).steps +
      balance L Q j k f (State.take z e) ≤ balance L Q j k (f+1) z := by
  have fee := price_split n L Q j k a.b
  have stage : z.b < L := eq ▸ yes
  cases e with
  | none =>
    have t := new_index h yes v
    have c := Nat.mul_le_mul_right (unitFee n L Q j k) (charge_advance stage (short h))
    rw [Nat.add_mul,← eq] at c
    have d : (L-z.b)*resetFee n L =
        (L-(z.b+1))*resetFee n L + resetFee n L := by
      rw [show L-z.b = (L-(z.b+1))+1 by omega,Nat.succ_mul]
    simp only [balance,State.take,show (advance z).b = z.b+1 from rfl,Nat.succ_mul f,d]
    omega
  | some x =>
    have u := ok x rfl
    have c := Nat.mul_le_mul_right (unitFee n L Q j k) (charge_change (L := L) u)
    rw [Nat.add_mul,← eq] at c
    rw [← eq] at u
    have t : (commitStage I o a (some x)).steps ≤ 2^a.b*Single.scale n L :=
      (Single.per_step h o a.cells v.safe yes v.model v.valid u).2.2.2
    simp only [balance,State.take,show (State.change z x).b = z.b from rfl,Nat.succ_mul f]
    omega

end Spanning.CertRead
