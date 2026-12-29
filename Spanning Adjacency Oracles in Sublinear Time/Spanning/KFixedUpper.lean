import Spanning.KExecuteLaw
import Spanning.RealWhp

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds State Finset
variable {n L R k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def Returned (I : Input n) (ε : K) (k : ℕ) (z : Option (List (RAM.Local n))) :=
  ∃ ds, z = some ds ∧ Good I ε k ds

open Classical in
theorem fixed_upper (I : Input n) (hn : 2 ≤ n) (kp : 1 ≤ k) (ks : k ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let p := construct I (Random.Port.canonical hn) L R (L*99) k 0 []
    let t := k*cap n L R (L*99) k + 4
    let T := BlockTape L (t/coinCost L)
    (t:K) ≤ 40000000000*n*(k:K)^3*(L:K)^6/ε ∧
    chargeBits L t ≤ t ∧ Fintype.card T = 2^chargeBits L t ∧
    (∀ z : T, (p.execute z).steps ≤ t) ∧
    n^81*(univ.filter fun z : T => ¬Returned I ε k (p.execute z).val).card ≤ Fintype.card T := by
  intro L R p t T
  obtain ⟨fast,price,tail⟩ := bounded_upper I hn kp ks ep es
  obtain ⟨b,c⟩ := block_tape_size L t
  refine ⟨price,b,c,spent fast,?_⟩
  let P := fun ds => ¬Good I ε k ds
  refine Price.tail_of_indicator (Nat.pow_pos (by omega : 0 < n)) _
    (fun z => invalid P (p.execute z).val) ?_ ?_
  · intro z
    cases (p.execute z).val with
    | none => simp [Returned,invalid]
    | some ds => by_cases h : Good I ε k ds <;> simp [Returned,invalid,P,h]
  · rw [execute_mean P fast (fits_blocks (Nat.clog_pos (by decide) hn) t),Nat.cast_pow]
    exact tail

end Spanning.CertRead
