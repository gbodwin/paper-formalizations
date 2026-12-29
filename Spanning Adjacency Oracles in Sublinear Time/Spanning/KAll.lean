import Spanning.KStable

namespace Spanning.CertRead
open Memory Memory.Bounds Sampling Sampling.Machine State Finset
variable {n L R k d : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def prepare (I : Input n) (hn : 2 ≤ n) (R k : ℕ) (z : BlockTape L d) :
    CPU.Task (List (RAM.Local n)) :=
  let p := construct I (Random.Port.canonical hn) L R (L*99) k 0 []
  let q := p.execute z
  ⟨q.val.getD [],q.steps+2⟩

open Classical in
theorem every_tape (n : ℕ) (hn : 2 ≤ n) (kp : 1 ≤ k) (ks : k ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let t := k*cap n L R (L*99) k + 4
    let T := BlockTape L (t/coinCost L)
    Fintype.card T = 2^chargeBits L t ∧ chargeBits L t ≤ t ∧
    (t:K) ≤ 40000000000*n*(k:K)^3*(L:K)^6/ε ∧
    ∀ I : Input n,
      (∀ z : T, (prepare I hn R k z).steps ≤ t+2 ∧ always I k (prepare I hn R k z).val) ∧
      n^81*(univ.filter fun z : T => ¬Good I ε k (prepare I hn R k z).val).card ≤
        Fintype.card T := by
  intro L R t T
  obtain ⟨a,b⟩ := block_tape_size L t
  refine ⟨b,a,charged_bound hn kp ep es,fun I => ?_⟩
  obtain ⟨_,_,_,fast,prob⟩ := fixed_upper I hn kp ks ep es
  refine ⟨fun z => ⟨Nat.add_le_add_right (fast z) 2,
    returned_always (limits_for hn ep) I _ _ _ z⟩,?_⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) prob
  intro z hz
  obtain ⟨mem,bad⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem,?_⟩
  rintro ⟨ds,e,q⟩
  apply bad
  dsimp only [prepare,L,R]
  rw [e]
  exact q

end Spanning.CertRead
