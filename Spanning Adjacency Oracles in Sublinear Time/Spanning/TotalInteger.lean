import Spanning.TotalInput

namespace Spanning.Total
open Memory Memory.Register Random Adjacency Finset
variable {n A B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def loadParams (n A B : ℕ) :=
  let L := Nat.clog 2 n
  registerInput (enc L n) (enc L A) (enc L B)

open Classical in
theorem integer_upper (n : ℕ) (ap : 0 < A) (ab : A < B) (eq : ε = (A:K)/B)
    (hb : B ≤ (2^Nat.clog 2 n)^7) :
    let q := loadParams n A B
    let L := q.val.1.val
    let R := q.val.2.val
    let T := Port.Tape n L R
    L = Nat.clog 2 n ∧
    Polylog reader (fun _ _ => True) ∧
    Fintype.card T = 2^(bits n L R) ∧
    (bits n L R:K) ≤ 32768000*n*(L:K)^6/ε ∧
    ∀ I : Input n,
      (∀ z : T, Safe I (build R z I) ∧
        ((q.steps+(build R z I).steps:ℕ):K) ≤ 3081216000*n*(L:K)^6/ε+18*L+31) ∧
      (univ.filter fun z : T => ¬Sound I ε (build R z I).val).card*n^95 ≤ Fintype.card T := by
  obtain ⟨l,r,time⟩ := input_ok (n := n) rfl ab.le hb
  dsimp only [loadParams]
  rw [l,r]
  obtain ⟨poly,card,tape,g⟩ := numerical_upper n ap ab eq
  refine ⟨rfl,poly,card,tape,fun I => ⟨fun z => ⟨((g I).1 z).1,?_⟩,(g I).2⟩⟩
  apply le_trans _ ((g I).1 z).2
  apply Nat.cast_le.mpr
  rw [Nat.add_comm]
  exact Nat.add_le_add_left time _

end Spanning.Total
