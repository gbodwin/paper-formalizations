import Spanning.TotalRatio

namespace Spanning.Total
open Memory Random Adjacency Finset
variable {n A B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

/-- The word inputs are n, A and B. The startup charge allows a loop
doubling from one until the counter reaches n, and then a comparison,
addition, two multiplications, subtraction and division for rounded. -/
def startup (n : ℕ) := 8*Nat.clog 2 n+16

def numerical (A B : ℕ) (I : Input n)
    (z : Port.Tape n (Nat.clog 2 n) (rounded A B n (Nat.clog 2 n))) :
    CPU.Task (Store n) :=
  let q := build (rounded A B n (Nat.clog 2 n)) z I
  ⟨q.val,q.steps+startup n⟩

open Classical in
theorem numerical_upper (n : ℕ) (ap : 0 < A) (ab : A < B) (eq : ε = (A:K)/B) :
    let L := Nat.clog 2 n
    let R := rounded A B n L
    let T := Port.Tape n L R
    Polylog reader (fun _ _ => True) ∧
    Fintype.card T = 2^(bits n L R) ∧
    (bits n L R:K) ≤ 32768000*n*(L:K)^6/ε ∧
    ∀ I : Input n,
      (∀ z : T, Safe I (numerical A B I z) ∧
        ((numerical A B I z).steps:K) ≤ 3081216000*n*(L:K)^6/ε+18*L+31) ∧
      (univ.filter fun z : T => ¬Sound I ε (numerical A B I z).val).card*n^95 ≤
        Fintype.card T := by
  have bp := ap.trans ab
  have pos : (0:K) < B := by exact_mod_cast bp
  have ep : 0 < ε := by rw [eq]; exact div_pos (by exact_mod_cast ap) pos
  have es : ε < 1 := by rw [eq,div_lt_iff₀ pos,one_mul]; exact_mod_cast ab
  have up := theorem_1_1_upper n ep es
  dsimp only at up
  rw [← rounded_eq ap bp eq n (Nat.clog 2 n)] at up
  intro L R T
  obtain ⟨a,b,c,d⟩ := up
  refine ⟨a,b,c,fun I => ⟨fun z => ⟨((d I).1 z).1,?_⟩,(d I).2⟩⟩
  have h := ((d I).1 z).2
  dsimp only [numerical,startup,L]
  push_cast
  linarith

end Spanning.Total
