import RGenerate
namespace GraphRegularity.Occ.Word
open Machine Machine.WL Cost
variable {n b : ℕ} {A : MatrixQ n} {a ε C : ℚ}

def solvePrice (n b U : ℕ) := tolPrice n b + depthPrice b + genCost n (tolWidth n b) U
def literalPrice (n b U : ℕ) := maxPrice b + countPrice b + solvePrice n b U

variable [NeZero n]
def solveWord (q : OracleQ n) (U : ℕ) (mode : Bool)
    (h : Sized b A) (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) (s : ℕ) :
    Bill (payload (Occ.solve (Equiv.refl _) q U A mode a C ε s)) (solvePrice n b U) := by
  let t := tolBill h ha hc he
  let d := depthBill mode he s
  let g := generateWord q U mode (h.mono (tolLarge n b)) (tolBits h ha hc he) d.out
  refine ⟨g.out,t.ticks+d.ticks+g.ticks,?_,
    Nat.add_le_add (Nat.add_le_add t.within d.within) g.within⟩
  rw [g.exactOut,d.exactOut,(tolBill h ha hc he).exactOut]
  rfl

def literalWord (q : OracleQ n) (U : ℕ) (mode : Bool)
    (h : Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    Bill (payload (Occ.literal (Equiv.refl _) q U A mode C ε)) (literalPrice n b U) := by
  let m := maxBill hc
  let j := countBill he
  let g := solveWord q U mode h oneBit (maxBits hc) he j.out
  refine ⟨g.out,m.ticks+j.ticks+g.ticks,?_,
    Nat.add_le_add (Nat.add_le_add m.within j.within) g.within⟩
  rw [g.exactOut,j.exactOut,(maxBill hc).exactOut]
  rfl

end GraphRegularity.Occ.Word
