import Spanning.FreeThree

namespace Spanning.Stage
open Multi Scan GeneralRead Scales
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {D s b r T : K}

abbrev unitCost (n : ℕ) := 2*multiplier (Nat.clog 2 n)

theorem combined_poly : Poly (fun n => Screen.combined n (unitCost n)) := by
  have q := (((constant 4).mul ((logarithm.add logarithm).add (constant 12))).add (constant 8))
  have v := (((constant 5).mul q).mul ((constant 100).mul logarithm)).add (constant 8)
  exact v.add ((constant 1025).mul tradeoff_poly.1)

def sizeFive (n : ℕ) (δ r : K) := fiveFactor n*((n:K)^2/δ^2+(n:K)^2/(r*δ)+n)
def budget (n : ℕ) (u r : K) := (n*u+n*r)*(Screen.combined n (unitCost n):K)

variable [FloorSemiring K]
abbrev Second (I : Input n) := Seeds I .five 1
abbrev RandomPair (I : Input n) (T : K) := Screen.Tape n T × Second I

/-- The second tape is consumed only on a positive vote. Product
counting exposes even its unused outcomes on a negative vote. -/
noncomputable def choose (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    Memory.CPU.Task (Option (Code n)) :=
  let t := Screen.price n (Screen.batch n T)
  if Screen.run I x.1 then
    let q := loop I hn .five 1 x.2
    ⟨q.val,t+q.steps⟩
  else ⟨none,t⟩

noncomputable def spent (I : Input n) (T : K) (x : RandomPair I T) (i j : ℕ) :=
  if Screen.run I x.1 then i+j else i

def AtOne (I : Input n) (hn : 2 ≤ n) (δ u : K) (y : Second I) :=
  Outcome .five I ((n*u+n*1)*(unitCost n:K)) (sizeFive n δ 1) (loop I hn .five 1 y)

theorem at_one (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    let u := min (D/δ) s
    (∃ j : ℕ, Fintype.card (Second I) = 2^j ∧ (j:K) ≤ (n*u+n*1)*(unitCost n:K)) ∧
    rare (n^92) (AtOne I hn δ u) := by
  intro δ u
  constructor
  · simpa only [Nat.ceil_one] using bits_trade I hn .five sp root avg
      (le_refl (1:K)) bp be
  · have e : rare (n^92) (fun z : Seeds I .five ⌈(1:K)⌉₊ =>
        Outcome .five I ((n*u+n*1)*(unitCost n:K)) (sizeFive n δ 1)
          (loop I hn .five ⌈(1:K)⌉₊ z)) := trade_five I hn sp root avg (le_refl (1:K)) bp be
    rw [Nat.ceil_one] at e
    exact e

end Spanning.Stage
