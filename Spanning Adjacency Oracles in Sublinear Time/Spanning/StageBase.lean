import Spanning.StageRun

namespace Spanning.Stage
open Multi Color Finset Scan
variable {n : ℕ}

/-- A linear scan of 0 through n-1. Evaluate the square or cube and
increment a counter exactly for the entries below n. -/
def findBase (n : ℕ) (m : Mode) : Memory.CPU.Task ℕ :=
  ⟨((range n).filter fun a => a^degreePower m < n).card,10*n+3⟩

theorem find_base (hn : 2 ≤ n) (m : Mode) :
    (findBase n m).val = base m n := by
  have a : base m n ≤ n := by
    have q : 1 ≤ degreePower m := by cases m <;> decide
    exact Nat.find_min' (exists_root m n)
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < n) q)
  have h : ((range n).filter fun x => x^degreePower m < n) = range (base m n) := by
    ext x
    simp only [mem_filter,mem_range]
    constructor
    · intro hx
      exact lt_of_not_ge fun ge =>
        not_le_of_gt hx.2 ((base_spec m hn).2.2.trans (Nat.pow_le_pow_left ge _))
    · intro hx
      exact ⟨hx.trans_le a,lt_of_not_ge (Nat.find_min (exists_root m n) hx)⟩
  exact (congrArg card h).trans (card_range _)

structure Header (n : ℕ) where
  degrees : Vertex n → ℕ
  total : ℕ
  cut : ℕ
  used : Finset (Positions n)

open Classical in
/-- One saved degree per vertex. A second pass computes the volume and
minimum. Generate the L+1 scale endpoints by doubling, testing all
degree entries once per endpoint. The occupied positions are emitted
in the enumeration order used in the scale loop. -/
noncomputable def setup (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    Memory.CPU.Task (Header n) :=
  let q := findBase n m
  let d := I.degree
  let minimum := (univ.image d).min' ⟨_,mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,rfl⟩⟩
  let u := univ.filter fun i : Positions n =>
    ∃ v, level n q.val i ≤ d v ∧ d v < 2*level n q.val i
  ⟨⟨d,∑ v, d v,max q.val minimum,u⟩, q.steps+18*n+12+(Nat.clog 2 n+1)*(12*n+22)⟩

def setupFee (n : ℕ) := 10*n+3+18*n+12+(Nat.clog 2 n+1)*(12*n+22)

theorem setup_ok (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    let q := setup I hn m
    q.val = ⟨deg I.graph,volume I.graph,delta I.graph hn (base m n),occupied I.graph (base m n)⟩ ∧
      q.steps = setupFee n := by
  have d : I.degree = deg I.graph := funext fun v => (degree_match I v).symm
  refine ⟨?_,rfl⟩
  simp only [setup,d,find_base hn]
  rfl

end Spanning.Stage
