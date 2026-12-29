import LocalError.WideStack
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph DP Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {j : ℕ}
def wide_one (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) : Report V :=
  let a := wide_sampleTape vs (6*d) f.1
  let b := wide_sampleTape vs 6 f.2
  let c := operations a + operations b
  if a.label.isSome && b.label.isSome then
    let out := make G vs w d k a.chosen.toFinset b.chosen.toFinset
    ⟨out.edges,c,out.slots⟩
  else ⟨∅,c,0⟩

theorem wide_one_spec (G : SimpleGraph V) [DecidableRel G.Adj] {vs : List V}
    (hdv : vs.Nodup) (hvs : vs.toFinset = univ) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) :
    let o := wide_one G vs w d k f
    o.edges = (if wide_completed vs f then graphMap G vs w d k (wide_picked vs f.1) (wide_picked vs f.2) else ∅) ∧
    o.samples = wide_bill vs f ∧
    o.slots = (if wide_completed vs f then
      (wide_picked vs f.1).card*scans (Fintype.card V) 0 +
      (wide_picked vs f.2).card*scans (Fintype.card V) k else 0) ∧
    o.slots ≤ scanLimit (Fintype.card V) k := by
  unfold wide_one wide_completed
  dsimp only
  split
  · refine ⟨rfl,rfl,make_slots G hdv hvs w d k _ _,?_⟩
    rw [make_slots G hdv hvs w d k]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _)) (Nat.mul_le_mul_right _ (card_le_univ _))
  · exact ⟨rfl,rfl,rfl,Nat.zero_le _⟩

def wide_execute (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) : Report V :=
  combine fun i => combine fun a => wide_one G vs w (r^2) (Fintype.card V/r^4) (f i a)

theorem wide_execute_spec (G : SimpleGraph V) [DecidableRel G.Adj] {vs : List V}
    (hdv : vs.Nodup) (hvs : vs.toFinset = univ) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) :
    let o := wide_execute G vs w r f
    let n := Fintype.card V
    o.edges = wide_stackGraph vs (mapAt G vs w r) f ∧
    o.samples = wide_stackBill vs f ∧
    o.samples ≤ j*(blocks*limit n (r^2)) ∧
    o.slots ≤ j*(blocks*scanLimit n (n/r^4)) := by
  intro o n
  let F := fun i a => wide_one G vs w (r^2) (n/r^4) (f i a)
  have hc := combine_spec fun i => combine (F i)
  have hi (i) := combine_spec (F i)
  have h (i a) := wide_one_spec G hdv hvs w (r^2) (n/r^4) (f i a)
  have hs : o.samples = wide_stackBill vs f := by
    apply hc.2.1.trans
    simp_rw [fun i => (hi i).2.1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => (h i a).2.1
  refine ⟨?_,hs,hs.le.trans (wide_stackPaid vs hdv hvs f),?_⟩
  · apply hc.1.trans
    apply biUnion_congr rfl
    intro i _
    apply (hi i).1.trans
    exact biUnion_congr rfl (fun a _ => (h i a).1)
  apply hc.2.2.le.trans
  simp_rw [fun i => (hi i).2.2]
  apply (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun a _ =>
    (h i a).2.2.2).trans
  simp [n]
end LocalError.Raised
