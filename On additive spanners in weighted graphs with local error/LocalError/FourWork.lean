import LocalError.FourStack
namespace LocalError.DP
open Finset SimpleGraph Network Ordered Bernoulli
variable {V : Type} [DecidableEq V] {j : ℕ}

structure Report (V : Type) where
  edges : Finset (Sym2 V)
  samples : ℕ
  slots : ℕ

def merge (F : Fin j → Report V) : List (Fin j) → Report V
  | [] => ⟨∅,0,0⟩
  | i::l =>
    let a := F i
    let b := merge F l
    ⟨a.edges ∪ b.edges,a.samples + b.samples,a.slots + b.slots⟩

def combine (F : Fin j → Report V) := merge F (List.finRange j)

theorem combine_spec (F : Fin j → Report V) :
    (combine F).edges = univ.biUnion (fun i => (F i).edges) ∧
    (combine F).samples = ∑ i, (F i).samples ∧
    (combine F).slots = ∑ i, (F i).slots := by
  have aux (l : List (Fin j)) (h : l.Nodup) :
      (merge F l).edges = l.toFinset.biUnion (fun i => (F i).edges) ∧
      (merge F l).samples = ∑ i ∈ l.toFinset, (F i).samples ∧
      (merge F l).slots = ∑ i ∈ l.toFinset, (F i).slots := by
    induction l with
    | nil => simp [merge]
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
      obtain ⟨he,hs,hc⟩ := ih hl
      simp [merge,he,hs,hc,hi]
  have he : (List.finRange j).toFinset = univ := by ext; simp
  rw [combine]
  simpa only [he] using aux _ (List.nodup_finRange j)

variable [Fintype V]

def one (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) : Report V :=
  let a := sampleTape vs (6*d) f.1
  let b := sampleTape vs 6 f.2
  let c := operations a + operations b
  if a.label.isSome && b.label.isSome then
    let out := make G vs w d k a.chosen.toFinset b.chosen.toFinset
    ⟨out.edges,c,out.slots⟩
  else ⟨∅,c,0⟩

def scanLimit (n k : ℕ) := n*scans n 0 + n*scans n k

theorem one_spec (G : SimpleGraph V) [DecidableRel G.Adj] {vs : List V}
    (hdv : vs.Nodup) (hvs : vs.toFinset = univ) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) :
    let o := one G vs w d k f
    o.edges = (if completed vs f then graphMap G vs w d k (picked vs f.1) (picked vs f.2) else ∅) ∧
    o.samples = bill vs f ∧
    o.slots = (if completed vs f then
      (picked vs f.1).card*scans (Fintype.card V) 0 +
      (picked vs f.2).card*scans (Fintype.card V) k else 0) ∧
    o.slots ≤ scanLimit (Fintype.card V) k := by
  unfold one completed
  dsimp only
  split
  · refine ⟨rfl,rfl,make_slots G hdv hvs w d k _ _,?_⟩
    rw [make_slots G hdv hvs w d k]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _)) (Nat.mul_le_mul_right _ (card_le_univ _))
  · exact ⟨rfl,rfl,rfl,Nat.zero_le _⟩

def execute (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) : Report V :=
  combine fun i => combine fun a => one G vs w (r^2) (Fintype.card V/r^4) (f i a)

theorem execute_spec (G : SimpleGraph V) [DecidableRel G.Adj] {vs : List V}
    (hdv : vs.Nodup) (hvs : vs.toFinset = univ) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) :
    let o := execute G vs w r f
    let n := Fintype.card V
    o.edges = stackGraph vs (mapAt G vs w r) f ∧
    o.samples = stackBill vs f ∧
    o.samples ≤ j*(blocks*limit n (r^2)) ∧
    o.slots ≤ j*(blocks*scanLimit n (n/r^4)) := by
  intro o n
  let F := fun i a => one G vs w (r^2) (n/r^4) (f i a)
  have hc := combine_spec fun i => combine (F i)
  have hi (i) := combine_spec (F i)
  have h (i a) := one_spec G hdv hvs w (r^2) (n/r^4) (f i a)
  have hs : o.samples = stackBill vs f := by
    apply hc.2.1.trans
    simp_rw [fun i => (hi i).2.1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => (h i a).2.1
  refine ⟨?_,hs,hs.le.trans (stackPaid vs hdv hvs f),?_⟩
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
end LocalError.DP
