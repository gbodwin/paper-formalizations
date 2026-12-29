import LocalError.Pipeline
namespace LocalError.Finish
open SimpleGraph Finset Network Ordered
variable {V : Type} [DecidableEq V]

def pick (vs : List V) (w : V → ℚ) : ℕ → Finset V → Finset V × ℕ
  | 0,_ => (∅,0)
  | d+1,S =>
    let l := vs.filter (fun i => decide (i ∈ S))
    match chooseMin w l with
    | none => (∅,vs.length+l.length)
    | some v =>
      let a := pick vs w d (S.erase v)
      (insert v a.1,vs.length+l.length+a.2)

theorem pick_meter (vs : List V) (w : V → ℚ) (d : ℕ) (S : Finset V) :
    (pick vs w d S).1 = low vs w d S ∧ (pick vs w d S).2 ≤ 2*d*vs.length := by
  induction d generalizing S with
  | zero => simp [pick,low]
  | succ d ih =>
    rw [pick,low]
    dsimp only
    have hl : (vs.filter fun i => decide (i ∈ S)).length ≤ vs.length := List.length_filter_le ..
    rw [Nat.mul_succ,Nat.add_mul]
    cases h : chooseMin w (vs.filter fun i => decide (i ∈ S)) with
    | none => exact ⟨rfl,by dsimp;omega⟩
    | some v =>
      obtain ⟨eq,h⟩ := ih (S.erase v)
      dsimp only
      rw [eq]
      exact ⟨rfl,by omega⟩

variable [Fintype V]
def start (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d : ℕ) : List V → Edges V × ℕ
  | [] => (∅,0)
  | s :: l =>
    let a := pick vs (fun t => w s(s,t)) d (univ.filter (G.Adj s))
    let b := start G vs w d l
    (a.1.image (fun t => s(s,t)) ∪ b.1,Fintype.card V+a.2+b.2)

theorem start_meter (G : SimpleGraph V) [DecidableRel G.Adj] {vs : List V}
    (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ) (d : ℕ) :
    let n := Fintype.card V
    (start G vs w d vs).1 = seed G vs w d ∧ (start G vs w d vs).2 ≤ n*(n+2*d*n) := by
  let n := Fintype.card V
  have eq : vs.toFinset = univ := by ext;simp [hv]
  have hl : vs.length = n := by rw [← List.toFinset_card_of_nodup hd,eq,card_univ]
  have aux (l : List V) :
      (start G vs w d l).1 = l.toFinset.biUnion (fun s => (incident G vs w d s).image fun t => s(s,t)) ∧
      (start G vs w d l).2 ≤ l.length*(n+2*d*n) := by
    induction l with
    | nil => simp [start]
    | cons s l ih =>
      have ha := pick_meter vs (fun t => w s(s,t)) d (univ.filter (G.Adj s))
      rw [start]
      dsimp only
      rw [ha.1,ih.1,List.toFinset_cons,biUnion_insert,List.length_cons,Nat.succ_mul,add_comm _ (n+2*d*n)]
      rw [hl] at ha
      exact ⟨rfl,Nat.add_le_add (Nat.add_le_add_left ha.2 _) ih.2⟩
  specialize aux vs
  rw [hl,eq] at aux
  exact aux
end LocalError.Finish
