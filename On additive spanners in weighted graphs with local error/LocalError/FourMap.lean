import LocalError.DPTree
import LocalError.BitAll
namespace LocalError.DP
open Finset SimpleGraph Network Ordered Bernoulli
variable {V : Type} [DecidableEq V]

def batch (F : V → Output V) : List V → Output V
  | [] => ⟨∅,0⟩
  | x::l =>
    let a := F x
    let b := batch F l
    ⟨a.edges ∪ b.edges,a.slots + b.slots⟩

def gather (vs : List V) (S : Finset V) (F : V → Output V) :=
  batch F (vs.filter fun x => decide (x ∈ S))

theorem gather_edges {vs : List V} (hv : ∀ v, v ∈ vs) (S : Finset V) (F : V → Output V) :
    (gather vs S F).edges = S.biUnion (fun v => (F v).edges) := by
  have h (l : List V) : (batch F l).edges = l.toFinset.biUnion (fun v => (F v).edges) := by
    induction l with
    | nil => simp [batch]
    | cons x l ih => simp [batch,ih]
  rw [gather,h,show (vs.filter fun x => decide (x ∈ S)).toFinset = S from by ext; simp [hv]]

theorem gather_slots (vs : List V) (S : Finset V) (F : V → Output V)
    (c : ℕ) (hc : ∀ v, (F v).slots = c) :
    (gather vs S F).slots = (vs.filter fun x => decide (x ∈ S)).length * c := by
  have h (l : List V) : (batch F l).slots = l.length*c := by
    induction l with
    | nil => simp [batch]
    | cons x l ih => simp [batch,ih,hc,Nat.succ_mul,Nat.add_comm]
  exact h _

variable [Fintype V]

def make (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d k : ℕ) (A B : Finset V) : Output V :=
  let H := seed G vs w d
  let U := gather vs A (DP.tree G vs w)
  let J := gather vs B (links G vs w H k B)
  ⟨H ∪ U.edges ∪ J.edges,U.slots + J.slots⟩

def graphMap (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d k : ℕ) (A B : Finset V) := (make G vs w d k A B).edges

def scans (n k : ℕ) := (n-1)*(n*(k+1)*n)

theorem make_slots (G : SimpleGraph V) [DecidableRel G.Adj] {vs : List V}
    (hdv : vs.Nodup) (hvs : vs.toFinset = univ) (w : Sym2 V → ℚ)
    (d k : ℕ) (A B : Finset V) :
    (make G vs w d k A B).slots =
      A.card*scans (Fintype.card V) 0 + B.card*scans (Fintype.card V) k := by
  have hl := (List.toFinset_card_of_nodup hdv).symm
  rw [hvs,card_univ] at hl
  have len (S : Finset V) : (vs.filter fun v => decide (v ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup (hdv.filter _)]
    simp [List.toFinset_filter,hvs]
  unfold make
  dsimp only
  rw [gather_slots _ _ _ (scans (Fintype.card V) 0) (fun x => by
        simp [DP.tree,table,sweep_charge,hl,scans]),
      gather_slots _ _ _ (scans (Fintype.card V) k) (fun x => by
        simp [links,table,sweep_charge,hl,scans]),len,len]

variable {N : Network V} [DecidableRel N.G.Adj] {vs : List V} {w : Sym2 V → ℚ}

theorem trees_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (R : Finset V) :
    let T := (gather vs R (DP.tree N.G vs w)).edges
    N.Valid T ∧ T.card ≤ R.card * Fintype.card V ∧
      ∀ K, T ⊆ K → ∀ v ∈ R, N.Rooted K v := by
  rw [gather_edges hv]
  have h (v) := tree_spec hv hw v
  refine ⟨validUnion _ (fun v => (h v).1),card_biUnion_le_card_mul _ _ _
    (fun v _ => (h v).2.1),?_⟩
  exact fun _ inc v hm s p => ((h v).2.2 s p).mono ((inUnion _ hm).trans inc)

theorem bridges_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (H : Finset (Sym2 V)) (k : ℕ) (B : Finset V) :
    let J := (gather vs B (links N.G vs w H k B)).edges
    N.Valid J ∧ J.card ≤ B.card*B.card*k ∧
      ∀ K, H ⊆ K → J ⊆ K → ∀ a ∈ B, ∀ b ∈ B, N.Bridges H K a b k := by
  rw [gather_edges hv,mul_assoc]
  have h (v) := links_spec hv hw H k B v
  refine ⟨validUnion _ (fun v => (h v).1),card_biUnion_le_card_mul _ _ _
    (fun v _ => (h v).2.1),?_⟩
  exact fun K inc sub a ha b hb => (h b).2.2 K inc ((inUnion _ hb).trans sub) a ha
end LocalError.DP
