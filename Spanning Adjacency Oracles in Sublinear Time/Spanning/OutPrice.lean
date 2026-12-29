import Spanning.OutReceived
import Spanning.OutQuery

namespace Spanning.Out
open Finset Shuffle Adjacency Levels
variable {n d M : ℕ} {I : Input n}

def accesses (I : Input n) (d : ℕ) (z : Runs n (extra n+1)) :=
  ∑ i, ∑ v, (sample I v d (z i v)).queries

theorem access_count {z : Runs n (extra n+1)} (ok : z ∈ inputRanks I (extra n)) (d : ℕ) :
    accesses I d (strip d z) = depth I d (extra n) := by
  have a (i : Fin (extra n+1)) (v : Vertex n) :
      (sample I v d (strip d z i v)).queries = min d (I.degree v) := by
    have t : z i v ∈ Shuffle.tapes I v :=
      Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ok i) v
    simp only [strip,shorten,sample_short,(sample_ok t d).2.2.1]
  simp only [accesses,a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,depth]

def allowance (n d : ℕ) :=
  let r := extra n+1
  let s := r*(n*d)
  s*(effort (trials n) (Nat.clog 2 n)+55)+1+48*(r*n)+buildCost n s

/-- Charge the n degree loads, scratch initialization and loop control
per repetition, the rank continuations per slot and the list reads,
canonicalization and stream writes per sampled incidence. -/
def obtainOracle (I : Input n) (d : ℕ) (x : SeedFor I d) :
    Memory.CPU.Task (Option (RAM.Local n)) :=
  let g := ranks I d x
  let p := g.steps+16*depth I d (extra n)+48*((extra n+1)*n)
  match g.val with
  | none => ⟨none,p⟩
  | some z =>
    let b := build (listed I d z)
    ⟨some (oracle b.val),p+39*accesses I d z+b.steps⟩

def Meets (I : Input n) (d M : ℕ) (x : SeedFor I d) :=
  let q := obtainOracle I d x
  q.steps ≤ allowance n d ∧
    ∃ a G, q.val = some a ∧ RAM.Readable a ∧ Answers (readSSS n) a I G ∧
      Spans I.graph G ∧ G.card ≤ n-1+M

theorem meets (hn : 2 ≤ n) {x : SeedFor I d} (a : Received I d M x) : Meets I d M x := by
  obtain ⟨z,m,h,e⟩ := a
  obtain ⟨le,span,small⟩ := h
  obtain ⟨ok,cost⟩ := build_ok _ le
  have safe := output_safe hn _ ok
  have serve := oracle_ok ok I
  have short : listed I d (strip d z) = listed I d z := listed_short I d z
  have bound : depth I d (extra n) ≤ (extra n+1)*(n*d) :=
    (depth_cap ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left ..)))
  have g : (ranks I d x).steps ≤ (extra n+1)*(n*d)*effort (trials n) (Nat.clog 2 n)+1 :=
    (rank_steps x _).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)
  simp only [Meets,obtainOracle,e,short,access_count m]
  refine ⟨?_,_,_,rfl,safe,serve,span,small⟩
  unfold allowance
  linarith

end Spanning.Out
