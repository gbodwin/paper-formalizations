import Outer.Vertices
namespace Directed.Outer
open Ram Weighted Finset
def room (n e : ℕ) := Directed.budget (n+n*(n+3)) + n + e + 3
theorem room_spec (n e : ℕ) :
    Weighted.bound n ≤ room n e ∧ n+e ≤ room n e ∧ width n ≤ room n e := by
  have a : n.log2 ≤ n := by
    by_cases p : n=0
    · simp [p]
    exact ((Nat.log2_lt p).mpr Nat.lt_two_pow_self).le
  have b : expand n ≤ n+n*(n+3) := by
    unfold expand Edge.order width
    exact Nat.add_le_add_left (Nat.mul_le_mul_left n (by omega)) _
  unfold room
  refine ⟨?_,by omega,by unfold width; omega⟩
  apply le_trans (b:=Directed.budget (n+n*(n+3))) _ (by omega)
  unfold Weighted.bound Directed.budget
  gcongr

def bucketFee (k : ℕ) := 32+sweep (k+1) (12+sweep (k+1) 6)
def arcFee (e k : ℕ) := 16+sweep e (bucketFee k+10)
def portCost (z e k a : ℕ) :=
  layer z (bucketFee k+2*arcFee e k) + a + sweep e (bucketFee k + lookup z+8)
def edgeFee (h : ℕ) := portCost h h h (squareFee h (arcFee h h)) + vertexFee h

variable {V E : Type} [Fintype V] [LinearOrder V] [Fintype E]
  (g : Edge.Graph V E) {c w : E → ℚ}
def edges (c w : E → ℚ) (C : ℕ) : Batch (Finset E) :=
  let k := width (Fintype.card V)
  let p := portsFor g k (fun x => min (w x) 1)
  letI := portOrder (V:=V) k
  letI := decideArc p
  let a := board p.arc (arcFee (Fintype.card E) k)
  (vertices (bit a.1) (p.price c) (p.live (levels V ℚ k)) C).pull
    (portCost (Fintype.card (Space V k)) (Fintype.card E) k a.2) p.selected

theorem edges_ok (C : ℕ) (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) :
    let h := room (Fintype.card V) (Fintype.card E)
    Refines (edges g c w C) (edge g c w C) (edgeFee h) := by
  intro h
  let n := Fintype.card V
  let e := Fintype.card E
  let k := width n
  let u := fun i => min (w i) 1
  let p := portsFor g k u
  let d := levels V ℚ k
  let _ := portOrder (V:=V) k
  let _ := decideArc p
  let z := Fintype.card (Space V k)
  let a := board p.arc (arcFee e k)
  have sz : z = expand n := by simp [z,expand,Edge.order,k,n]
  obtain ⟨cap,l,o⟩ := room_spec n e
  have bound : Directed.budget z ≤ h := by rw [sz]; exact cap
  have zh : z ≤ h := (budget_low _).trans bound
  have eh : e ≤ h := (Nat.le_add_left _ _).trans l
  have kh : k ≤ h := o
  have hd := (Weighted.ports_spec g k u (fun i => le_min (hw i) zero_le_one) (fun i => min_le_right _ _)).1
  have nn (i) : 0 ≤ p.live d i := by unfold Edge.Ports.live; split; exact hd _; exact le_rfl
  have nc (i) : 0 ≤ p.price c i := sum_nonneg fun j _ => hc j
  have t := vertices_ok (bit a.1) C nc nn bound
  have q := board_spec p.arc (arcFee e k)
  rw [same (fun H [DecidableRel H] => vertex H (p.price c) (p.live d) C) q.1] at t
  unfold edges edge edgeAt edgeFee
  apply Refines.pull t
  change portCost z e k a.2 ≤ _
  have b : a.2 ≤ squareFee h (arcFee h h) := q.2.1.trans (by
    change squareFee z (arcFee e k) ≤ _
    unfold squareFee arcFee bucketFee sweep; gcongr)
  unfold portCost layer indexFee arcFee bucketFee sweep lookup
  gcongr
  exact b
end Directed.Outer
