import Weighted.Runtime
namespace Directed.Outer
open Ram Finset
variable {V : Type} [LinearOrder V] [Fintype V]
abbrev Board (V : Type) := Store V (Store V Bool)
def bit (m : Board V) (a b : V) := (atCell false m a b).1 = true
instance (m : Board V) : DecidableRel (bit m) := fun x y => by unfold bit; infer_instance

def board (G : V → V → Prop) [DecidableRel G] (b : ℕ) :=
  squareStore fun x y => (decide (G x y), b)

theorem board_spec (G : V → V → Prop) [DecidableRel G] (b : ℕ) :
    let u := board G b
    bit u.1 = G ∧ u.2 ≤ squareFee (Fintype.card V) b ∧
    ∀ i j, (atCell false u.1 i j).2 ≤ cellFee (Fintype.card V) := by
  have h := square_spec (fun i j => (decide (G i j),b)) false (b:=b) (fun _ _ => le_rfl)
  refine ⟨?_,h.1,fun i j => (h.2 i j).2⟩
  funext i j
  unfold bit board
  rw [(h.2 i j).1]
  simp

def mask (L : Finset V) (x : V) : ℚ := if x ∈ L then 0 else 1

def shortcut (G : V → V → Prop) [DecidableRel G] (L : Finset V) (a b : V) : Paid Bool :=
  let u := Ram.dist G 1 (mask L) a b
  (decide (u.1 < 1),u.2+3)

theorem shortcut_spec (G : V → V → Prop) [DecidableRel G] (L : Finset V) (a b : V) :
    ((shortcut G L a b).1 = true ↔ Can G L a b) ∧
    (shortcut G L a b).2 ≤ distFee (Fintype.card V)+3 := by
  have nn : ∀ x, 0 ≤ mask L x := by intro x; unfold mask; split <;> norm_num
  have grid : ∀ x, Difference.Whole 1 (mask L x) := by
    intro x
    unfold mask
    split
    · exact ⟨0,by norm_num⟩
    exact ⟨1,by norm_num⟩
  obtain ⟨u,v⟩ := dist_spec G (by decide : 0 < 1) nn grid a b
  refine ⟨?_,Nat.add_le_add_right v _⟩
  simp only [shortcut,decide_eq_true_eq,u]
  constructor
  · intro h
    rcases Program.metric_spec G nn a b with t|⟨S,p,q⟩
    · exact False.elim (h.ne t)
    apply p.mono
    intro x hx
    by_contra e
    have one : mask L x = 1 := ite_eq_right e
    have r := single_le_sum (f:=mask L) (fun i _ => nn i) hx
    exact h.not_ge (one ▸ q.symm ▸ r)
  · intro p
    exact lt_of_le_of_lt (Program.metric_le nn p)
      (by rw [sum_eq_zero (f:=mask L) (fun i hi => ite_eq_left hi)]; norm_num)

def shortcuts (G : V → V → Prop) [DecidableRel G] (L : Finset V) :=
  squareStore (shortcut G L)

theorem shortcuts_spec (G : V → V → Prop) [DecidableRel G] (L : Finset V) :
    let u := shortcuts G L
    let n := Fintype.card V
    bit u.1 = close G L ∧ u.2 ≤ squareFee n (distFee n + 3) ∧
    ∀ i j, (atCell false u.1 i j).2 ≤ cellFee n := by
  have h := square_spec (shortcut G L) false (fun i j => (shortcut_spec G L i j).2)
  refine ⟨?_,h.1,fun i j => (h.2 i j).2⟩
  funext i j
  unfold bit shortcuts
  rw [(h.2 i j).1]
  exact propext (shortcut_spec G L i j).1
end Directed.Outer
