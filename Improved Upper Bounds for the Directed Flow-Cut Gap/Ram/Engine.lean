import Ram.Memory
namespace Directed.Ram
open Serial Difference
variable {N : Type} [Fintype N] [LinearOrder N] {W K : ℕ}
    {A : N → N → Word} {c : N → N → ℚ} {d : N → ℚ}

/-- Reservations for reads, links, frames and writes. Arithmetic and prefix
    comparisons of path lengths are separately charged by Serial. -/
def probeFee (r h : ℕ) := 36+cellFee r+(1+4*h)+(1+5*r)
def pathTable (r h : ℕ) :=
  (1+r*(probeFee r h+7))+r*(6+1+r*(12+(r+1)*probeFee r h+7))+(1+5*r)
def sweepFee (r : ℕ) := squareFee r (24+cellFee r+2*(1+4*r))
def searchFee (r h : ℕ) := 12+3*sweepFee r+(1+r*(pathTable r h+6))+(1+4*r)
def jobExtra (r h : ℕ) := 12+r*searchFee r h+sweepFee r+pathTable r h
def overhead (r k : ℕ) :=
  3+k*(jobExtra r (k*(r+1))+(r+1)*editFee r (k*(r+1)+r))

def engine (u : N → N → Word) : Arcs N → Paid (Report N)
 | [] => (⟨u,[],0,0⟩,3)
 | (a,b)::t =>
    let r := Fintype.card N
    let z := engine u t
    let w := advance z.1.arcs a b r z.1.words
    let m := mask w.1
    let p := (find m.1 z.1.arcs a b).getD []
    (⟨w.1,edit m.1 b a p z.1.arcs,z.1.gates+w.2.1+m.2,z.1.paths+w.2.2+1⟩,
      z.2+(jobExtra r z.1.arcs.length+writeArc m.1 b a p z.1.arcs))

theorem engine_eq (l : Arcs N) : (engine A l).1 = execute A l := by
  induction l with
  | nil => rfl
  | cons j t ih => rcases j with ⟨a,b⟩; simp only [engine,ih,execute]

theorem short (M : N → N → Bool) (D : Arcs N) (a b : N) :
    ((find M D a b).getD []).length ≤ Fintype.card N := by
  rw [find,layer_eq]
  cases h : Program.dp (edge M D) Finset.univ (fun _ => (1:ℚ)) b (Fintype.card N) a with
  | none => exact Nat.zero_le _
  | some l => exact Directed.Cost.span h

theorem engine_fee (hk : 0 < K) (s : Stored K W c d A) (e : Space K W c) (fit : Fits c d)
    (l : Arcs N) {k : ℕ} (hl : l.length ≤ k) :
    let r := Fintype.card N
    (engine A l).2 ≤ 3+l.length*(jobExtra r (k*(r+1))+(r+1)*editFee r (k*(r+1)+r)) := by
  intro r
  induction l with
  | nil => simp [engine]
  | cons j l ih =>
    rcases j with ⟨a,b⟩
    have m : l.length ≤ k := (Nat.le_succ _).trans hl
    have h : (engine A l).1.arcs.length ≤ k*(r+1) := by
      rw [engine_eq,(execute_spec hk s e fit l).2.1]
      exact (sound fit l).2.2.2.trans (Nat.mul_le_mul_right _ m)
    rw [engine,List.length_cons,Nat.succ_mul l.length,← Nat.add_assoc 3]
    apply Nat.add_le_add (ih m)
    apply Nat.add_le_add
    · unfold jobExtra searchFee pathTable probeFee
      gcongr
    apply le_trans (edit_fee _ _ _ _ _ (h:=k*(r+1)+r) (Nat.add_le_add h (short ..)))
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (short ..))
end Directed.Ram
