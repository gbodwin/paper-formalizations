import Spanning.KMatch

namespace Spanning.CertRead
open Finset Sampling Sampling.Machine State Memory Memory.Register Memory.Bounds
variable {n L R b f : ℕ} {I : Input n} {C : Cells n L} {M : Machine n}
  {z : RunState (Vertex n)} {o : Order n} {H : RAM.Heap}

/-- The mutable data for one stage. Exit traces are not stored. -/
structure Frame (n L : ℕ) where
  b : ℕ
  cells : Cells n L
  heap : RAM.Heap

def Rel (I : Input n) (o : Order n) (f : ℕ) (a : Frame n L) (z : RunState (Vertex n)) :=
  a.b = z.b ∧ ∃ m, Built I o a.b f a.cells a.heap m z.cur

def beginStage (I : Input n) (o : Order n) (L : ℕ) : Frame n L :=
  ⟨0,refillCells L (blank o.base) I.degree o 0,RAM.nilHeap⟩

def commitStage (I : Input n) (o : Order n) (a : Frame n L) (e : Option (Edge n)) :
    CPU.Task (Frame n L) :=
  let t := changeCells a.cells I.degree o a.b a.heap e
  ⟨⟨if e.isSome then a.b else incr L a.b,t.val.1,t.val.2⟩,t.steps+8⟩

def ready (o : Order n) (a : Frame n L) := Register.view o.base a.cells

theorem start_rel (h : Limits n L R) (I : Input n) (o : Order n) :
    Rel I o (n+L) (beginStage I o L) State.initial :=
  ⟨rfl,_,init_built h I o⟩

theorem do_commit {a : Frame n L} (h : Limits n L R) (r : Rel I o (f+1) a z)
    (yes : a.b < L) {e : Option (Edge n)}
    (valid : ∀ x, e = some x → x ∈ successes I.graph z.cur z.b) :
    Rel I o f (commitStage I o a e).val (State.take z e) := by
  obtain ⟨eq,m,w⟩ := r
  cases e with
  | none =>
    simp only [commitStage,changeCells,Option.isSome_none,Bool.false_eq_true,ite_false,
      incr_eq (space h) yes,State.take,State.advance,Rel]
    exact ⟨congrArg Nat.succ eq,_,w.advance h yes⟩
  | some x =>
    have good := valid x rfl
    rw [← eq] at good
    exact ⟨eq,_,w.next h yes good⟩

theorem Rel.attach {a : Frame n L} (h : Limits n L R) (r : Rel I o f a z)
    {ds ss} (old : Linked n ds ss) :
    Linked n (packStage o.base a.cells a.heap :: ds) (z.cur::ss) := by
  obtain ⟨_,_,w⟩ := r
  exact w.attach h old

end Spanning.CertRead
