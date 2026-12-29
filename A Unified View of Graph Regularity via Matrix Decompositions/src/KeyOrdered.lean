import KeyBatchRun
namespace GraphRegularity.Gate.Blocks.Stream
open Machine Addr
variable {n b j U : ℕ} {α : Type} {o : Weak.Port α} {q : OracleQ n} {d : Data n}
  (P : Occ.Part (Fin n))
theorem lengths (q : OracleQ n) (M : MatrixQ n) (w : ℕ) (l : List (Pair P)) :
    (cuts P q M l).length + (amounts P q M w l).length = l.length * field n w := by
  induction l with
  | nil => simp [cuts,amounts]
  | cons x l ih =>
    rw [cuts,amounts,List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
      sizeReply,sizeRecord,← cuts,← amounts,List.length_cons,Nat.succ_mul,← ih]
    unfold field
    omega
def duration (n k b U : ℕ) :=
  Blocks.time n k + (k*k*per n b U+1) + (k*k*field n (resWidth n b)+1+1)
def start (n : ℕ) (m : Store) (p : Rows) : State α := .list (fresh n) m (Blocks.begin p)

theorem ordered (ho : Weak.Contract o q (resWidth n b) j U) (hj : j ≤ b) (h : WL.Sized j d.M) :
    let w := resWidth n b
    let p := Occ.Stack.encodePart P
    let l := Occ.Stack.pairsList P.k
    Within (step o) (duration n P.k b U) (start n (memory w d) p)
      (.done p (core w d []) (cuts P q d.M l) (amounts P q d.M w l)) := by
  intro w p l
  let a := cuts P q d.M l
  let v := amounts P q d.M w l
  have u := (schedule P).lift (g := step o) (.list (fresh n) (memory w d))
    (by intro i k e; simp only [step,e])
  have t := stream P ho hj h p l [] []
  have z := move o p (core w d []) true a.reverse [] v.reverse []
  have len : l.length = P.k*P.k := by simp [l,Occ.Stack.pairsList]
  dsimp only at t
  simp only [List.append_nil,len] at t
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,ite_true] at z
  have sz : a.length + v.length = P.k*P.k * field n w := (lengths P q d.M w l).trans (by rw [len])
  rw [sz] at z
  exact (Within.exactT u).trans (.cons rfl t) |>.trans (.cons rfl (.exactT z))
end GraphRegularity.Gate.Blocks.Stream
