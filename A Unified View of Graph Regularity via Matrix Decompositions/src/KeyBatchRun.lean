import KeyStream
namespace GraphRegularity.Gate.Blocks.Stream
open Machine Addr
variable {n b j U : ℕ} {α : Type} {o : Weak.Port α} {q : OracleQ n} {d : Data n}
  (P : Occ.Part (Fin n))
abbrev Pair := Fin P.k × Fin P.k
def todo (l : List (Pair P)) := l.flatMap fun x => reply (pair P x)
def cuts (q : OracleQ n) (M : MatrixQ n) (l : List (Pair P)) :=
  l.flatMap fun x => reply (q (localM P x M))
def amounts (q : OracleQ n) (M : MatrixQ n) (w : ℕ) (l : List (Pair P)) :=
  l.flatMap fun x => record w (Ask.amount q (localM P x M))
def field (n w : ℕ) := n+1+(n+1)+(w+1)
def per (n b U : ℕ) := Ask.time n b U + 1 + (field n (resWidth n b)+1+1)
def core (w : ℕ) (d : Data n) (g : Rows) : Core := ⟨fresh n,memory w d,g⟩
theorem sizeReply (C : Cut (Fin n)) : (reply C).length = n+1+(n+1) := by
  simp [reply,Occ.Stack.Tr.packed,Occ.Stack.weakFields,Occ.Stack.tape,Occ.Stack.row]
  omega
theorem sizeRecord (w : ℕ) (x : ℚ) : (record w x).length = w+1 := by simp [record]
theorem stream (ho : Weak.Contract o q (resWidth n b) j U) (hj : j ≤ b) (h : WL.Sized j d.M)
    (p : Rows) (l : List (Pair P)) (c : Rows) (t : Store) :
    let w := resWidth n b
    Within (step o) (l.length * per n b U)
      (.next p (core w d (todo P l)) c t)
      (.next p (core w d []) ((cuts P q d.M l).reverse ++ c)
        ((amounts P q d.M w l).reverse ++ t)) := by
  intro w
  induction l generalizing c t with
  | nil => rw [List.length_nil,zero_mul]; exact .exactT (.refl _)
  | cons x l ih =>
    let g := todo P l
    let M := localM P x d.M
    let a := reply (q M)
    let v := record w (Ask.amount q M)
    have u := (Ask.run o P x g ho hj h).lift (g := step o) (.call p c t)
      (by intro i k e; simp only [step,e])
    have z := move o p (core w d g) false a c v t
    rw [sizeReply,sizeRecord] at z
    have start : step o (.next p (core w d (todo P (x::l))) c t) =
        some (.call p c t (Ask.start (fresh n) (memory w d) (reply (pair P x) ++ g))) := by
      have hn : reply (pair P x) ≠ [] := by
        intro e
        have := sizeReply (pair P x)
        rw [e,List.length_nil] at this
        omega
      unfold todo
      rw [List.flatMap_cons]
      unfold g todo
      cases e : reply (pair P x) with
      | nil => contradiction
      | cons => rfl
    have once := (Within.cons start u).trans (.cons rfl (Within.exactT z))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp only [cuts,amounts,List.flatMap_cons,List.reverse_append,List.append_assoc]
    exact once.trans (ih _ _)
end GraphRegularity.Gate.Blocks.Stream
