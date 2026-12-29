import BitStack

namespace GraphRegularity.Occ.Stack.Tr
inductive Phase where
  | next
  | head
  | tail
  | back
  | stop
deriving DecidableEq, Repr

structure Config where
  pc : Phase
  input : Tape
  saved : Tape
  out : Tape
deriving DecidableEq, Repr

def move : Config → Config
  | ⟨.next,some b::p,r,o⟩ => ⟨.head,some b::p,r,o⟩
  | ⟨.next,p,r,o⟩ => ⟨.stop,p,r,o⟩
  | ⟨.head,some b::p,r,o⟩ => ⟨.tail,p,r,some b::o⟩
  | ⟨.head,[],r,o⟩ => ⟨.back,[],r,none::o⟩
  | ⟨.tail,some b::p,r,o⟩ => ⟨.tail,p,some b::r,o⟩
  | ⟨.tail,none::p,r,o⟩ => ⟨.head,p,none::r,o⟩
  | ⟨.back,p,b::r,o⟩ => ⟨.back,b::p,r,o⟩
  | ⟨.back,p,[],o⟩ => ⟨.next,p,[],o⟩
  | s => s

variable {I : Type}
abbrev Attr (I : Type) := I → Bool
def packed (fs : List (Attr I)) (is : List I) := tape (fs.map fun f => is.map f)
def signature (fs : List (Attr I)) (i : I) := fs.map fun f => f i

theorem backRun (p r o : Tape) :
    move^[r.length] ⟨.back,p,r,o⟩ = ⟨.back,r.reverse ++ p,[],o⟩ := by
  induction r generalizing p with
  | nil => simp
  | cons a r ih => rw [List.length_cons,Function.iterate_succ_apply,move,ih]; simp

theorem tailRun (p r o : Tape) (bs : List Bool) :
    move^[bs.length+1] ⟨.tail,row bs ++ p,r,o⟩ =
      ⟨.head,p,(row bs).reverse ++ r,o⟩ := by
  induction bs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    refine (ih (some b::r)).trans ?_
    simp [row]

theorem headRun (fs : List (Attr I)) (i : I) (is : List I) (r o : Tape) :
    move^[fs.length * (is.length+2)] ⟨.head,packed fs (i::is),r,o⟩ =
      ⟨.head,[],(packed fs is).reverse ++ r,(signature fs i).reverse.map some ++ o⟩ := by
  induction fs generalizing r o with
  | nil => simp [packed,signature,tape]
  | cons f fs ih =>
    have a : packed (f::fs) (i::is) = some (f i)::(row (is.map f) ++ packed fs (i::is)) := by
      simp [packed,tape,row]
    have t := tailRun (packed fs (i::is)) r (some (f i)::o) (is.map f)
    rw [List.length_map] at t
    rw [List.length_cons,Nat.succ_mul,Function.iterate_add_apply,a,Function.iterate_succ_apply,
      move,t,ih]
    simp [packed,tape,signature]

theorem packedLen (fs : List (Attr I)) (is : List I) :
    (packed fs is).length = fs.length*(is.length+1) := by
  induction fs with
  | nil => simp [packed,tape]
  | cons f fs ih =>
    have a : packed (f::fs) is = row (is.map f) ++ packed fs is := by simp [packed,tape]
    rw [a,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [row,add_comm]

end GraphRegularity.Occ.Stack.Tr
