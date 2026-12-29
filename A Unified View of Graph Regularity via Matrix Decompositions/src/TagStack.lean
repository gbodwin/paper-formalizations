import BitStack

namespace GraphRegularity.Occ.Stack.Tag
inductive Phase where
  | copy
  | next
  | cmp (ok : Bool)
  | restore
  | discard
  | rewind
  | flush
  | stop
deriving DecidableEq, Repr

structure Config where
  pc : Phase
  pending : Tape
  reference : Tape
  saved : Tape
  tmp : List Bool
  out : Tape
deriving DecidableEq, Repr

/-- The input and output share a stack with the saved prefix of the reference.
Only the top symbol or an empty test on each of five stacks is visible. -/
def move : Config → Config
  | ⟨.copy,p,c,b::r,t,o⟩ => ⟨.copy,b::p,b::c,r,t,o⟩
  | ⟨.copy,p,c,[],t,o⟩ => ⟨.next,p,c,[],t,o⟩
  | ⟨.next,[],c,r,t,o⟩ => ⟨.flush,[],c,r,t,o⟩
  | ⟨.next,b::p,c,r,t,o⟩ => ⟨.cmp true,b::p,c,r,t,o⟩
  | ⟨.cmp _,p,[],r,t,o⟩ => ⟨.discard,p,[],r,t,none::o⟩
  | ⟨.cmp ok,some a::p,some b::c,r,t,o⟩ =>
      ⟨.cmp (ok && (a == b)),p,c,some b::r,a::t,o⟩
  | ⟨.cmp ok,p,none::c,r,t,o⟩ => ⟨.restore,p,c,none::r,t,some ok::o⟩
  | ⟨.restore,p,c,r,b::t,o⟩ => ⟨.restore,some b::p,c,r,t,o⟩
  | ⟨.restore,p,c,r,[],o⟩ => ⟨.cmp true,p,c,r,[],o⟩
  | ⟨.discard,some _::p,c,r,t,o⟩ => ⟨.discard,p,c,r,t,o⟩
  | ⟨.discard,none::p,c,r,t,o⟩ => ⟨.rewind,p,c,r,t,o⟩
  | ⟨.rewind,p,c,b::r,t,o⟩ => ⟨.rewind,p,b::c,r,t,o⟩
  | ⟨.rewind,p,c,[],t,o⟩ => ⟨.next,p,c,[],t,o⟩
  | ⟨.flush,p,c,r,t,b::o⟩ => ⟨.flush,p,c,b::r,t,o⟩
  | ⟨.flush,p,c,r,t,[]⟩ => ⟨.stop,p,c,r,t,[]⟩
  | s => s

def beginOn (r : Tape) : Config := ⟨.copy,[],[],r,[],[]⟩

theorem copyRun (p c r : Tape) :
    move^[r.length] ⟨.copy,p,c,r,[],[]⟩ =
      ⟨.copy,r.reverse ++ p,r.reverse ++ c,[],[],[]⟩ := by
  induction r generalizing p c with
  | nil => simp
  | cons a r ih => rw [List.length_cons,Function.iterate_succ_apply,move,ih]; simp

theorem rewindRun (p c r o : Tape) :
    move^[r.length] ⟨.rewind,p,c,r,[],o⟩ =
      ⟨.rewind,p,r.reverse ++ c,[],[],o⟩ := by
  induction r generalizing c with
  | nil => simp
  | cons a r ih => rw [List.length_cons,Function.iterate_succ_apply,move,ih]; simp

theorem flushRun (c r o : Tape) :
    move^[o.length] ⟨.flush,[],c,r,[],o⟩ =
      ⟨.flush,[],c,o.reverse ++ r,[],[]⟩ := by
  induction o generalizing r with
  | nil => simp
  | cons a r ih => rw [List.length_cons,Function.iterate_succ_apply,move,ih]; simp

theorem restoreRun (p c r o : Tape) (t : List Bool) :
    move^[t.length] ⟨.restore,p,c,r,t,o⟩ =
      ⟨.restore,t.reverse.map some ++ p,c,r,[],o⟩ := by
  induction t generalizing p with
  | nil => simp
  | cons a r ih => rw [List.length_cons,Function.iterate_succ_apply,move,ih]; simp

theorem discardRun (p r o : Tape) (x : List Bool) :
    move^[x.length] ⟨.discard,row x ++ p,[],r,[],o⟩ =
      ⟨.discard,none::p,[],r,[],o⟩ := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.length_cons,Function.iterate_succ_apply]; exact ih

theorem cmpRun (p c r o : Tape) (t x y : List Bool) (ok : Bool) (h : x.length = y.length) :
    move^[x.length] ⟨.cmp ok,row x ++ p,row y ++ c,r,t,o⟩ =
      ⟨.cmp (ok && decide (x=y)),none::p,none::c,y.reverse.map some ++ r,x.reverse ++ t,o⟩ := by
  induction x generalizing y r t ok with
  | nil => have : y = [] := by simpa using h.symm
           subst y; simp [row]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [List.length_cons,Function.iterate_succ_apply]
      have g := ih (some b::r) (a::t) y (ok && (a == b)) (by simpa using h)
      refine g.trans ?_
      cases a <;> cases b <;> simp
end GraphRegularity.Occ.Stack.Tag
