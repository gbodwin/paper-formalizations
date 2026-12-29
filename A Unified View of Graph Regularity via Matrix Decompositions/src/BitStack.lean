import OccIndex

/-! Finite control. The natural numbers in configurations are unary stacks
over a one-symbol alphabet. Only empty tests, push and pop occur in step. -/
namespace GraphRegularity.Occ.Stack
abbrev Tape := List (Option Bool)
def row (x : List Bool) : Tape := x.map some ++ [none]
def tape (xs : List (List Bool)) : Tape := xs.flatMap row

inductive Mode where
  | read (ok : Bool)
  | drain (keep : Bool)
  | reset
  | stop
deriving DecidableEq, Repr

structure State where
  pc : Mode
  input : Tape
  buffer : List Bool
  before : ℕ
  spent : ℕ
  out : Tape
deriving DecidableEq, Repr

/-- One synchronous transition on five stacks. The two unary stacks keep
track of the row index. The output stack holds rows in reverse class order. -/
def step : State → State
  | ⟨.read _,[],buf,k,j,o⟩ => ⟨.stop,[],buf,k,j,o⟩
  | ⟨.read ok,none::r,buf,k,j,o⟩ =>
    ⟨.drain ok,r,buf,k,j,if ok then none::o else o⟩
  | ⟨.read ok,some b::r,buf,k+1,j,o⟩ =>
    ⟨.read ok,r,b::buf,k,j+1,o⟩
  | ⟨.read ok,some b::r,buf,0,j,o⟩ =>
    ⟨.read (ok && !b),r,b::buf,0,j,o⟩
  | ⟨.drain keep,r,b::buf,k,j,o⟩ =>
    ⟨.drain keep,r,buf,k,j,if keep then some b::o else o⟩
  | ⟨.drain _,r,[],k,j,o⟩ => ⟨.reset,r,[],k,j,o⟩
  | ⟨.reset,r,buf,k,j+1,o⟩ => ⟨.reset,r,buf,k+1,j,o⟩
  | ⟨.reset,r,buf,k,0,o⟩ => ⟨.read true,r,buf,k+1,0,o⟩
  | ⟨.stop,r,buf,k,j,o⟩ => ⟨.stop,r,buf,k,j,o⟩

def start (r : Tape) : State := ⟨.read true,r,[],1,0,[]⟩

theorem prefixRun (x buf : List Bool) (r o : Tape) (j : ℕ) :
    step^[x.length] ⟨.read true,x.map some ++ r,buf,x.length,j,o⟩ =
      ⟨.read true,r,x.reverse ++ buf,0,j+x.length,o⟩ := by
  induction x generalizing buf j with
  | nil => simp
  | cons b x ih =>
    simp only [List.length_cons,List.map_cons,List.cons_append,Function.iterate_succ_apply,step,
      ih,List.reverse_cons,List.append_assoc]
    congr 1
    omega

theorem suffixRun (x buf : List Bool) (r o : Tape) (j : ℕ) (ok : Bool) :
    step^[x.length] ⟨.read ok,x.map some ++ r,buf,0,j,o⟩ =
      ⟨.read (ok && !(x.contains true)),r,x.reverse ++ buf,0,j,o⟩ := by
  induction x generalizing buf ok with
  | nil => simp
  | cons b x ih =>
    simp only [List.length_cons,List.map_cons,List.cons_append,Function.iterate_succ_apply,step,
      ih,List.reverse_cons,List.append_assoc]
    cases b <;> simp

theorem drainRun (buf : List Bool) (r o : Tape) (j : ℕ) (ok : Bool) :
    step^[buf.length] ⟨.drain ok,r,buf,0,j,o⟩ =
      ⟨.drain ok,r,[],0,j,if ok then buf.reverse.map some ++ o else o⟩ := by
  induction buf generalizing o with
  | nil => cases ok <;> simp
  | cons b t ih =>
    rw [List.length_cons,Function.iterate_succ_apply,step,ih]
    cases ok <;> simp

theorem resetRun (r o : Tape) (k j : ℕ) :
    step^[j] ⟨.reset,r,[],k,j,o⟩ = ⟨.reset,r,[],k+j,0,o⟩ := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,step,ih]
    congr 1
    omega

end GraphRegularity.Occ.Stack
