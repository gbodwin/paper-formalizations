import NotesBridgeCost

/-! Executable selector with a word-operation budget. The second component
counts a concrete schedule, with padding on short branches. A list-cell test,
construction, projection, indexed access, integer or rational arithmetic
operation, comparison, or Boolean test is one primitive. Fixed-size tuples,
pattern matches and closure creation use constant slots. Budget bookkeeping
itself is instrumentation. LP calls are counted separately. -/
open GraphRegularity GraphRegularity.PositiveSelector
namespace SelectorRun

abbrev Run (α : Type) := α × ℕ
variable {α β : Type} {n : ℕ}

/-- Simple map for a projection or a constructor of at most four fields.
The ten slots include case split, projection, application, construction,
cons and recursion. No nonconstant-cost callback is used with this map. -/
def collect (f : α → β) : List α → Run (List β)
  | [] => ([],1)
  | x::xs =>
    let t := collect f xs
    (f x :: t.1, t.2+10)

theorem collect_eq (f : α → β) (xs : List α) :
    collect f xs = (xs.map f, 10*xs.length+1) := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih => simp [collect,ih,Nat.mul_add]

def cat (ys : List α) : List α → Run (List α)
  | [] => (ys,1)
  | x::xs =>
    let t := cat ys xs
    (x::t.1,t.2+4)

theorem cat_eq (ys xs : List α) :
    cat ys xs = (xs ++ ys,4*xs.length+1) := by
  induction xs with
  | nil => simp [cat]
  | cons x xs ih => simp [cat,ih,Nat.mul_add]

def cross (ys : List β) : List α → Run (List (α × β))
  | [] => ([],1)
  | x::xs =>
    let s := collect (fun y => (x,y)) ys
    let t := cross ys xs
    let u := cat t.1 s.1
    (u.1,s.2+t.2+u.2+6)

theorem cross_eq (ys : List β) (xs : List α) :
    cross ys xs = (xs ×ˢ ys, xs.length*(14*ys.length+8)+1) := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    simp only [cross,collect_eq,ih,cat_eq,List.product_cons,List.length_cons,
      List.length_map,Prod.mk.injEq,true_and]
    ring

def nums (a : ℕ) : ℕ → Run (List ℕ)
  | 0 => ([],1)
  | m+1 =>
    let t := nums (a+1) m
    (a::t.1,t.2+5)

theorem nums_eq (a m : ℕ) : nums a m = (List.range' a m,5*m+1) := by
  induction m generalizing a with
  | zero => simp [nums]
  | succ m ih => simp [nums,ih,List.range'_succ,Nat.mul_add]

def ids : (m : ℕ) → Run (List (Fin m))
  | 0 => ([],1)
  | m+1 =>
    let t := ids m
    let u := collect Fin.succ t.1
    (0::u.1,t.2+u.2+4)

theorem ids_eq (m : ℕ) : ids m = (List.finRange m,5*m^2+1) := by
  induction m with
  | zero => simp [ids]
  | succ m ih =>
    simp only [ids,ih,collect_eq,List.finRange_succ,List.length_finRange,
      Prod.mk.injEq,true_and]
    ring

def requestCost (n w : ℕ) := 5*w+1 + (5*n^2+1) + (w*(14*w+8)+1) +
  (n*(14*n+8)+1) + (w^2*(14*n^2+8)+1) + (10*(w^2*n^2)+1) + 10

def makeRequests (n w : ℕ) : Run (List (Guess n)) :=
  let a := nums 1 w
  let b := ids n
  let x := cross a.1 a.1
  let y := cross b.1 b.1
  let z := cross y.1 x.1
  let g := collect (fun p => Guess.mk p.1.1 p.1.2 p.2.1 p.2.2) z.1
  (g.1,a.2+b.2+x.2+y.2+z.2+g.2+10)

theorem requests_eq (d : Fin n → ℕ) :
    makeRequests n (W d) = (requests d,requestCost n (W d)) := by
  simp only [makeRequests,requests,nums_eq,ids_eq,cross_eq,collect_eq,List.length_product,
    List.length_range',List.length_finRange,requestCost,pow_two]

/-- Traverse the entire tail. This gives a fixed count for all equality tests. -/
def has (a : ℚ) : List ℚ → Run Bool
  | [] => (false,1)
  | x::xs =>
    let t := has a xs
    (decide (x=a) || t.1,t.2+6)

theorem has_eq (a : ℚ) (xs : List ℚ) :
    has a xs = (decide (a ∈ xs),6*xs.length+1) := by
  induction xs with
  | nil => simp [has]
  | cons x xs ih =>
    simp [has,ih,Nat.mul_add,eq_comm]

/-- The rightmost copy survives, matching List.dedup. -/
def unique : List ℚ → Run (List ℚ)
  | [] => ([],1)
  | x::xs =>
    let r := has x xs
    let t := unique xs
    (if r.1 then t.1 else x::t.1,t.2+r.2+5)

theorem unique_eq (xs : List ℚ) :
    unique xs = (xs.dedup,3*xs.length^2+3*xs.length+1) := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    simp only [unique,has_eq,ih,List.dedup_cons,decide_eq_true_eq,List.length_cons,
      Prod.mk.injEq,true_and]
    ring

def positive : List ℚ → Run (List ℚ)
  | [] => ([],1)
  | x::xs =>
    let t := positive xs
    (if 0 < x then x::t.1 else t.1,t.2+6)

theorem positive_eq (xs : List ℚ) :
    positive xs = (xs.filter (fun t => decide (0 < t)),6*xs.length+1) := by
  induction xs with
  | nil => simp [positive]
  | cons x xs ih => simp [positive,ih,List.filter_cons,Nat.mul_add]

/-- Threshold masks remain closures, so every query to a mask below
is charged for an indexed lookup and a rational comparison. -/
def makeCuts (P : Point n) : Run (List (Pair n)) :=
  let u := ids n
  let x := collect P.x u.1
  let y := collect P.y u.1
  let z := cat y.1 x.1
  let a := unique z.1
  let b := positive a.1
  let c := collect (fun t => ((fun i => decide (t ≤ P.x i)),(fun j => decide (t ≤ P.y j)))) b.1
  (c.1,u.2+x.2+y.2+z.2+a.2+b.2+c.2+12)

def cutsCost (n : ℕ) := 5*n^2+1 + (10*n+1)+(10*n+1)+(4*n+1) +
    (3*(2*n)^2+3*(2*n)+1)+(6*(2*n)+1)+(10*(2*n)+1)+12

theorem cuts_ok (P : Point n) :
    (makeCuts P).1 = cuts P ∧ (makeCuts P).2 ≤ cutsCost n ∧ (cuts P).length ≤ 2*n := by
  let l := rawLevels P
  have len : l.length = 2*n := by simp [l,rawLevels,two_mul]
  have a := (List.dedup_sublist l).length_le.trans_eq len
  have b := (List.length_filter_le (fun t => decide (0 < t)) l.dedup).trans a
  unfold l rawLevels at a b
  simp only [makeCuts,ids_eq,collect_eq,cat_eq,unique_eq,positive_eq,PositiveSelector.cuts,
    rawLevels,cutsCost,List.length_map,List.length_finRange,List.length_append]
  rw [show n+n = 2*n by omega]
  exact ⟨trivial,by omega,b⟩

/-- One LP invocation. Reserve 32 slots per scalar in the dense matrix,
right side, objective and reply. This allows a single materialization of
the fixed formulas LP.coeff, LP.rhs, LP.obj and copying the solution.
All work internal to the optimizer is excluded. -/
def marshal (n : ℕ) :=
  let r := 4*n+3*n^2+4
  let k := 2*n+n^2
  32*(r*k+r+k+k+1)

def one (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :
    Run (List (Pair n)) :=
  match solve A d g with
  | none => ([],marshal n)
  | some P =>
    let c := makeCuts P
    (c.1,marshal n+c.2)

theorem one_ok (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :
    (one solve A d g).1 = branch solve A d g ∧
    (one solve A d g).2 ≤ marshal n+cutsCost n ∧
    (one solve A d g).1.length ≤ 2*n := by
  unfold one branch
  cases solve A d g with
  | none => simp
  | some P =>
    obtain ⟨e,c,l⟩ := cuts_ok P
    simp only [e]
    exact ⟨trivial,Nat.add_le_add_left c _,l⟩

structure Batch (n : ℕ) where
  masks : List (Pair n)
  work : ℕ
  queries : ℕ

def gather (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) :
    List (Guess n) → Batch n
  | [] => ⟨[],1,0⟩
  | g :: gs =>
    let x := one solve A d g
    let y := gather solve A d gs
    let z := cat y.masks x.1
    ⟨z.1,x.2 + y.work + z.2 + 8,y.queries+1⟩

def branchCost (n : ℕ) := marshal n + cutsCost n + (4*(2*n)+1) + 8

theorem gather_ok (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) (gs : List (Guess n)) :
    (gather solve A d gs).masks = gs.flatMap (branch solve A d) ∧
    (gather solve A d gs).work ≤ gs.length*branchCost n+1 ∧
    (gather solve A d gs).queries = gs.length := by
  induction gs with
  | nil => simp [gather]
  | cons g gs ih =>
    obtain ⟨e,c,l⟩ := one_ok solve A d g
    obtain ⟨r,t,q⟩ := ih
    simp only [gather,cat_eq,List.flatMap_cons,List.length_cons,add_mul,one_mul]
    refine ⟨by rw [e,r],?_,by rw [q]⟩
    unfold branchCost at t ⊢
    omega
end SelectorRun
