import Hex
namespace Steal
/-- Register references read the preceding layer. Each assignment list is
    evaluated simultaneously with any repeated outputs ORed together. -/
inductive Expr (I J : Type)
| lit (b : Bool)
| inp (x : I)
| reg (j : J)
| neg (s : Expr I J)
| both (s t : Expr I J)
| either (s t : Expr I J)
namespace Expr
variable {I J X : Type}
def eval (A : Hand I) (S : Hand J) : Expr I J → Prop
| lit b => b = true
| inp x => A x
| reg j => S j
| neg s => ¬ eval A S s
| both s t => eval A S s ∧ eval A S t
| either s t => eval A S s ∨ eval A S t

def size : Expr I J → Nat
| lit _ | inp _ | reg _ => 1
| neg s => 1 + size s
| both s t | either s t => 1 + size s + size t

def anyOf (xs : List X) (f : X → Expr I J) : Expr I J :=
  xs.foldr (fun i t => either (f i) t) (lit false)
theorem anyEval (A : Hand I) (S : Hand J) (xs : List X) (f : X → Expr I J) :
    eval A S (anyOf xs f) ↔ ∃ x, x ∈ xs ∧ eval A S (f x) := by
  induction xs with
  | nil => simp [anyOf,eval]
  | cons x xs ih =>
    change eval _ _ (either _ (anyOf xs f)) ↔ _
    rw [eval,ih]
    simp
theorem anySize (xs : List X) (f : X → Expr I J) (k : Nat) (h : ∀ i, size (f i) = k) :
    size (anyOf xs f) = xs.length*(1+k)+1 := by
  induction xs with
  | nil => simp [anyOf,size]
  | cons x xs ih =>
    change size (either (f x) (anyOf xs f)) = _
    rw [size,h,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
end Expr

abbrev Layer (I J : Type) := List (J × Expr I J)
structure Circuit (I J : Type) where
  layers : List (Layer I J)
  out : Expr I J
variable {I J : Type}
def runLayer (A : Hand I) (S : Hand J) (L : Layer I J) : Hand J := fun i =>
  ∃ e, (i,e) ∈ L ∧ e.eval A S
def Circuit.accept (c : Circuit I J) : Goal I :=
  fun A => c.out.eval A (c.layers.foldl (runLayer A) nil)
def Circuit.wins (c : Circuit I J) : Goal I :=
  fun A => ∃ Y, Sub Y A ∧ c.accept Y
def layerSize (L : Layer I J) := (L.map fun x => 1 + x.2.size).sum
def Circuit.size (c : Circuit I J) := (c.layers.map layerSize).sum + c.out.size

theorem tabulate (xs : List J) (c : Covers xs) (f : J → Expr I J) (A : Hand I) (S : Hand J) :
    runLayer A S (xs.map fun j => (j,f j)) = fun i => (f i).eval A S := by
  funext i
  apply propext
  constructor
  · rintro ⟨e,m,h⟩
    obtain ⟨j,_,eq⟩ := List.mem_map.mp m
    cases eq
    exact h
  · exact fun h => ⟨_,List.mem_map.mpr ⟨i,c i,rfl⟩,h⟩
theorem tabSize (xs : List J) (f : J → Expr I J) (k : Nat) (h : ∀ i, (f i).size = k) :
    layerSize (xs.map fun j => (j,f j)) = xs.length*(1+k) := by
  induction xs with
  | nil => simp [layerSize]
  | cons x xs ih =>
    unfold layerSize at *
    simp only [List.map_cons,List.sum_cons,h,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem repeatedSize (L : Layer I J) (m : Nat) :
    ((List.replicate m L).map layerSize).sum = m * layerSize L := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
end Steal

namespace Steal.Hex
open Expr Tile
variable {n : Nat}
abbrev Reg (n : Nat) := Bool × Bool × Cell n
abbrev Form (Q : Board n) := Expr (Tile (Blank Q)) (Reg n)
def registers (n : Nat) : List (Reg n) :=
  (cells n).flatMap fun x => [(true,true,x),(true,false,x),(false,true,x),(false,false,x)]
theorem regsAll (n : Nat) : Covers (registers n) := by
  rintro ⟨z,k,x⟩
  apply List.mem_flatMap.mpr
  exact ⟨x,allCells n x,by cases z <;> cases k <;> simp⟩
theorem regsLen (n : Nat) : (registers n).length = n*n*4 := by
  unfold registers
  rw [← lenCells]
  generalize cells n = L
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; simp; omega

def test (Q : Board n) (z k : Bool) (y : Cell n) : Form Q :=
  if h : Q y = none then inp (cell k ⟨y,h⟩) else lit (Q y == some z)
def update (Q : Board n) (j : Reg n) : Form Q :=
  let (z,k,y) := j
  either (reg j) (Expr.both (test Q z k y)
    (either (lit (start z y))
      (anyOf (cells n) fun x => Expr.both (reg (z,k,x)) (lit (edge x y)))))
def layer (Q : Board n) := (registers n).map fun j => (j,update Q j)
def goal (Q : Board n) (z k : Bool) : Form Q :=
  anyOf (cells n) fun x => Expr.both (lit (finish z x)) (reg (z,k,x))
def output (Q : Board n) : Form Q :=
  either (Expr.both (inp r) (inp b))
    (either (Expr.both (inp r) (either (goal Q true true) (goal Q true false)))
            (Expr.both (inp b) (Expr.both (goal Q false true) (goal Q false false))))
def build (Q : Board n) : Circuit (Tile (Blank Q)) (Reg n) :=
  ⟨List.replicate (n*n) (layer Q),output Q⟩

variable (Q : Board n) (A : Hand (Tile (Blank Q)))
def states (t : Nat) : Hand (Reg n) :=
  fun (z,k,y) => flood z (marks Q z (view A k)) t y
theorem testEval (z k : Bool) (y : Cell n) (S : Hand (Reg n)) :
    (test Q z k y).eval A S ↔ marks Q z (view A k) y := by
  unfold test marks
  split
  · rfl
  · simp [eval]
theorem cell_mem (x : Cell n) : x ∈ cells n := allCells _ _
theorem iteration (t : Nat) :
    (List.replicate t (layer Q)).foldl (runLayer A) nil = states Q A t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ',List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
    unfold layer
    rw [tabulate _ (regsAll _)]
    funext ⟨z,k,y⟩
    apply propext
    simp only [update,eval,testEval,anyEval,cell_mem,true_and]
    rfl

theorem goalEval (z k : Bool) :
    (goal Q z k).eval A (states Q A (n*n)) ↔ win Q z (view A k) := by
  simp only [goal,anyEval,cell_mem,true_and,eval,states,complete]
  rfl

theorem accepted : (build Q).accept A ↔ pair (win Q true) (win Q false) A := by
  unfold Circuit.accept build
  simp only [iteration,output,eval,goalEval,pair]
  have allB (P : Bool → Prop) : (∀ k, P k) ↔ P true ∧ P false :=
    ⟨fun h => ⟨h _,h _⟩,fun h k => by cases k; exact h.2; exact h.1⟩
  have exB (P : Bool → Prop) : (∃ k, P k) ↔ P true ∨ P false := by
    constructor
    · rintro ⟨_|_,h⟩ <;> first | exact .inl h | exact .inr h
    · rintro (h|h) <;> exact ⟨_,h⟩
  rw [allB,exB]

theorem implements : (build Q).wins = pair (win Q true) (win Q false) := by
  funext S
  apply propext
  constructor
  · rintro ⟨Y,s,a⟩
    exact pairUp (winUp Q true) (winUp Q false) s ((accepted Q Y).mp a)
  · exact fun a => ⟨S,fun _ h => h,(accepted Q S).mpr a⟩

theorem updateSize (j : Reg n) : (update Q j).size = n*n*4 + 7 := by
  rcases j with ⟨z,k,y⟩
  have h : (test Q z k y).size = 1 := by unfold test; split <;> rfl
  simp only [update,size,h]
  rw [anySize _ _ 3 (fun _ => rfl),lenCells]
  omega
theorem goalSize (z k : Bool) : (goal Q z k).size = n*n*4+1 := by
  unfold goal
  rw [anySize _ _ 3 (fun _ => rfl),lenCells]
theorem outSize : (output Q).size = 16*(n*n)+15 := by
  simp only [output,size,goalSize]
  omega

def circuitCost (N : Nat) := N * (N*4*(1+(N*4+7))) + (16*N+15)
theorem buildSize : (build Q).size = circuitCost (n*n) := by
  unfold Circuit.size build
  simp only [repeatedSize,outSize,layer]
  rw [tabSize _ _ _ (updateSize Q),regsLen]
  rfl

def inputs (Q : Board n) := Tile.r :: Tile.b ::
  (blanks Q).map (Tile.cell false) ++ (blanks Q).map (Tile.cell true)
theorem inputCount : (inputs Q).length = 2*(blanks Q).length+2 := by
  simp [inputs]; omega

theorem theorem15 (external : HexTheorem) (pos : 0 < n) :
    Covers (inputs Q) ∧ (inputs Q).length ≤ 2*(n*n)+2 ∧
    (build Q).size = circuitCost (n*n) ∧
    Dual (build Q).wins (build Q).wins ∧
    (∃ x, Winning (build Q).wins x) ∧
    ∀ x, Optimal (build Q).wins x → (x ≠ Tile.b ↔ decision Q) := by
  rw [implements]
  have d := winDual external Q pos
  refine ⟨listTiles _ (allBlanks Q),?_,buildSize Q,lemma23 d,
    pairFirst _ (allBlanks Q) (winUp _ _) (winUp _ _) d,
    decodeHex _ (allBlanks Q) (winUp _ _) (winUp _ _) d⟩
  rw [inputCount]
  have := lenBlanks Q
  omega
end Steal.Hex
