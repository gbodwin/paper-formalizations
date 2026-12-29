import PublicGoods.InitialCalls
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy Economy.Transport
variable {n k : ℕ}

/-- A legal execution may choose an admissible response separately at each request. -/
inductive Follows : Program → Bool → ℕ → Prop where
  | halt (b) : Follows (.halt b) b 0
  | ask {X : Type} {q : Request X} {f : X → Program} {b : Bool} {c : ℕ} (v : X)
      (rest : Follows (f v) b c) : Follows (.ask q f) b (c+1)
  | yes {r s : ℝ} {f : r < s → Program} {g : ¬ r < s → Program} {b : Bool} {c : ℕ}
      (h : r < s) (rest : Follows (f h) b c) : Follows (.branch r s f g) b c
  | no {r s : ℝ} {f : r < s → Program} {g : ¬ r < s → Program} {b : Bool} {c : ℕ}
      (h : ¬r < s) (rest : Follows (g h) b c) : Follows (.branch r s f g) b c

structure Count where
  answer : Bool
  calls : ℕ
  deriving Repr

def charge (r : Count) (q : ℕ) : Count := ⟨r.answer,r.calls+q⟩

abbrev Buffer (n : ℕ) := Vector (Vector ℚ n) n

def store (w : MatrixQ n) : Buffer n :=
  Vector.ofFn fun i => Vector.ofFn (w i)

def loadMatrix (u : Buffer n) : MatrixQ n := fun i j => (u.get i).get j

def priceBuffer (D : Data n k) (ids : List (Fin n)) (x : QV n) : Buffer n :=
  match (eliminate (List.finRange (n*n)) (grid D ids x)).find? (fun r => decide (r.row.bias ≤ 0)) with
  | some t => store t.tag
  | none => store 0

theorem load_store (w : MatrixQ n) : loadMatrix (store w) = w := by
  ext i j
  simp [loadMatrix,store,Vector.get]
  rfl

theorem priceBuffer_eq (D : Data n k) (ids : List (Fin n)) (x : QV n) :
    loadMatrix (priceBuffer D ids x) = pricesQ D ids x := by
  unfold priceBuffer pricesQ dualQ pick
  cases (eliminate (List.finRange (n*n)) (grid D ids x)).find? (fun r => decide (r.row.bias ≤ 0)) <;>
    exact load_store _

def storedPack (D : Data n k) (ids : List (Fin n)) (x : QV n) : ℚ × QV n :=
  let vals := Vector.ofFn x
  let buf := priceBuffer D ids vals.get
  packQ ids (loadMatrix buf) vals.get

theorem storedPack_eq (D : Data n k) (ids : List (Fin n)) (x : QV n) :
    storedPack D ids x = packQ ids (pricesQ D ids x) x := by
  have e : (Vector.ofFn x).get = x := by ext i; simp [Vector.get]; rfl
  simp only [storedPack,e,priceBuffer_eq]

def iterate (D : Data n k) (a : QV n) : ℕ → List (Fin n) → Count
  | 0, _ => ⟨true,0⟩
  | m+1, ids =>
    let g := stage D a a ids
    if 0 < g.value then ⟨false,1⟩
    else
      let r := storedPack D ids g.point
      if 0 < r.1 then charge (iterate D a m (nextIds r.2)) 3
      else ⟨true,3⟩

def batchQ [NeZero n] (D : Data n k) (a : QV n) : Count :=
  if floorQ D a < 0 then ⟨false,1⟩
  else if 0 < (Exact.gain D a (List.finRange n)).value then ⟨false,2⟩
  else charge (iterate D a n (List.finRange n)) 2

def validatedBatch [NeZero n] (D : Data n k) (a : QV n) : Option Count :=
  if feasibleQ a ∧ Valid D then some (batchQ D a) else none

theorem iterate_bound (D : Data n k) (a : QV n) (m : ℕ) (ids : List (Fin n)) :
    (iterate D a m ids).calls ≤ 3*m := by
  induction m generalizing ids with
  | zero => simp [iterate]
  | succ m ih =>
    rw [iterate,Nat.mul_succ]
    dsimp only
    split
    · dsimp; omega
    split
    · exact Nat.add_le_add_right (ih _) _
    dsimp; omega

theorem batchQ_bound [NeZero n] (D : Data n k) (a : QV n) :
    (batchQ D a).calls ≤ 3*n+2 := by
  unfold batchQ
  split
  · dsimp; omega
  split
  · dsimp; omega
  exact Nat.add_le_add_right (iterate_bound _ _ _ _) _

end PublicGoods.Exact
