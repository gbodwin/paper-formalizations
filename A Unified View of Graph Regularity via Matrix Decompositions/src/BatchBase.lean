import PackPort
namespace GraphRegularity.Gate.Batch
open Machine PositiveSelector NotesBridge SelectorRun
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
structure Frame where
  n : ℕ
  w : ℕ
  twice : ℕ
  m : Store
  grid : Rows
  pos : List ℕ
  out : Rows
  calls : ℕ
inductive Task (α : Type) where
  | run (s : α)
  | done (f : Frame)
structure Worker (α : Type) where
  start : Frame → α
  tick : α → Option (Task α)
variable {α : Type}
def next (u : Worker α) : Task α → Option (Task α)
  | .run x => u.tick x
  | .done _ => none
def Executes (u : Worker α) (k : ℕ) (f g : Frame) :=
  Within (next u) k (.run (u.start f)) (.done g)
def dim (z : Bool) (f : Frame) := if z then f.w else f.n
def setDim (z : Bool) (f : Frame) (k : ℕ) :=
  if z then {f with w := k} else {f with n := k}
inductive Layer (α : Type) where
  | copy (f : Frame) (k j : ℕ)
  | ready (f : Frame) (k i : ℕ)
  | work (k : ℕ) (x : Task α)
  | clear (f : Frame) (i : ℕ)
def loop (z : Bool) (u : Worker α) : Worker (Layer α) where
  start f := .copy f 0 0
  tick
    | .copy f k j =>
      match dim z f with
      | 0 => some (.run (.ready (setDim z f k) j 0))
      | v+1 => some (.run (.copy (setDim z f v) (k+1) (j+1)))
    | .ready f 0 i => some (.run (.clear f i))
    | .ready f (k+1) i =>
      some (.run (.work k (.run (u.start {f with pos:=i::f.pos}))))
    | .work k x =>
      match next u x with
      | some y => some (.run (.work k y))
      | none => match x with
        | .done f => match f.pos with
          | i::p => some (.run (.ready {f with pos:=p} k (i+1)))
          | [] => none
        | _ => none
    | .clear f (i+1) => some (.run (.clear f i))
    | .clear f 0 => some (.done f)
variable (z : Bool) (u : Worker α)
theorem copyT (f : Frame) (m k j : ℕ) :
    Within (next (loop z u)) (m+1) (.run (.copy (setDim z f m) k j))
      (.run (.ready (setDim z f (m+k)) (m+j) 0)) := by
  induction m generalizing k j with
  | zero => simp only [Nat.zero_add];cases z <;> exact .one rfl
  | succ m ih =>
    rw [Nat.succ_add m k,Nat.succ_add m j]
    refine .cons ?_ (ih (k+1) (j+1))
    cases z <;> rfl
theorem clearT (f : Frame) (i : ℕ) :
    Within (next (loop z u)) (i+1) (.run (.clear f i)) (.done f) := by
  induction i with
  | zero => exact .one rfl
  | succ _ ih => exact .cons rfl ih
def time (m k : ℕ) := m+1+(m*(k+1+1)+(m+1+1))
end GraphRegularity.Gate.Batch
