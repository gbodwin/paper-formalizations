import CompactTable
namespace GraphRegularity.Gate.Compact
open Machine Addr
variable {n w b : ℕ}
def matrix (A : MatrixQ n) := (List.finRange n).flatMap fun i => Addr.row (fun j => A (i,j))
theorem matrix_eq (A : MatrixQ n) (w : ℕ) : table w (matrix A) = mcode w A := by
  rw [matrix,table,List.flatMap_assoc,List.flatMap_def];rfl
theorem matrix_len (A : MatrixQ n) : (matrix A).length = n*n := by
  have h (l : List (Fin n)) : (l.flatMap fun i => Addr.row (fun j => A (i,j))).length = l.length*n := by
    induction l with
    | nil => simp
    | cons _ _ ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [Addr.row,add_comm]
  rw [matrix,h,List.length_finRange]
theorem matrix_fit (A : MatrixQ n) (h : WL.Sized b A) {K : ℕ} (l : b ≤ K) :
    ∀ x ∈ matrix A, Fits (K+1) (rep x) := by
  intro x hx
  obtain ⟨i,_,v⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
  exact fits_bits ((h (i,j)).mono l)

inductive PairState (α : Type) where
  | first (n : ℕ) (m : Store) (s : State)
  | second (n : ℕ) (h : Store) (s : State)
  | wipe (n w : ℕ) (h m : Store)
  | run (a : α)
variable {α : Type}
def next (init : ℕ → Store → Store → α) (f : α → Option α) : PairState α → Option (PairState α)
  | .first n m s =>
    match step s with
    | some t => some (.first n m t)
    | none => match s with
      | .done w h => some (.second n h (.next w m []))
      | _ => none
  | .second n h s =>
    match step s with
    | some t => some (.second n h t)
    | none => match s with
      | .done w m => some (.wipe n w h m)
      | _ => none
  | .wipe n (w+1) h m => some (.wipe n w h m)
  | .wipe n 0 h m => some (.run (init n h m))
  | .run s => (f s).map .run
def pair (α : Type) (n w : ℕ) (h m : Store) := PairState.first (α:=α) n m (.next w h [])
def charge (n k w : ℕ) := time k w+(time (n*n) w+(w+1+1)+1)
theorem clear (init : ℕ → Store → Store → α) (f : α → Option α) (n w : ℕ) (h m : Store) :
    Within (next init f) (w+1) (.wipe n w h m) (.run (init n h m)) := by
  induction w with
  | zero => exact .one rfl
  | succ _ ih => exact .cons rfl ih
theorem prepare (init : ℕ → Store → Store → α) (f : α → Option α)
    (xs : List ℚ) (A : MatrixQ n) (h : ∀ x ∈ xs, Fits w (rep x))
    (t : ∀ x ∈ matrix A, Fits w (rep x)) :
    Within (next init f) (charge n xs.length w) (pair α n w (pack xs) (pack (matrix A)))
      (.run (init n (table w xs) (mcode w A))) := by
  have u := (execute xs h).lift (g:=next init f) (.first n (pack (matrix A)))
    (by intro i j e;simp only [next,e])
  have v := (execute _ t).lift (g:=next init f) (.second n (table w xs))
    (by intro i j e;simp only [next,e])
  rw [matrix_eq,matrix_len] at v
  exact u.trans (.cons rfl (v.trans (.cons rfl (clear _ _ _ _ _ _))))
end GraphRegularity.Gate.Compact
