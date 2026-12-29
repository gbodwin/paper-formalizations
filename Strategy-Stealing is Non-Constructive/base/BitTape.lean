import Width
/-! Bit tapes and two-track table access. All data-dependent loops move
one bit at a time. A unary work word is a string of marks, delimited
by the blank of its own tape. The output uses false delimiters. -/
namespace Steal.Code.Tapes

def marks (n : Nat) : Bits := List.replicate n true
@[simp] theorem marksLen (n : Nat) : (marks n).length = n := List.length_replicate
theorem marksInc (n : Nat) : marks (n+1) = true :: marks n := List.replicate_succ

def stream (xs : List Nat) : Bits := xs.flatMap fun x => marks x ++ [false]
def header : Bits → Bits × Bits
| [] => ([],[])
| false::xs => ([],xs)
| true::xs => let (p,q) := header xs; (true::p,q)
theorem parse (n : Nat) (xs : Bits) : header (marks n ++ false::xs) = (marks n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [marksInc,List.cons_append,header,ih]

def equal : Bits → Bits → Bool
| [],ys => ys.isEmpty
| _::_,[] => false
| _::xs,_::ys => equal xs ys
def less : Bits → Bits → Bool
| _,[] => false
| [],_::_ => true
| _::xs,_::ys => less xs ys
theorem equal_ok (i j : Nat) : equal (marks i) (marks j) = (i == j) := by
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j => simp [marksInc,equal,ih]
theorem less_ok (i j : Nat) : less (marks i) (marks j) = decide (i < j) := by
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j => simp [marksInc,less,ih]

def skip : Bits → Bits → Bits
| [],d => d
| _::xs,d => skip xs d.tail.tail
def rows (w : Bits) : Bits → Bits → Bits
| [],d => d
| _::xs,d => rows w xs (skip w d)
theorem skip_eq (i : Nat) (d : Bits) :
    skip (marks i) d = d.drop (i*2) := by
  induction i generalizing d with
  | zero => rfl
  | succ i ih =>
    rw [marksInc,skip,ih,← List.drop_one,← List.drop_one,List.drop_drop,
        List.drop_drop,Nat.succ_mul,Nat.add_comm]; congr 1; omega
theorem rows_eq (n i : Nat) (d : Bits) :
    rows (marks n) (marks i) d = d.drop (i*(n*2)) := by
  induction i generalizing d with
  | zero => simp [marks,rows]
  | succ i ih =>
    rw [marksInc,rows,skip_eq,ih,List.drop_drop,Nat.succ_mul,Nat.add_comm]

def data (a : Table) := (List.finRange a.n).flatMap fun i =>
    (List.finRange a.n).flatMap fun j => [a.data i j == 1,a.data i j == 2]
theorem parse_table (a : Table) : header a.bits = (marks a.n,data a) :=
  parse a.n (data a)

theorem flatten_len {X : Type} (xs : List X) (f : X → Bits) (k : Nat)
    (h : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem seek {n : Nat} (f : Fin n → Bits) (k : Nat) (h : ∀ x, (f x).length = k)
    (i : Fin n) (tail : Bits) :
    ∃ rest, (((List.finRange n).flatMap f) ++ tail).drop (i.val*k) = f i ++ rest := by
  let L := List.finRange n
  have eq : L = L.take i.val ++ i :: L.drop (i.val+1) := by
    have lt : i.val < L.length := by simp [L]
    have g : L[i.val] = i := by apply Fin.ext; simp [L]
    conv => lhs; rw [← List.take_append_drop i.val L, List.drop_eq_getElem_cons lt,g]
  have len : ((L.take i.val).flatMap f).length = i.val*k := by
    rw [flatten_len _ _ _ h,List.length_take]
    simp [L,Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  change ∃ rest, (L.flatMap f ++ tail).drop _ = _
  refine ⟨(L.drop (i.val+1)).flatMap f ++ tail,?_⟩
  conv => lhs; rw [eq,List.flatMap_append,List.append_assoc,← len,List.drop_left]
  rw [List.flatMap_cons,List.append_assoc]

def decode : Bits → Bits
| true :: _ => [true]
| false :: true :: _ => [true,true]
| _ => []
def lookup (n d i j : Bits) : Bits :=
  if less i n && less j n then decode (skip j (rows n i d)) else []

theorem cell_ok (a : Table) (i j : Fin a.n) :
    decode (skip (marks j.val) (rows (marks a.n) (marks i.val) (data a))) =
    marks (a.data i j) := by
  let f := fun x y => [a.data x y == 1,a.data x y == 2]
  let row := fun x => (List.finRange a.n).flatMap (f x)
  have len (x) : (row x).length = a.n*2 := by
    unfold row; rw [flatten_len _ _ 2 (fun _ => rfl),List.length_finRange]
  obtain ⟨r,h⟩ := seek row _ len i []
  rw [List.append_nil] at h
  obtain ⟨t,g⟩ := seek (f i) 2 (fun _ => rfl) j r
  rw [rows_eq,skip_eq]
  change decode (((List.finRange a.n).flatMap row).drop _ |>.drop _) = _
  rw [h]
  unfold row
  rw [g]
  have b := a.small i j
  unfold f
  generalize a.data i j = v at *
  match v with
  | 0 | 1 | 2 => rfl
  | _+3 => omega

theorem lookup_ok (a : Table) (i j : Nat) :
    lookup (marks a.n) (data a) (marks i) (marks j) = marks (a.read i j) := by
  unfold lookup
  rw [less_ok,less_ok]
  by_cases h : i < a.n
  · by_cases g : j < a.n
    · simp [h,g,Table.read]
      exact cell_ok a ⟨i,h⟩ ⟨j,g⟩
    · simp [g,Table.read,marks]
  · simp [h,Table.read,marks]
end Steal.Code.Tapes
