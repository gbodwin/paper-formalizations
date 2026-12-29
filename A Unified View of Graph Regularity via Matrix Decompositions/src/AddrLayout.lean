import AddrGenerator
namespace GraphRegularity.Gate.Addr
open Machine
def At {α : Type} (xs : List α) (k : ℕ) (a : α) := xs[k]? = some a
variable {α β : Type} {n k j : ℕ} {xs : List α} {x : α}
theorem At.prefix (h : At xs k x) :
    ∃ l t, xs = l ++ x::t ∧ l.length = k := by
  obtain ⟨u,v⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨xs.take k,xs.drop (k+1),by rw [← v,List.getElem_cons_drop u,List.take_append_drop],
    List.length_take_of_le u.le⟩

theorem At.flat (f : α → List β) (h : At xs k x) (hn : ∀ a, (f a).length = n)
    {y : β} (hy : At (f x) j y) : At (xs.flatMap f) (k*n+j) y := by
  obtain ⟨l,t,rfl,rfl⟩ := h.prefix
  have len : (l.flatMap f).length = l.length*n := by
    clear hy h
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,hn,ih,Nat.succ_mul]
      omega
  unfold At at *
  rw [List.flatMap_append,List.flatMap_cons,List.getElem?_append_right (by omega),len,
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).choose]
  exact hy

theorem atRange (f : Fin n → α) (i : Fin n) :
    At ((List.finRange n).map f) i.val (f i) := by
  apply List.getElem?_eq_some_iff.mpr
  exact ⟨by simp,by simp⟩

def eqGrid (P : Occ.Part (Fin n)) : Grid :=
  Occ.Stack.tape (Occ.Stack.inputRows fun p => decide (P.f p.1 = P.f p.2))

theorem gridAt (P : Occ.Part (Fin n)) (i j : Fin n) :
    At (eqGrid P) (i.val*(n+1)+j.val) (some (decide (P.f i = P.f j))) := by
  let f := fun a : Fin n => (List.finRange n).map fun b => decide (P.f a = P.f b)
  let row := fun a => Occ.Stack.row (f a)
  change At (((List.finRange n).map f).flatMap Occ.Stack.row) _ _
  rw [List.flatMap_map]
  apply At.flat row (x := i) (by simp [At]) (by simp [row,Occ.Stack.row,f])
  unfold At row Occ.Stack.row
  rw [List.getElem?_append_left (by simp [f])]
  simp [f]

structure Data (n : ℕ) where
  M : MatrixQ n
  u : DistQ n
  x : VecQ n
  y : VecQ n
def rows (d : Data n) : List (DistQ n) :=
  [d.u,fun i => d.x (false,i),fun i => d.x (true,i),
    fun i => d.y (false,i),fun i => d.y (true,i)] ++
  (List.finRange n).map fun i j => d.M (i,j)
def row (v : DistQ n) := (List.finRange n).map v
def cells (d : Data n) : List ℚ := 0 :: 1 :: (rows d).flatMap row
theorem cell (d : Data n) {v : DistQ n} (h : At (rows d) k v) (i : Fin n) :
    At (cells d) (2+(k*n+i.val)) (v i) := by
  have a := At.flat row h (n := n) (by simp [row]) (atRange v i)
  rw [add_comm 2]
  exact a
theorem mat (d : Data n) (i j : Fin n) :
    At (cells d) (2+((5+i.val)*n+j.val)) (d.M (i,j)) := by
  apply cell d (v := fun a => d.M (i,a))
  rw [add_comm 5]
  exact atRange (fun b a => d.M (b,a)) i
end GraphRegularity.Gate.Addr
