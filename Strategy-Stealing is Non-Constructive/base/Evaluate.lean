import PosetSpace
namespace Steal.Compute
open Steal.Order (present)
variable {I J : Type} [DecidableEq I] [DecidableEq J]

inductive Op (I J : Type)
| bit (x : Bool)
| input (x : I)
| gate (x : J)
| inv
| bin (conj : Bool)

def post : Expr I J → List (Op I J)
| .lit b => [.bit b]
| .inp i => [.input i]
| .reg j => [.gate j]
| .neg e => post e ++ [.inv]
| .both e f => post e ++ post f ++ [.bin true]
| .either e f => post e ++ post f ++ [.bin false]

omit [DecidableEq I] [DecidableEq J] in
theorem postSize (e : Expr I J) : (post e).length = e.size := by
  induction e <;> simp [post,Expr.size, *] <;> omega

def op (A : List I) (R : List J) (st : List Bool) : Op I J → List Bool
| .bit x => x :: st
| .input i => (A.contains i) :: st
| .gate j => (R.contains j) :: st
| .inv => (!(st.headD false)) :: st.tail
| .bin c =>
  let x := st.headD false
  let y := st.tail.headD false
  (if c then y && x else y || x) :: st.tail.tail

theorem stackBound (A : List I) (R : List J) (xs : List (Op I J)) (st : List Bool) :
    (xs.foldl (op A R) st).length ≤ st.length + xs.length := by
  induction xs generalizing st with
  | nil => simp
  | cons i xs ih =>
    have h : (op A R st i).length ≤ st.length + 1 := by cases i <;> simp [op] <;> omega
    rw [List.foldl_cons,List.length_cons]
    exact Nat.le_trans (ih _) (by omega)

def eval (A : List I) (R : List J) (e : Expr I J) :=
  ((post e).foldl (op A R) []).headD false

theorem eval_eq (A : List I) (R : List J) (e : Expr I J) :
    eval A R e = true ↔ e.eval (present A) (present R) := by
  have h : ∃ b, (∀ st, (post e).foldl (op A R) st = b :: st) ∧
      (b = true ↔ e.eval (present A) (present R)) := by
    induction e with
    | lit b => exact ⟨b,fun _ => rfl,Iff.rfl⟩
    | inp i => exact ⟨A.contains i,fun _ => rfl,by simp [Expr.eval,present]⟩
    | reg j => exact ⟨R.contains j,fun _ => rfl,by simp [Expr.eval,present]⟩
    | neg e ih =>
      obtain ⟨x,p,q⟩ := ih
      exact ⟨!x,by simp [post,p,op],by simp [Expr.eval,← q]⟩
    | both e f ih jh =>
      obtain ⟨x,p,q⟩ := ih
      obtain ⟨y,r,s⟩ := jh
      exact ⟨x && y,by simp [post,p,r,op],by simp [Expr.eval,q,s]⟩
    | either e f ih jh =>
      obtain ⟨x,p,q⟩ := ih
      obtain ⟨y,r,s⟩ := jh
      exact ⟨x || y,by simp [post,p,r,op],by simp [Expr.eval,q,s]⟩
  obtain ⟨_,p,q⟩ := h
  unfold eval; rw [p]; exact q

def update (A : List I) (R : List J) (L : Layer I J) :=
  L.filterMap fun (j,e) => if eval A R e then some j else none

theorem update_eq (A : List I) (R : List J) (L : Layer I J) :
    present (update A R L) = runLayer (present A) (present R) L := by
  funext j
  apply propext
  simp only [present,update,List.mem_filterMap,runLayer]
  constructor
  · rintro ⟨⟨k,e⟩,m,h⟩
    split at h
    · cases h; exact ⟨e,m,(eval_eq _ _ _).mp (by assumption)⟩
    · contradiction
  · rintro ⟨e,m,h⟩
    exact ⟨(j,e),m,by simp [eval_eq,h]⟩

def check (C : Circuit I J) (A : List I) :=
  eval A (C.layers.foldl (update A) []) C.out
theorem check_eq (C : Circuit I J) (A : List I) :
    check C A = true ↔ C.accept (present A) := by
  have h (Ls : List (Layer I J)) (R : List J) :
      present (Ls.foldl (update A) R) = Ls.foldl (runLayer (present A)) (present R) := by
    induction Ls generalizing R with
    | nil => rfl
    | cons l ls ih => rw [List.foldl_cons,ih,update_eq]; rfl
  have empty : present ([] : List J) = nil := by funext i; simp [present,nil]
  unfold check Circuit.accept
  rw [eval_eq,h,empty]

def gates (ls : List (Layer I J)) := (ls.map layerSize).sum
omit [DecidableEq I] [DecidableEq J] in
theorem assignmentSpace (L : Layer I J) :
    L.length ≤ layerSize L ∧ ∀ b ∈ L, b.2.size ≤ layerSize L := by
  induction L with
  | nil => simp [layerSize]
  | cons x L ih =>
    unfold layerSize at *
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.mem_cons]
    refine ⟨by omega,?_⟩
    rintro b (rfl|m)
    · omega
    · have := ih.2 b m; omega

/-- All active register banks and every operand-stack prefix are bounded.
    The two banks, postfix code and operand stack need at most four times
    the node count in slots, in addition to the read-only circuit. -/
theorem layerSpace (C : Circuit I J) (A : List I) (Ls T : List (Layer I J))
    (e : C.layers = Ls ++ T) :
    (Ls.foldl (update A) []).length ≤ C.size ∧
    ∀ f : Expr I J, (f = C.out ∨ ∃ L ∈ C.layers, ∃ j, (j,f) ∈ L) →
    (post f).length ≤ C.size ∧
    ∀ R : List J, ∀ u v, post f = u ++ v → (u.foldl (op A R) []).length ≤ C.size := by
  have mem (L : Layer I J) (m : L ∈ C.layers) : layerSize L ≤ C.size := by
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    have small (xs : List Nat) (v : Nat) (hv : v ∈ xs) : v ≤ xs.sum := by
      induction xs with
      | nil => contradiction
      | cons a xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp hv with rfl|h
        · omega
        · have := ih h; omega
    exact small _ _ (List.mem_map.mpr ⟨L,m,rfl⟩)
  constructor
  · have gen (ys : List (Layer I J)) (R : List J) (hr : R.length ≤ C.size)
        (sub : ∀ L ∈ ys, L ∈ C.layers) : (ys.foldl (update A) R).length ≤ C.size := by
      induction ys generalizing R with
      | nil => exact hr
      | cons L ys ih =>
        apply ih
        · exact Nat.le_trans (List.length_filterMap_le _ L)
            (Nat.le_trans (assignmentSpace L).1 (mem L (sub L (by simp))))
        · exact fun l m => sub l (by simp [m])
    exact gen _ [] (Nat.zero_le _) (fun L m => by rw [e]; simp [m])
  · intro f hf
    have sm : (post f).length ≤ C.size := by
      rw [postSize]
      rcases hf with rfl|⟨L,m,j,z⟩
      · exact Nat.le_add_left _ _
      · exact Nat.le_trans ((assignmentSpace L).2 _ z) (mem L m)
    refine ⟨sm,?_⟩
    intro R u v eq
    rw [eq,List.length_append] at sm
    exact Nat.le_trans (stackBound _ _ _ _) (by simp; omega)
end Steal.Compute
