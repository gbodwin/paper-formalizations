import Cost.Total
namespace Directed.Ram
variable {X Y Z : Type}

abbrev Paid (X : Type) := X × ℕ
abbrev Store (X Y : Type) := List (X × Y)

def visit (f : X → Paid Y) : List X → Paid (List Y)
 | [] => ([],1)
 | x::t =>
   let y := f x
   let r := visit f t
   (y.1::r.1,y.2+r.2+5)

theorem visit_map (f : X → Paid Y) (l : List X) :
    (visit f l).1 = l.map (fun x => (f x).1) := by
  induction l <;> simp_all [visit]

theorem visit_fee {f : X → Paid Y} {l : List X} {p : ℕ} (h : ∀ i ∈ l, (f i).2 ≤ p) :
    (visit f l).2 ≤ 1+l.length*(p+5) := by
  induction l with
  | nil => simp [visit]
  | cons a t ih =>
    have q := ih (fun i m => h i (List.mem_cons_of_mem a m))
    have := h a List.mem_cons_self
    simp only [visit,List.length_cons,Nat.succ_mul t.length]
    omega

def write (l : List X) (f : X → Paid Y) : Paid (Store X Y) :=
  visit (fun x => let y := f x; ((x,y.1),y.2+2)) l

def table (l : List X) (f : X → Y) : Store X Y := l.map fun x => (x,f x)

theorem write_eq (l : List X) (f : X → Paid Y) :
    (write l f).1 = table l (fun x => (f x).1) := visit_map .. 

theorem write_fee {f : X → Paid Y} {l : List X} {p : ℕ} (h : ∀ i ∈ l, (f i).2 ≤ p) :
    (write l f).2 ≤ 1+l.length*(p+7) := by
  rw [show p+7=p+2+5 by omega]
  exact visit_fee (fun i hi => Nat.add_le_add_right (h i hi) _)

def get [DecidableEq X] (z : Y) (i : X) : Store X Y → Paid Y
 | [] => (z,1)
 | (j,y)::t =>
   if i=j then (y,5) else let q := get z i t; (q.1,5+q.2)

theorem get_eq [DecidableEq X] (z : Y) (f : X → Y) {i : X} {l : List X} (h : i ∈ l) :
    (get z i (table l f)).1 = f i := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    change (get z i ((a,f a)::table t f)).1 = _
    rw [get]
    split
    next e => subst i; rfl
    next e => exact ih ((List.mem_cons.mp h).resolve_left e)

theorem get_fee [DecidableEq X] (z : Y) (i : X) (t : Store X Y) :
    (get z i t).2 ≤ 1+5*t.length := by
  induction t with
  | nil => simp [get]
  | cons a t ih =>
    rcases a with ⟨j,y⟩
    rw [get,List.length_cons]
    split <;> simp only <;> omega

def skim (f : X → Paid Bool) : List X → Paid (List X)
 | [] => ([],1)
 | x::t =>
   let p := f x
   let r := skim f t
   (if p.1 then x::r.1 else r.1,p.2+r.2+6)

theorem skim_eq (f : X → Paid Bool) (l : List X) :
    (skim f l).1 = l.filter (fun x => (f x).1) := by
  induction l <;> simp_all [skim,List.filter_cons]

theorem skim_fee {f : X → Paid Bool} {l : List X} {p : ℕ} (h : ∀ i ∈ l, (f i).2 ≤ p) :
    (skim f l).2 ≤ 1+l.length*(p+6) := by
  induction l with
  | nil => simp [skim]
  | cons a t ih =>
    have q := ih (fun i m => h i (List.mem_cons_of_mem a m))
    have := h a List.mem_cons_self
    simp only [skim,List.length_cons,Nat.succ_mul t.length]
    omega

def test [DecidableEq X] (i : X) : List X → Paid Bool
 | [] => (false,1)
 | x::t => if i=x then (true,4) else let r := test i t; (r.1,r.2+4)

theorem test_spec [DecidableEq X] (i : X) (l : List X) :
    ((test i l).1 = true ↔ i ∈ l) ∧ (test i l).2 ≤ 1+4*l.length := by
  induction l with
  | nil => simp [test]
  | cons a t ih =>
    rw [test,List.length_cons,List.mem_cons]
    split <;> simp_all <;> omega
end Directed.Ram
