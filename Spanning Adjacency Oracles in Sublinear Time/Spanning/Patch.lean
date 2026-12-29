import Spanning.Chain

namespace Spanning.Memory
open Sampling
variable {V : Type} [DecidableEq V]

/-- A patch writes a count, a weight, one forward slot, and one
inverse slot of a single row. No array is scanned. -/
structure Patch (V : Type) where
  bin : ℕ
  count : ℕ
  weight : ℕ
  slot : ℕ
  vertex : V

def applyPatch (a : Index V) (z : Patch V) : Index V :=
  let p := a z.bin
  Function.update a z.bin
    ⟨z.count,z.weight,Function.update p.slot z.slot z.vertex,
      Function.update p.pos z.vertex z.slot⟩

def edit (insert : Bool) (a : Index V) (d : V → ℕ) (x : V) : Index V :=
  let D := d x
  if D = 0 then a else
    let i := Nat.log 2 D
    let p := a i
    if insert then
      applyPatch a ⟨i,p.count+1,p.weight+D,p.count,x⟩
    else
      applyPatch a ⟨i,p.count-1,p.weight-D,p.pos x,p.slot (p.count-1)⟩

theorem write_eq {A B : Type} [DecidableEq A] (a : A → B) (k : A) (x : B) :
    Function.update a k x = fun i => if i=k then x else a i := by
  funext i
  by_cases h : i=k <;> simp [h]

theorem edit_eq (insert : Bool) (a : Index V) (d : V → ℕ) (x : V) :
    edit insert a d x = (if insert then addAt a d x else delAt a d x) := by
  funext i
  by_cases dz : d x = 0
  · cases insert <;> simp [edit,addAt,delAt,belongs,dz]
  by_cases bin : i = Nat.log 2 (d x)
  · subst i
    cases insert <;> simp [edit,dz,applyPatch,addAt,delAt,belongs,Packed.push,Packed.drop,write_eq]
  · cases insert <;> simp [edit,dz,applyPatch,addAt,delAt,belongs,bin,Ne.symm bin]

def remove (a : Chain V) (d : V → ℕ) : ℕ → ℕ → Index V → Index V
| 0, _, rows => rows
| k+1, p, rows => remove a d k (a.tail p) (edit false rows d (a.vertex p))

theorem remove_eq {a : Chain V} {p : ℕ} {xs : List V} (h : Path a p xs)
    (d : V → ℕ) (rows : Index V) : remove a d xs.length p rows = deleteRows rows d xs := by
  induction xs generalizing p rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,_,v,t⟩ := h
    rw [List.length_cons,remove,edit_eq,v,ih t]
    rfl

end Spanning.Memory
