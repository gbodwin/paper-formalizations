import Control

namespace Steal.Single
open Code
structure Cell (n : Nat) where
  input : Sym
  home : Bool
  reg : Fin n → Bool
  out : Sym
variable {n : Nat}

abbrev Store := Nat → Nat
def putR (s : Store) (x v : Nat) : Store := fun y => if y=x then v else s y
@[simp] theorem here (s : Store) (x v : Nat) : putR s x v x = v := by simp [putR]
theorem other (s : Store) (x v y : Nat) (h : y ≠ x) : putR s x v y = s y := by simp [putR,h]
@[simp] theorem overwrite (s : Store) (x v w : Nat) :
    putR (putR s x v) x w = putR s x w := by funext j; simp [putR]; split <;> rfl
theorem replace (s : Store) (x v : Nat) (h : s x = v) : putR s x v = s := by
  funext j; unfold putR; split <;> grind

structure Base where
  raw : Int → Sym
  at0 : Int
def Base.read (b : Base) (i : Nat) := b.raw (b.at0+i)
def blank (n : Nat) (x : Sym) : Cell n := ⟨x,false,fun _ => false,none⟩
def count (s : Store) (k : Int) (x : Fin n) := decide (k = s x.val)
def sheet (n : Nat) (b : Base) (s : Store) (o : Bits) (z : Int) : Cell n :=
  let k := z-b.at0
  ⟨b.raw z,decide (k=0),count s k,if k < 0 then none else o[k.toNat]?⟩
def view (n : Nat) (b : Base) (s : Store) (o : Bits) (i : Nat) : Head (Cell n) :=
  ⟨sheet n b s o,b.at0+i⟩
def hot (x : Nat) (a : Cell n) : Bool :=
  if h : x < n then a.reg ⟨x,h⟩ else false
@[simp] theorem offset (x y : Int) : x+y-x=y := by omega
variable (b : Base) (s : Store) (o : Bits) (i : Nat)
@[simp] theorem inputAt : (view n b s o i).get.input = b.read i := rfl
@[simp] theorem homeAt : (view n b s o i).get.home = decide (i=0) := by
  simp [view,Head.get,sheet]
@[simp] theorem outAt : (view n b s o i).get.out = o[i]? := by
  simp [view,Head.get,sheet]; omega
theorem regAt (x : Nat) (h : x < n) :
    hot x (view n b s o i).get = decide (i = s x) := by
  simp [hot,h,view,Head.get,sheet,count]; omega

def mark (x : Nat) (v : Bool) (a : Cell n) : Cell n :=
  {a with reg := fun y => if y.val=x then v else a.reg y}
def erased (n : Nat) (b : Base) (s : Store) (o : Bits) (x : Nat) (z : Int) : Cell n :=
  mark x false (sheet n b s o z)

theorem erase (x : Nat) :
    ((view n b s o (s x)).edit (mark x false (view n b s o (s x)).get) none).cells =
      erased n b s o x := by
  funext z
  simp only [view,Head.edit,Head.get,erased]
  by_cases hz : z = b.at0 + ↑(s x)
  · subst z; simp
  · simp only [hz,↓reduceIte]
    simp only [mark,sheet,Cell.mk.injEq,true_and,and_true]
    funext j
    unfold count
    split <;> simp_all <;> omega

theorem restore (x : Nat) :
    (fun z => if z = b.at0+i then mark x true (erased n b s o x (b.at0+i))
      else erased n b s o x z) = sheet n b (putR s x i) o := by
  funext z
  split
  · subst z
    simp only [erased,mark,sheet,Cell.mk.injEq,true_and,and_true]
    funext j
    by_cases h : j.val=x <;> simp [count,putR,h]
  · rename_i h
    simp only [erased,mark,sheet,Cell.mk.injEq,true_and,and_true]
    funext j
    by_cases u : j.val=x <;> simp [count,putR,u]
    omega

def write (bit : Bool) (a : Cell n) := {a with out := some bit}
theorem append (v : Bool) :
    (view n b s o o.length).edit (write v (view n b s o o.length).get) none =
      view n b s (o++[v]) o.length := by
  unfold view Head.edit Head.get
  congr 1
  funext z
  dsimp only
  split
  · subst z
    simp [write,sheet]
  · rename_i h
    simp only [sheet,Cell.mk.injEq,true_and]
    split
    · rfl
    · by_cases l : (z-b.at0).toNat < o.length
      · rw [List.getElem?_append_left l]
      · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by simp; omega)]
end Steal.Single
