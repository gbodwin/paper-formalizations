import Weak.Epochs
noncomputable section
namespace Directed.Grid
open Finset Adaptive
abbrev Block (L : ℕ) := Fin (L*L)
abbrev Node (L : ℕ) := Option (Block L) ⊕ (Fin L × Fin L) ⊕ Option (Block L)
variable {L : ℕ}
scoped instance order : LinearOrder (Node L) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

def left (i : Option (Block L)) : Node L := .inl i
def right (i : Option (Block L)) : Node L := .inr (.inr i)
def cell (i j : Fin L) : Node L := .inr (.inl (i,j))
def key (L : ℕ) : Pair (Node L) := (left none,right none)
def heavy (i j : Block L) := (left (some i),right (some j))

def a : Node L → ℕ
  | .inl none => L
  | .inl (some _) => 0
  | .inr (.inl (i,j)) => if j.val = 0 then i.val else 0
  | .inr (.inr none) => 0
  | .inr (.inr (some _)) => L
def b : Node L → ℕ
  | .inl none => 0
  | .inl (some _) => L
  | .inr (.inl (_,j)) => j.val
  | .inr (.inr none) => L
  | .inr (.inr (some _)) => 0
def da : Node L → ℕ
  | .inr (.inl (_,j)) => if j.val = 0 then 1 else 0
  | _ => 0
def db : Node L → ℕ
  | .inr (.inl _) => 1
  | _ => 0
def out : Node L → Prop
  | .inr (.inr _) => False
  | _ => True
def into : Node L → Prop
  | .inl _ => False
  | _ => True
def arc (x y : Node L) := out x ∧ into y ∧ a y ≤ a x + da x ∧ b y ≤ b x + db x
open scoped Classical
scoped instance adj : DecidableRel (@arc L) := Classical.decRel _
def pairs (L : ℕ) := P0 (@arc L) L
theorem nodes (L : ℕ) : Fintype.card (Node L) = 3*L^2 + 2 := by
  simp [Node,Block]; ring

theorem bridge {V : Type} [DecidableEq V] {G : V → V → Prop} {x y : V}
    {l r : ℕ} (f : Fin L → V) (hr : r ≤ L)
    (direct : r ≤ l → G x y)
    (start : ∀ i : Fin L, i.val = l → G x (f i))
    (step : ∀ i j : Fin L, j.val = i.val+1 → G (f i) (f j))
    (finish : ∀ i : Fin L, r ≤ i.val+1 → G (f i) y) :
    ∃ S ⊆ univ.image f, S.card ≤ r-l ∧ Can G S x y := by
  by_cases t : r ≤ l
  · exact ⟨∅,empty_subset _,Nat.zero_le _,.edge (direct t)⟩
  let i : Fin L := ⟨l,by omega⟩
  obtain ⟨S,u,h,c⟩ := bridge (x:=f i) (y:=y) (l:=l+1) f hr
    (finish i) (step i) step finish
  exact ⟨insert (f i) S,insert_subset (mem_image_of_mem f (mem_univ _)) u,
    (card_insert_le ..).trans (by omega),
    .step (start i rfl) (mem_insert_self ..) (c.mono (subset_insert ..))⟩
termination_by r-l

variable [NeZero L]
def row (i : Fin L) := cell i 0
def col (i : Fin L) := cell (0:Fin L) i

theorem alongA {x y : Node L} (hx : out x) (hy : into y) (by0 : b y = 0) (u : a y ≤ L) :
    ∃ S ⊆ univ.image (@row L _), S.card ≤ a y-(a x+da x) ∧ Can arc S x y := by
  apply bridge row u
  · intro h; exact ⟨hx,hy,h,by omega⟩
  · intro i e; simp [arc,row,cell,into,hx,a,b,e]
  · intro i j e; simp [arc,row,cell,into,out,a,b,da,e]
  · intro i h; exact ⟨trivial,hy,h,by rw [by0]; exact Nat.zero_le _⟩

theorem alongB {x y : Node L} (hx : out x) (hy : into y) (ay0 : a y = 0) (u : b y ≤ L) :
    ∃ S ⊆ univ.image (@col L _), S.card ≤ b y-(b x+db x) ∧ Can arc S x y := by
  apply bridge col u
  · intro h; exact ⟨hx,hy,by omega,h⟩
  · intro i e; simp [arc,col,cell,into,hx,a,b,e]
  · intro i j e; simp [arc,col,cell,into,out,a,b,db,e]
  · intro i h; exact ⟨trivial,hy,by rw [ay0]; exact Nat.zero_le _,h⟩

theorem packed (i : Fin L) : Can arc (univ.image (cell i)) (key L).1 (key L).2 := by
  obtain ⟨S,u,_,c⟩ := bridge (G:=arc) (x:=(key L).1) (y:=(key L).2) (l:=0)
    (cell i) (le_refl L) (fun h => by have := NeZero.ne L; omega)
    (fun j e => by simp [arc,key,left,cell,a,b,da,db,out,into,e,i.isLt.le])
    (fun j k e => by simp [arc,cell,out,into,a,b,da,db,e])
    (fun j h => by simp [arc,cell,key,right,out,into,a,b,db,h])
  exact c.mono u
end Directed.Grid
