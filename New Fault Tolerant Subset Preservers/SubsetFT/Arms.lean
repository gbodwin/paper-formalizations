import SubsetFT.DirectedTransfer
namespace SubsetFT.Attach
open Rect Transfer
variable {n a b g : Nat} {dir : Bool}

def Shape (dir : Bool) (G : Rel n) :=
  (dir = true → ∃ rank : Fin n → Nat, ∀ u v, G u v → rank u < rank v) ∧
  (dir = false → Symm G ∧ ∀ u, ¬G u u)

structure Family (n a b g : Nat) (dir : Bool) where
  G : Rel n
  shape : Shape dir G
  s : Fin a → Fin n
  t : Fin a → Fin b → Fin n
  d : Fin a → Fin a → Fin b → Nat
  pa : 0 < a
  pb : 0 < b
  opt : ∀ i r j, Best G (unit n) (s i) (t r j) (d i r j)
  gap : ∀ i r j h l z, d i r j ≤ d h l z + g

inductive Tag (n a b : Nat) where
  | old (v : Fin n)
  | leg (r : Fin a) (j : Fin b) (p : Nat)
  | spine (r : Fin a) (z : Nat)
deriving DecidableEq

namespace Family
open Tag
variable {F : Family n a b g dir}
def forces (F : Family n a b g dir) (m : Nat) :=
  ∀ H, Sub H F.G → (∀ i r j, Within H (unit n) (F.s i) (F.t r j) (F.d i r j)) →
    AtLeast dir H m

def arm (g : Nat) (j : Fin b) := (j.val+1)*(g+2)
inductive Step (F : Family n a b g dir) : Tag n a b → Tag n a b → Prop
| base {x y : Fin n} : F.G x y → Step F (.old x) (.old y)
| join (r : Fin a) (j : Fin b) : Step F (.old (F.t r j)) (.leg r j 0)
| next (r : Fin a) (j : Fin b) (p : Nat) : p < arm g j → Step F (.leg r j p) (.leg r j (p+1))
| top (r : Fin a) (j : Fin b) : Step F (.leg r j (arm g j)) (.spine r (j.val+1))
| move (r : Fin a) (z : Nat) : Step F (.spine r z) (.spine r (z+1))
def arc (F : Family n a b g dir) (u v : Tag n a b) := F.Step u v ∨ dir = false ∧ F.Step v u

def labels (n a b g : Nat) : List (Tag n a b) :=
  (List.finRange n).map old ++
    (cross (List.finRange a) (List.range (b+1))).map (fun z => spine z.1 z.2) ++
    (cross (List.finRange a) (cross (List.finRange b) (List.range (b*(g+2)+1)))).map
      (fun z => leg z.1 z.2.1 z.2.2)
theorem size : (labels n a b g).length = n + a*(b+1) + a*(b*(b*(g+2)+1)) := by
  simp [labels,cross_len,Nat.add_assoc]
def book (F : Family n a b g dir) : Code (Tag n a b) :=
  ⟨labels n a b g,by rw [size];have : 0 < a*(b+1) := Nat.mul_pos F.pa (Nat.succ_pos b);omega⟩
abbrev key (F : Family n a b g dir) := F.book.key
abbrev net (F : Family n a b g dir) := F.book.graph F.arc
abbrev start (F : Family n a b g dir) (i : Fin a) := F.key (old (F.s i))
abbrev goal (F : Family n a b g dir) (r : Fin a) := F.key (spine r b)
abbrev reduced (F : Family n a b g dir) (H : Rel F.book.nodes.length) := F.book.pull H old

theorem old_in (F : Family n a b g dir) (v : Fin n) : old v ∈ F.book.nodes := by
  simp [book,labels]
theorem spine_in (F : Family n a b g dir) (r : Fin a) {z : Nat} (h : z ≤ b) :
    spine r z ∈ F.book.nodes := by simp [book,labels,cross_mem,show z < b+1 by omega]
theorem leg_in (F : Family n a b g dir) (r : Fin a) (j : Fin b) {p : Nat} (h : p ≤ arm g j) :
    leg r j p ∈ F.book.nodes := by
  have le : arm g j ≤ b*(g+2) := Nat.mul_le_mul_right _ j.isLt
  simp [book,labels,cross_mem]
  exact ⟨r,j,p,by omega,rfl,rfl,rfl⟩

theorem base {x y : Fin n} (h : F.arc (old x) (old y)) : F.G x y := by
  rcases h with h|⟨eq,h⟩
  · cases h with | base e => exact e
  cases h with | base e => exact (F.shape.2 eq).1 e

theorem geometry (F : Family n a b g dir) : Shape dir F.net := by
  constructor
  · intro hd
    obtain ⟨r,inc⟩ := F.shape.1 hd
    let M := ((List.finRange n).map r).sum
    let f : Tag n a b → Nat
      | old v => r v
      | leg _ _ j => M+j+1
      | spine _ z => M+b*(g+2)+2+z
    refine ⟨fun i => f (F.book.read i),?_⟩
    suffices ∀ u v, F.Step u v → f u < f v by
      intro i j h
      exact this _ _ (h.2.2.resolve_right (fun k => by have := k.1;cases hd;contradiction))
    intro u v e
    cases e with
    | base h => exact inc _ _ h
    | join r' j =>
      have le : r (F.t r' j) ≤ M :=
        by
          suffices ∀ L : List Nat, ∀ x ∈ L, x ≤ L.sum from this _ _
            (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)
          intro L
          induction L with
          | nil => simp
          | cons i L ih =>
            intro x hx
            rw [List.sum_cons]
            rcases List.mem_cons.mp hx with rfl|h
            · omega
            have := ih x h
            omega
      simp [f];omega
    | next => simp [f]
    | top r j =>
      have : (j.val+1)*(g+2) ≤ b*(g+2) := Nat.mul_le_mul_right _ j.isLt
      simp [f,arm];omega
    | move => simp [f]
  · intro hd
    constructor
    · rintro u v ⟨hu,hv,e|⟨_,e⟩⟩
      · exact ⟨hv,hu,.inr ⟨hd,e⟩⟩
      · exact ⟨hv,hu,.inl e⟩
    have no : ∀ u, ¬ F.Step u u := by
      intro u e
      cases e with | base h => exact (F.shape.2 hd).2 _ h
    intro u e
    exact e.2.2.elim (no _) (fun h => no _ h.2)
end Family
end SubsetFT.Attach
