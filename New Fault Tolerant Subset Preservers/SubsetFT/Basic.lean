import Std

/-! Finite simple graphs on labelled vertices. In undirected use, take a symmetric
relation and symmetric weights. The edge list for size accounting may use either
orientation. Repeated entries can only increase its length. -/
namespace SubsetFT
abbrev Rel (n : Nat) := Fin n → Fin n → Prop
abbrev Cost (n : Nat) (A : Type) := Fin n → Fin n → A

variable {n : Nat} {A : Type}
def Sub (H G : Rel n) := ∀ ⦃u v⦄, H u v → G u v
def Symm (G : Rel n) := ∀ ⦃u v⦄, G u v → G v u
def Forward (G : Rel n) := ∀ ⦃u v⦄, G u v → u.val < v.val

inductive Fault (n : Nat) where
  | ok
  | vertex (x : Fin n)
  | edge (u v : Fin n)
  | pair (u v : Fin n)
deriving DecidableEq, Repr

def live (f : Fault n) (u v : Fin n) : Prop :=
  match f with
  | .ok => True
  | .vertex x => u ≠ x ∧ v ≠ x
  | .edge x y => ¬(u = x ∧ v = y)
  | .pair x y => ¬(u = x ∧ v = y) ∧ ¬(u = y ∧ v = x)

def cut (G : Rel n) (f : Fault n) : Rel n := fun u v => G u v ∧ live f u v

def single (directed vertex : Bool) (f : Fault n) : Prop :=
  match f with
  | .ok => True
  | .vertex _ => vertex = true
  | .edge _ _ => vertex = false ∧ directed = true
  | .pair _ _ => vertex = false ∧ directed = false

variable [Zero A] [Add A]
inductive Walk (G : Rel n) (w : Cost n A) (s : Fin n) : Fin n → A → Prop
  | nil : Walk G w s s 0
  | step {u v d} : Walk G w s u d → G u v → Walk G w s v (d + w u v)

theorem Walk.mono {H G : Rel n} {w : Cost n A} {s t d}
    (p : Walk H w s t d) (sub : Sub H G) : Walk G w s t d := by
  induction p with
  | nil => exact .nil
  | step _ h ih => exact .step ih (sub h)

variable [LE A]
/-- The upper cut of walk costs. Empty exactly for unreachable pairs.
A failed vertex is isolated, keeping its vacuous self-query identical in both graphs. -/
def Within (G : Rel n) (w : Cost n A) (s t : Fin n) (b : A) :=
  ∃ d, Walk G w s t d ∧ d ≤ b

def Preserves (G H : Rel n) (w : Cost n A) (P : Rel n) (F : Fault n → Prop) :=
  Sub H G ∧ ∀ f, F f → ∀ s t, P s t → ∀ b,
    Within (cut G f) w s t b ↔ Within (cut H f) w s t b

def rootPairs (s : Fin n) (S : List (Fin n)) : Rel n := fun u v => u = s ∧ v ∈ S
def productPairs (S T : List (Fin n)) : Rel n := fun u v => u ∈ S ∧ v ∈ T

abbrev Edges (n : Nat) := List (Fin n × Fin n)
def Covers (directed : Bool) (H : Rel n) (L : Edges n) :=
  ∀ ⦃u v⦄, H u v → (u,v) ∈ L ∨ (directed = false ∧ (v,u) ∈ L)

def AtLeast (directed : Bool) (H : Rel n) (m : Nat) :=
  ∀ L, Covers directed H L → m ≤ L.length

def AtMost (directed : Bool) (H : Rel n) (m : Nat) :=
  ∃ L, Covers directed H L ∧ L.length ≤ m

theorem preserves_of_route {G H P : Rel n} {w : Cost n A} {F : Fault n → Prop}
    (sub : Sub H G)
    (route : ∀ f, F f → ∀ s t, P s t → ∀ b, Within (cut G f) w s t b →
      Within (cut H f) w s t b) : Preserves G H w P F := by
  refine ⟨sub, fun f hf s t hp b => ⟨route f hf s t hp b, ?_⟩⟩
  rintro ⟨d,p,h⟩
  exact ⟨d,p.mono (fun _ _ e => ⟨sub e.1,e.2⟩),h⟩

end SubsetFT
