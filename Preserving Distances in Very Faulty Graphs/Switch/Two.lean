import Switch.Copies
set_option synthInstance.maxSize 8192
namespace VeryFaulty.Unit.Switch
open Shell

structure Gate (I S A : Type) where
  mark : I → S
  key : I → A
abbrev Sq (X : Type) := X × X
def twice {X Y : Type} (f : X → Y) (p : Sq X) : Sq Y := (f p.1,f p.2)

namespace Gate
variable {V I J S T A B R : Type} (U : Gate I S A) (W : Gate J T B)
    (X : Sq A → V) (Y : Sq B → V) {l g : ℕ}

abbrev Inner (I J S T A B V : Type) (g : ℕ) :=
  N (A × S) (B × T) (A × I) (B × J) V g
abbrev Outer (I J S T A B V : Type) (g : ℕ) :=
  N (Sq S) (Sq T) (I × S) (J × T) (Inner I J S T A B V g) g
abbrev span (l g : ℕ) := len (len l g) g

def first : Shell (A × S) (B × T) (A × I) (B × J) V :=
  ⟨fun i => (i.1,U.mark i.2),fun j => (j.1,W.mark j.2),
   fun i => X (i.1,U.key i.2),fun j => Y (j.1,W.key j.2)⟩

def second (V : Type) (g : ℕ) :
    Shell (Sq S) (Sq T) (I × S) (J × T) (Inner I J S T A B V g) :=
  ⟨fun i => (U.mark i.1,i.2),fun j => (W.mark j.1,j.2),
   fun i => Shell.left (U.key i.1,i.2),fun j => Shell.right (W.key j.1,j.2)⟩

variable [Fintype V] [Fintype I] [Fintype J] [Fintype S] [Fintype T] [Fintype A] [Fintype B]
    {H : Edges V}
noncomputable abbrev net (H : Edges V) (g : ℕ) :=
  (second U W V g).graph ((first U W X Y).graph H g) g

theorem fixed {K : (R → Bool) → Edges V} (f : Fixed K) :
    Fixed (fun z => net U W X Y (K z) g) :=
  (second U W V g).fixed ((first U W X Y).fixed f)

theorem clean (c : Clean H) : Clean (net U W X Y H g) :=
  (second U W V g).clean _ ((first U W X Y).clean _ c)

theorem short (hg : 0 < g) (i : Sq I) (j : Sq J)
    (p : Walk H one (X (twice U.key i)) (Y (twice W.key j)) l) :
    Walk (net U W X Y H g) one (Shell.left (twice U.mark i)) (Shell.right (twice W.mark j)) (span l g) :=
  (second U W V g).short _ hg (i.1,U.mark i.2) (j.1,W.mark j.2)
    ((first U W X Y).short H hg (U.key i.1,i.2) (W.key j.1,j.2) p)

theorem innerSep (sep : Separated H X Y l) :
    Separated ((first U W X Y).graph H g) Shell.left Shell.right (len l g) :=
  (first U W X Y).sep H (fun i j => sep (i.1,U.key i.2) (j.1,W.key j.2))

theorem sep (sep : Separated H X Y l) :
    Separated (net U W X Y H g) Shell.left Shell.right (span l g) :=
  (second U W V g).sep _ (fun i j =>
    innerSep U W X Y sep (U.key i.1,i.2) (W.key j.1,j.2))

theorem bound (sep : Separated H X Y l) (s : Sq S) (t : Sq T)
    (far : ∀ i j, twice U.mark i = s → twice W.mark j = t →
      Far H (X (twice U.key i)) (Y (twice W.key j)) (l+g)) :
    Far (net U W X Y H g) (Shell.left s) (Shell.right t) (span l g+g) := by
  apply (second U W V g).bound _ (l := len l g)
    (fun i j => innerSep U W X Y sep (U.key i.1,i.2) (W.key j.1,j.2)) s t le_rfl
  rintro ⟨i,u⟩ ⟨j,v⟩ rfl rfl
  apply (first U W X Y).bound H (l := l)
    (fun a b => sep (a.1,U.key a.2) (b.1,W.key b.2)) _ _ le_rfl
  rintro ⟨k,a⟩ ⟨w,b⟩ e f
  change (k,U.mark a) = (U.key i,u) at e
  change (w,W.mark b) = (W.key j,v) at f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
  exact far (i,a) (j,b) rfl rfl
end Gate
end VeryFaulty.Unit.Switch
