prelude
import Suffix36
namespace Twin
open JointCover Host Fabric Flow36
variable {V E A : Type}
abbrev Key (A : Type) := A × Bool
abbrev Edge (E : Type) := E × Bool
abbrev Word (E : Type) := List (Edge E)
abbrev Label (A E : Type) := Sum (Key A) (Edge E)
abbrev Node (A V : Type) := Sum (Key A) V

def turn (p : V × V) (d : Bool) := if d then p.swap else p
def endpoint (g : A → V × V) (k : Key A) := turn (g k.1) k.2

inductive Walk (phys : E → V × V) (G : List E) : V → V → Word E → Prop
  | nil (x) : Walk phys G x x []
  | step {b : Edge E} {p y} : b.1 ∈ G → Walk phys G (endpoint phys b).2 y p →
      Walk phys G (endpoint phys b).1 y (b::p)

/-- Directed graph on disjoint physical and private vertices. -/
inductive Travel (g : A → V × V) (phys : E → V × V) (G : List E) :
    Node A V → Node A V → List (Label A E) → Prop
  | nil (x) : Travel g phys G x x []
  | road {b : Edge E} {p y} : b.1 ∈ G →
      Travel g phys G (.inr (endpoint phys b).2) y p →
      Travel g phys G (.inr (endpoint phys b).1) y (.inr b::p)
  | stub {k : Key A} {p y} : Travel g phys G (.inr (endpoint g k).1) y p →
      Travel g phys G (.inl k) y (.inl k::p)

def column (k : Key A) (p : Word E) : List (Label A E) := .inl k :: p.map Sum.inr

variable {phys : E → V × V} {g : A → V × V} {G : List E} {p r : Word E} {x y z : V}

theorem interior {w : List (Label A E)} :
    Travel g phys G (.inr x) (.inr y) w ↔ ∃ p, w = p.map Sum.inr ∧ Walk phys G x y p := by
  constructor
  · intro h
    induction w generalizing x with
    | nil => cases h; exact ⟨[],rfl,.nil _⟩
    | cons a w ih =>
      cases h with
      | road hu ht =>
        obtain ⟨p,rfl,hp⟩ := ih ht
        exact ⟨_::p,rfl,.step hu hp⟩
  · rintro ⟨p,rfl,hp⟩
    induction hp with
    | nil => exact .nil _
    | step hb _ ih => exact .road hb ih

theorem forced {w : List (Label A E)} {k : Key A} {L : Nat} :
    Travel g phys G (.inl k) (.inr (endpoint g k).2) w ∧ w.length ≤ L+1 ↔
    ∃ p, w = column k p ∧ Walk phys G (endpoint g k).1 (endpoint g k).2 p ∧ p.length ≤ L := by
  constructor
  · rintro ⟨h,l⟩
    cases h with
    | stub ht =>
      obtain ⟨p,rfl,hp⟩ := interior.mp ht
      exact ⟨p,rfl,hp,by simpa using l⟩
  · rintro ⟨p,rfl,hp,hl⟩
    exact ⟨.stub (interior.mpr ⟨p,rfl,hp⟩),by simpa [column] using hl⟩

def flip (b : Edge E) : Edge E := (b.1,!b.2)
def rev (p : Word E) := p.reverse.map flip

theorem join (h : Walk phys G x y p) (k : Walk phys G y z r) :
    Walk phys G x z (p++r) := by
  induction h with
  | nil => exact k
  | step he _ ih => exact .step he (ih k)

theorem flipEnd (phys : E → V × V) (b : Edge E) :
    endpoint phys (flip b) = (endpoint phys b).swap := by
  rcases b with ⟨e,_|_⟩ <;> rfl

theorem reverse (h : Walk phys G x y p) : Walk phys G y x (rev p) := by
  induction h with
  | nil => exact .nil _
  | @step b p y he _ ih =>
    have h1 : Walk phys G (endpoint phys (flip b)).1 (endpoint phys (flip b)).2 [flip b] :=
      .step he (.nil _)
    rw [flipEnd] at h1
    rw [show rev (b::p) = rev p ++ [flip b] by simp [rev]]
    exact join ih h1

def arc (phys : E → V × V) (b : Edge E) : Arc V E :=
  ⟨(endpoint phys b).1,(endpoint phys b).2,some b.1⟩

theorem chain (h : Walk phys G x y p) : Chain phys G x y (p.map (arc phys)) := by
  induction h with
  | nil => exact .nil _
  | @step b p y he hp ih =>
    refine .cons (a := arc phys b) ?_ ih
    rcases b with ⟨e,_|_⟩
    · exact ⟨he,.inl rfl⟩
    · exact ⟨he,.inr rfl⟩
end Twin
