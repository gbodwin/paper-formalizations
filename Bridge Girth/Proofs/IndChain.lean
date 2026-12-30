import IndForce
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {C : Costs V}
structure Piece (V : Type) where
  key : V × V
  body : List (V × V)
  stop : V

def Piece.arc (t : Piece V) := (t.key.1,t.stop)
def Piece.word (t : Piece V) := t.key::t.body

inductive Chain (C : Costs V) (G : List (V × V)) :
    V → V → List (V × V) → List (Piece V) → Prop
| nil (x : V) : Chain C G x x [] []
| cons {t : Piece V} {y : V} {l : List (V × V)} {L : List (Piece V)} :
    Path G t.key.1 t.stop t.word →
    Min C G t.key.1 y (t.word++l) →
    (∀ m, Min C G t.key.1 y m → ∃ v, m=t.key::v) →
    Chain C G t.stop y l L →
    Chain C G t.key.1 y (t.word++l) (t::L)

variable {L : List (Piece V)} {t r : Piece V}
theorem Chain.walk (c : Chain C G x y l L) : Path G x y l := by
  cases c with
  | nil => exact .nil _
  | cons _ b _ _ => exact b.1

theorem Chain.sub (c : Chain C G x y l L) (h : t∈L) : t.key∈l := by
  induction c with
  | nil => contradiction
  | cons _ _ _ _ ih =>
    rcases List.mem_cons.mp h with rfl|a
    · exact List.mem_append_left _ (by simp [Piece.word])
    exact List.mem_append_right _ (ih a)

theorem Chain.single (pos : Positive C G) (c : Chain C G x y l L)
    (i : t∈L) (j : r∈L) (e : t.key=r.key) : t=r := by
  induction c with
  | nil => contradiction
  | @cons w y l L _ b _ a ih =>
    have k : ∀ u∈L, Piece.key u ≠ w.key := by
      intro u v eq
      exact b.noLater pos _ (List.mem_append_right w.body (a.sub v)) (congrArg Prod.fst eq)
    rcases List.mem_cons.mp i with rfl|aa <;> rcases List.mem_cons.mp j with rfl|j
    · rfl
    · exact False.elim (k _ j e.symm)
    · exact False.elim (k _ aa e)
    exact ih aa j

theorem Chain.valid (pos : Positive C G) (c : Chain C G x y l L) (h : t∈L) :
    Min C G t.key.1 t.stop t.word ∧
      ∀ m, Min C G t.key.1 t.stop m → ∃ v, m=t.key::v := by
  induction c with
  | nil => contradiction
  | @cons w y l L a b g rest ih =>
    rcases List.mem_cons.mp h with rfl|i
    · refine ⟨b.front a rest.walk,fun m p => ?_⟩
      obtain ⟨v,eq⟩ := g _ (b.merge a rest.walk p)
      cases m with
      | nil =>
        have q := a.zeroOnly pos ((b.front a rest.walk).2 _ p.1)
        simp [Piece.word] at q
      | cons e m => exact ⟨m,congrArg (fun k => k::m) (List.cons.inj eq).1⟩
    exact ih i

end Bridge.Clean.Distance
