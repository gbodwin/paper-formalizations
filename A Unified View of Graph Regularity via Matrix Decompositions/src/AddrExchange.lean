import AddrWeights
import AddrScore
namespace GraphRegularity.Gate.Addr.Weak
open Machine Occ.Word
/-- Only the external solver owns this state. The matrix buffer is lent to it
and returned intact alongside two delimited masks. -/
structure Port (α : Type) where
  send : Store → α
  next : α → Option α
  take : α → Option (Store × Grid)
variable {α : Type} (o : Port α) {n : ℕ}
def Contract (q : OracleQ n) (w b U : ℕ) :=
  ∀ M : MatrixQ n, WL.Sized b M → ∃ t, Within o.next U (o.send (mcode w M)) t ∧
    o.next t = none ∧ o.take t = some (mcode w M,reply (q M))

inductive Q (α : Type) where
  | work (s : State)
  | call (r : Bank) (m : Store) (g : Grid) (z : α)
  | drop (r : Bank) (m : Store) (g : Grid) (d : Store) (cuts : Grid)
  | update (s : State)
  | score (s : S)
  | erase (r : Bank) (m : Store) (cuts : Grid) (a : Store)
  | abs (r : Bank) (cuts : Grid) (a b : Store)
  | back (r : Bank) (cuts : Grid) (a b : Store)
  | out (r : Bank) (cuts : Grid) (amt : Store)

def move : Q α → Option (Q α)
  | .work s =>
    match tick s with
    | some (.install r g (.skip k m d [])) =>
      some (.call (put r .ptr k) m g (o.send d))
    | some t => some (.work t)
    | none => none
  | .call r m g z =>
    match o.next z with
    | some t => some (.call r m g t)
    | none => match o.take z with
      | some (d,cuts) => some (.drop r m g d cuts)
      | none => none
  | .drop r m (_::g) d cuts => some (.drop r m g d cuts)
  | .drop r m [] d cuts =>
    some (.update (.install (put r .ptr 0) cuts (.skip (r .ptr) m d [])))
  | .update s =>
    match tick s with
    | some t => some (.update t)
    | none => match s with
      | .done r g m => some (.score (.go [cutSum ⋉ .save] r ⟨m,g,[]⟩ []))
      | _ => none
  | .score s =>
    match step s with
    | some t => some (.score t)
    | none => match s with
      | .go [] r e [] => some (.erase r e.mem e.grid e.out)
      | _ => none
  | .erase r (_::m) g a => some (.erase r m g a)
  | .erase r [] g a => some (.abs r g a [])
  | .abs r g (.inr x::a) b => some (.abs r g a (.inr x::b))
  | .abs r g (.inl _::a) b => some (.back r g b (.inl false::a))
  | .back r g (x::b) a => some (.back r g b (x::a))
  | .back r g [] a => some (.out r g a)
  | _ => none

def early : State → Prop
  | .install .. | .done .. => False
  | _ => True

theorem earlyPrev (s t : State) (h : tick s = some t) (ht : early t) : early s := by
  cases s <;> try trivial
  case install =>
    simp only [tick] at h
    split at h
    · cases h; exact ht
    · split at h <;> first | contradiction | (cases h; exact ht)

theorem before {a b : State} {k : ℕ} (t : Within tick k a b) (h : early b) :
    Within (move o) k (.work a) (.work b) := by
  obtain ⟨l,u,v⟩ := t
  refine ⟨l,u,?_⟩
  clear u
  induction v with
  | refl => exact .refl _
  | @cons x y z n e f ih =>
    have p : early y := by
      clear ih e
      induction f with
      | refl => exact h
      | cons g _ j => exact earlyPrev _ _ g (j h)
    refine .cons ?_ (ih h)
    rw [move,e]
    cases y <;> first | rfl | exact False.elim p

theorem clearGrid (r : Bank) (m : Store) (g : Grid) (d : Store) (cuts : Grid) :
    Trace (move o) (g.length+1) (.drop r m g d cuts)
      (.update (.install (put r .ptr 0) cuts (.skip (r .ptr) m d []))) := by
  induction g with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
end GraphRegularity.Gate.Addr.Weak
