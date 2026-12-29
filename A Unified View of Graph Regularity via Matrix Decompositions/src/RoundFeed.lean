import RoundChange
namespace GraphRegularity.Gate.Feed
abbrev Stream := List (Option (Sum Symbol (Option Bool)))
def prices (d : Store) : Stream := d.map fun x => some (.inl x)
def tags (r : Rows) : Stream := r.map fun x => some (.inr x)
def frame (d : Store) (r : Rows) := prices d.reverse ++ (tags r.reverse ++ [none])

inductive State where
  | ready (first : Bool) (cur best : Rows) (old : Store) (src : Stream)
  | read (first : Bool) (cur best : Rows) (old : Store) (src : Stream) (d : Store) (r : Rows)
  | apply (first : Bool) (src : Stream) (z : Change.State)
  | done (cur best : Rows) (score : Store)

def step : State → Option State
  | .ready _ cur best old [] => some (.done cur best old)
  | .ready f cur best old (x::s) => some (.read f cur best old (x::s) [] [])
  | .read f a b old (some (.inl x)::s) d r => some (.read f a b old s (x::d) r)
  | .read f a b old (some (.inr x)::s) d r => some (.read f a b old s d (x::r))
  | .read f a b old (none::s) d r => some (.apply f s (Change.start a b r old d))
  | .apply f s z =>
    match Change.step f z with
    | some y => some (.apply f s y)
    | none => match z with
      | .done a b v => some (.ready false a b v s)
      | _ => none
  | _ => none

variable (f : Bool) (a b : Rows) (old : Store) (s : Stream)
theorem pricesT (u d : Store) :
    Trace step u.length (.read f a b old (prices u ++ s) d [])
      (.read f a b old s (u.reverse ++ d) []) := by
  induction u generalizing d with
  | nil => exact .refl _
  | cons x u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

theorem tagsT (v r : Rows) (d : Store) :
    Trace step (v.length+1) (.read f a b old (tags v ++ none::s) d r)
      (.apply f s (Change.start a b (v.reverse ++ r) old d)) := by
  induction v generalizing r with
  | nil => exact .cons rfl (.refl _)
  | cons x v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

theorem loadT (d : Store) (r : Rows) :
    Trace step (d.length+(r.length+1)+1) (.ready f a b old (frame d r ++ s))
      (.apply f s (Change.start a b r old d)) := by
  have ne : frame d r ++ s ≠ [] := by simp [frame]
  have go : step (.ready f a b old (frame d r ++ s)) =
      some (.read f a b old (frame d r ++ s) [] []) := by
    cases h : frame d r ++ s with
    | nil => exact False.elim (ne h)
    | cons _ _ => rfl
  apply Trace.cons go
  have p := pricesT f a b old (tags r.reverse ++ none::s) d.reverse []
  have q := tagsT f a b old s r.reverse [] d
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at p q
  rw [frame,List.append_assoc,List.append_assoc,List.singleton_append]
  exact p.trans q

theorem one (d v : Store) (r u t : Rows) (k : ℕ)
    (h : Within (Change.step f) k (Change.start a b r old d) (.done u t v)) :
    Within step (d.length+(r.length+1)+1+(k+1))
      (.ready f a b old (frame d r ++ s)) (.ready false u t v s) := by
  have p := loadT f a b old s d r
  have q := h.lift (g := step) (.apply f s) (by intro i j e; simp only [step,e])
  exact (Within.exactT p).trans (q.trans (.one rfl))
end GraphRegularity.Gate.Feed
