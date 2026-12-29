import Game
namespace Steal
variable {X : Type}
inductive Tile (X : Type)
| r | b | cell (k : Bool) (x : X)
deriving DecidableEq
open Tile
abbrev Board (X : Type) := Hand (Tile X)
def view (A : Board X) (k : Bool) : Hand X := fun i => A (cell k i)
def pair (R B : Goal X) : Goal (Tile X) := fun A =>
  (A r ∧ A b) ∨ (A r ∧ ∃ k, R (view A k)) ∨ (A b ∧ ∀ k, B (view A k))

variable {R B : Goal X} {A C : Board X}
theorem pairUp (u : Up R) (v : Up B) : Up (pair R B) := by
  rintro S T s (⟨a,z⟩|⟨a,k,h⟩|⟨a,h⟩)
  · exact .inl ⟨s _ a,s _ z⟩
  · exact .inr (.inl ⟨s _ a,k,u (fun _ => s _) h⟩)
  · exact .inr (.inr ⟨s _ a,fun k => v (fun _ => s _) (h k)⟩)

theorem lemma23 (d : Dual R B) : Dual (pair R B) (pair R B) := by
  intro A
  have e : ∀ k, B (view (fun i => ¬ A i) k) ↔ ¬ R (view A k) :=
    fun k => d.rev (view (fun i => ¬ A i) k) |>.trans (by
      simp [view]; rfl)
  have f : ∀ k, R (view (fun i => ¬ A i) k) ↔ ¬ B (view A k) :=
    fun k => (d _).trans (by simp [view]; rfl)
  simp only [pair,e,f]
  grind

theorem listTiles (xs : List X) (h : Covers xs) :
    Covers (r :: b :: xs.map (cell false) ++ xs.map (cell true)) := by
  intro i
  cases i with
  | r | b => simp
  | cell k x => cases k <;> simp [h x]

@[simp] theorem viewR (A : Board X) (k : Bool) : view (put A r) k = view A k := by
  funext x; simp [view,put]
@[simp] theorem viewB (A : Board X) (k : Bool) : view (put A b) k = view A k := by
  funext x; simp [view,put]
@[simp] theorem viewCell (A : Board X) (k : Bool) (x : X) :
    view (put A (cell k x)) k = put (view A k) x := by
  funext i; simp [view,put]
theorem viewOther (A : Board X) {j k : Bool} (x : X) (h : j ≠ k) :
    view (put A (cell k x)) j = view A j := by
  funext i; simp [view,put,h]
@[simp] theorem viewNil (k : Bool) : view (nil : Board X) k = nil := rfl

theorem holdSub {S T U : Hand X} (h : Hold R B S U) (s : Sub S T) : Hold R B T U := by
  obtain ⟨D,g,z⟩ := h
  exact ⟨D,fun i a => s i (g i a),z⟩

def both (R B : Goal X) (A C : Board X) :=
  A b ∧ ¬ C b ∧ ∀ k, Hold B R (view A k) (view C k)

theorem blueDefense (u : Up R) (d : Dual R B) : Defense (both R B) (pair R B) where
  safe := by
    rintro A C ⟨_,n,w⟩ (⟨_,a⟩|⟨_,k,h⟩|⟨a,_⟩)
    · exact n a
    · exact (holdDefense u d.rev).safe (w k) h
    · exact n a
  extra := by
    rintro A C ⟨a,n,w⟩ i
    exact ⟨.inr a,n,fun k => holdSub (w k) (fun _ h => .inr h)⟩
  step := by
    rintro A C ⟨a,n,w⟩ i f
    have nc : ¬ put C i b := by
      rintro (rfl|c)
      · exact f.2 a
      · exact n c
    cases i with
    | b => exact False.elim (f.2 a)
    | r => exact .inl ⟨a,nc,fun k => by rw [viewR]; exact w k⟩
    | cell k x =>
      rcases (holdDefense u d.rev).step (w k) x f with h|⟨y,g,h⟩
      · left
        refine ⟨a,nc,fun j => ?_⟩
        by_cases e : j = k
        · subst j; rw [viewCell]; exact h
        · rw [viewOther _ _ e]; exact w j
      · right
        refine ⟨cell k y,?_,.inr a,nc,fun j => ?_⟩
        · change Free (view A k) (view (put C (cell k x)) k) y
          rw [viewCell]; exact g
        · by_cases e : j = k
          · subst j; rw [viewCell,viewCell]; exact h
          · rw [viewOther _ _ e,viewOther _ _ e]; exact w j

def focus (R B : Goal X) (k : Bool) (A C : Board X) :=
  A r ∧ ¬ C r ∧ Hold R B (view A k) (view C k)

theorem redDefense (v : Up B) (d : Dual R B) (k : Bool) :
    Defense (focus R B k) (pair R B) where
  safe := by
    rintro A C ⟨_,n,w⟩ (⟨a,_⟩|⟨a,_⟩|⟨_,h⟩)
    · exact n a
    · exact n a
    · exact (holdDefense v d).safe w (h k)
  extra := by
    rintro A C ⟨a,n,w⟩ i
    exact ⟨.inr a,n,holdSub w (fun _ h => .inr h)⟩
  step := by
    rintro A C ⟨a,n,w⟩ i f
    have nc : ¬ put C i r := by
      rintro (rfl|c)
      · exact f.2 a
      · exact n c
    cases i with
    | r => exact False.elim (f.2 a)
    | b => exact .inl ⟨a,nc,by rw [viewB]; exact w⟩
    | cell j x =>
      by_cases e : k = j
      · subst j
        rcases (holdDefense v d).step w x f with h|⟨y,g,h⟩
        · exact .inl ⟨a,nc,by rw [viewCell]; exact h⟩
        · right
          refine ⟨cell k y,?_,.inr a,nc,?_⟩
          · change Free (view A k) (view (put C (cell k x)) k) y
            rw [viewCell]; exact g
          · rw [viewCell,viewCell]; exact h
      · exact .inl ⟨a,nc,by rw [viewOther _ _ e]; exact w⟩
end Steal
