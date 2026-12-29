import Spanning.FiniteTicket

namespace Spanning.Memory.Register
open Bounds Random
variable {n L j w d : ℕ} {A : Type}

inductive Twin : Meter n A → Meter n A → Prop where
| halt (y : Option A) : Twin (.halt y) (.halt y)
| visit (c : ℕ) {p q : Meter n A} (step : Twin p q) : Twin (.visit c p) (.visit c q)
| coin {m : ℕ} {f g : ℕ → Meter n A} (h : 0 < m) (step : ∀ i < m, Twin (f i) (g i)) :
    Twin (.coin m h f) (.coin m h g)
| listAt (x : Vertex n) {m : ℕ} {f g : Edge n → Meter n A} (h : 0 < m)
    (step : ∀ e, Twin (f e) (g e)) : Twin (.listAt x m h f) (.listAt x m h g)

namespace Twin
variable {p q : Meter n A}

theorem toss {m : ℕ} {f g : ℕ → Meter n A} (h : ∀ i < m, Twin (f i) (g i)) :
    Twin (Meter.toss m f) (Meter.toss m g) := by
  unfold Meter.toss
  split
  · exact .coin _ h
  · exact .halt _

theorem item {x : Vertex n} {m : ℕ} {f g : Edge n → Meter n A}
    (h : ∀ e, Twin (f e) (g e)) : Twin (Meter.item x m f) (Meter.item x m g) := by
  unfold Meter.item
  split
  · exact .listAt _ _ h
  · exact .halt _

theorem preserves (h : Twin p q) {I : Input n} (u : Legal I L q) : Legal I L p := by
  induction h with
  | halt => trivial
  | visit c z ih => exact ih u
  | coin a step ih =>
    rw [Legal] at u ⊢
    exact ⟨u.1,fun i t => ih i t (u.2 _ t)⟩
  | listAt x a step ih =>
    rw [Legal] at u ⊢
    exact ⟨u.1,u.2.1,fun e => ih e (u.2.2 e)⟩

theorem runs (h : Twin p q) (I : Input n) (s : ℕ) (a : Seed j w d) :
    CPU.timed I p s a = CPU.timed I q s a := by
  induction h generalizing d s with
  | halt => rfl
  | visit c _ ih => rw [CPU.timed,CPU.timed,ih]
  | @coin m f g pos step ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [CPU.timed,CPU.timed]
      cases e : (CPU.decode m (a 0)).val with
      | none => rfl
      | some i => exact ih i (choice_lt e) _ _
  | @listAt x m f g pos step ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [CPU.timed,CPU.timed]
      cases (CPU.decode m (a 0)).val with
      | none => rfl
      | some i => exact ih _ _ _

theorem refines (h : Twin p q) (s : Space n L) (I : Input n) (t : ℕ) (a : Seed j w d)
    (le : w ≤ L+L) (u : Legal I L q) : direct L I p t a = CPU.timed I q t a :=
  (direct_eq s I p t a le (h.preserves u)).trans (h.runs I t a)

end Twin
end Spanning.Memory.Register
