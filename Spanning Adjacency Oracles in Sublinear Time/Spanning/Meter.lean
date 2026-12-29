import Spanning.Streaming

/-! Count integer-choice calls and iteration charges along a single
execution. The credit can depend on the terminal output. -/
namespace Spanning.Memory
open Sampling Random
variable {n : ℕ} {A : Type}

inductive Meter (n : ℕ) (A : Type)
| halt (x : Option A)
| coin (m : ℕ) (pos : 0 < m) (next : ℕ → Meter n A)
| listAt (x : Vertex n) (m : ℕ) (pos : 0 < m) (next : Edge n → Meter n A)
| visit (c : ℕ) (next : Meter n A)

namespace Meter

def erase : Meter n A → Port n A
| halt x => .halt x
| coin m p f => .coin m p (fun i => erase (f i))
| listAt x m p f => .listAt x m p (fun e => erase (f e))
| visit _ f => erase f

def Track (cap : A → ℕ) : Meter n A → ℕ → Prop
| halt none, _ => True
| halt (some x), s => s ≤ cap x
| coin _ _ f, s => ∀ i, Track cap (f i) (s+1)
| listAt _ _ _ f, s => ∀ e, Track cap (f e) (s+1)
| visit c f, s => Track cap f (s+c)

variable {cap : A → ℕ} {s t : ℕ} {p : Meter n A}

theorem Track.less (u : Track cap p t) (le : s ≤ t) : Track cap p s := by
  induction p generalizing s t with
  | halt x =>
    cases x with
    | none => trivial
    | some x => exact le.trans u
  | coin _ _ _ ih => exact fun i => ih i (u i) (Nat.add_le_add_right le _)
  | listAt _ _ _ _ ih => exact fun e => ih e (u e) (Nat.add_le_add_right le _)
  | visit c _ ih => exact ih u (Nat.add_le_add_right le c)

def toss (m : ℕ) (next : ℕ → Meter n A) :=
  if h : 0 < m then coin m h next else halt none

def item (x : Vertex n) (m : ℕ) (next : Edge n → Meter n A) :=
  if h : 0 < m then listAt x m h next else halt none

theorem toss_eq (m : ℕ) (next : ℕ → Meter n A) :
    erase (toss m next) = Port.toss m (fun i => erase (next i)) := by
  unfold toss Port.toss
  split <;> rfl

theorem item_eq (x : Vertex n) (m : ℕ) (next : Edge n → Meter n A) :
    erase (item x m next) = Port.item x m (fun e => erase (next e)) := by
  unfold item Port.item
  split <;> rfl

theorem track_toss (m : ℕ) {next : ℕ → Meter n A}
    (ok : ∀ i, Track cap (next i) (s+1)) : Track cap (toss m next) s := by
  unfold toss
  split
  · exact ok
  · trivial

theorem track_item (x : Vertex n) (m : ℕ) {next : Edge n → Meter n A}
    (ok : ∀ e, Track cap (next e) (s+1)) : Track cap (item x m next) s := by
  unfold item
  split
  · exact ok
  · trivial

end Meter
end Spanning.Memory
