import Spanning.SingleRef

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU
variable {n L b j w d : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)} {A : Type}

def Bare : Meter n A → Prop
| .halt _ => True
| .visit _ _ => False
| .coin _ _ g => ∀ x, Bare (g x)
| .listAt _ _ _ g => ∀ x, Bare (g x)

theorem bare_toss (m : ℕ) {g : ℕ → Meter n A} (p : ∀ i, Bare (g i)) :
    Bare (Meter.toss m g) := by
  unfold Meter.toss
  split
  · exact p
  · trivial

theorem bare_item (v : Vertex n) (m : ℕ) {g : Edge n → Meter n A} (p : ∀ i, Bare (g i)) :
    Bare (Meter.item v m g) := by
  unfold Meter.item
  split
  · exact p
  · trivial

theorem bare_at (D : Vertex n → ℕ) (M : Machine n) (b L k i : ℕ) :
    Bare (Meter.atBin D M b L returnEdge k i) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    rw [Meter.atBin,Meter.trial]
    apply bare_toss
    intro p
    apply bare_toss
    intro u
    split
    · apply bare_item
      intro e
      apply bare_toss
      intro r
      split
      · trivial
      · exact bare_toss _ (fun _ => ih _)
    · exact ih i

theorem bare_reference (a : Live (Vertex n)) (D : Vertex n → ℕ) (b L t : ℕ) :
    Bare (reference a D b L t) := by
  unfold reference Meter.bin
  apply bare_toss
  exact fun _ => bare_at _ _ _ _ _ _

theorem bare_run {P : Meter n A} (h : Bare P) (I : Input n) (s : ℕ) (x : Seed j w d) :
    (Meter.run I P s x).2 ≤ s+d := by
  induction P generalizing s d with
  | halt => exact Nat.le_add_right .. 
  | visit => exact False.elim h
  | coin m _ g ih =>
    cases d with
    | zero => exact le_rfl
    | succ d =>
      rw [Meter.run]
      split
      · exact show s+1 ≤ s+(d+1) by omega
      · apply le_trans (ih _ (h _) _ _)
        omega
  | listAt v m _ g ih =>
    cases d with
    | zero => exact le_rfl
    | succ d =>
      rw [Meter.run]
      split
      · exact show s+1 ≤ s+(d+1) by omega
      · apply le_trans (ih _ (h _) _ _)
        omega

end Spanning.Memory.Single
