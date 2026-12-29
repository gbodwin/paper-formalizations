import Spanning.SinglePrefix

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random
variable {n j k w : ℕ} {A : Type}

inductive Grows : Code A → Code A → Prop
| fail (q : Code A) : Grows (.stop none) q
| done (a : A) : Grows (.stop (some a)) (.stop (some a))
| ask (m : ℕ) (h : 0 < m) {x y : ℕ → Code A} (next : ∀ i, Grows (x i) (y i)) :
    Grows (.ask m h x) (.ask m h y)

theorem grows_pick (m : ℕ) {x y : ℕ → Code A} (p : ∀ i, Grows (x i) (y i)) :
    Grows (pick m x) (pick m y) := by
  unfold pick
  split
  · exact .ask _ _ p
  · exact .fail _

theorem grows_at (I : Input n) (M : Machine n) (b L t q i : ℕ) (le : t ≤ q) :
    Grows (runAt I M b L (fun e _ => .stop (some e)) t i)
      (runAt I M b L (fun e _ => .stop (some e)) q i) := by
  induction t generalizing q i with
  | zero => exact .fail _
  | succ t ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [runAt,runAt,row,row]
      apply grows_pick
      intro _
      apply grows_pick
      intro _
      split
      · apply grows_pick
        intro _
        unfold orient
        apply grows_pick
        intro _
        split
        · exact .done _
        · apply grows_pick
          exact fun _ => ih q _ (by omega)
      · exact ih q i (by omega)

theorem grows_source (I : Input n) (M : Machine n) (b L : ℕ) (le : j ≤ k) :
    Grows (source I M b L j) (source I M b L k) :=
  grows_pick _ fun _ => grows_at I M b L _ _ _ (by unfold budget;omega)

abbrev Stream (w : ℕ) := ℕ → ℕ → Block w

def read (x : Stream w) (j d : ℕ) : Seed j w d := fun i t => x i.val t.val

theorem grows_fixed {p q : Code A} (h : Grows p q) (le : j ≤ k) {d D : ℕ} (len : d ≤ D)
    (x : Stream w) {a : A} (v : fixed (read x j d) p = some a) :
    fixed (read x k D) q = some a := by
  induction h generalizing d D x with
  | fail => rw [fixed] at v;contradiction
  | done => rw [fixed] at v ⊢;exact v
  | @ask m pos y z _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      cases D with
      | zero => omega
      | succ D =>
        rw [fixed] at v ⊢
        cases e : Random.choose m (read x j (d+1) 0) with
        | none => rw [e] at v;contradiction
        | some u =>
          have p : agrees (read x j (d+1) 0) (read x k (D+1) 0) := fun _ _ _ => rfl
          rw [choose_keep le p e]
          rw [e] at v
          exact ih u (Nat.le_of_succ_le_succ len) (fun i => x (i+1)) v

end Spanning.Memory.Single
