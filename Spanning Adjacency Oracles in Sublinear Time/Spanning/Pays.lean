import Spanning.JointCount

/-! Compare a refined machine with the visit counter on exactly the same
tape and input. A visit in the reference machine supplies credits. Every
charged operation in the refined execution spends one credit. -/
namespace Spanning.Memory
open Random
variable {n : ℕ} {A : Type}

inductive Pays (C : ℕ) : Meter n A → Meter n A → ℕ → Prop where
| finish (x : Option A) (r : ℕ) : Pays C (.halt x) (.halt x) r
| toss {m : ℕ} (pos : 0 < m) {f g : ℕ → Meter n A} {r k : ℕ}
    (le : k+1 ≤ r+C) (same : ∀ i, Pays C (f i) (g i) k) :
    Pays C (.coin m pos f) (.coin m pos g) r
| item {m : ℕ} (x : Vertex n) (pos : 0 < m) {f g : Edge n → Meter n A} {r k : ℕ}
    (le : k+1 ≤ r+C) (same : ∀ e, Pays C (f e) (g e) k) :
    Pays C (.listAt x m pos f) (.listAt x m pos g) r
| fund {u v : Meter n A} (t : ℕ) {r k : ℕ} (le : k ≤ r+C*t) (same : Pays C u v k) :
    Pays C u (.visit t v) r
| spend {u v : Meter n A} (t : ℕ) {r k : ℕ} (le : t+k ≤ r) (same : Pays C u v k) :
    Pays C (.visit t u) v r

namespace Pays
open Meter
variable {C r : ℕ} {u v : Meter n A}

theorem same_port (h : Pays C u v r) : erase u = erase v := by
  induction h with
  | finish => rfl
  | toss _ _ _ ih => rw [erase,erase,funext ih]
  | item _ _ _ _ ih => rw [erase,erase,funext ih]
  | fund _ _ _ ih => exact ih
  | spend _ _ _ ih => exact ih

theorem run_le (h : Pays C u v r) (I : Input n) (s t : ℕ) (start : s+r ≤ C*t)
    {d j w : ℕ} (a : Seed j w d) :
    (run I u s a).2 ≤ C*(run I v t a).2 := by
  induction h generalizing s t d with
  | finish => exact (show s ≤ C*t by omega)
  | fund c le _ ih =>
    rw [run]
    apply ih
    rw [Nat.mul_add]
    omega
  | spend c le _ ih =>
    rw [run]
    exact ih _ _ (by omega) _
  | @toss m pos f g r k le _ ih =>
    cases d with
    | zero => exact (show s ≤ C*t by omega)
    | succ d =>
      rw [run,run]
      cases choose m (a 0) with
      | none =>
        change s+1 ≤ C*(t+1)
        rw [Nat.mul_succ]
        omega
      | some k => exact ih k _ _ (by rw [Nat.mul_succ]; omega) _
  | @item m x pos f g r k le _ ih =>
    cases d with
    | zero => exact (show s ≤ C*t by omega)
    | succ d =>
      rw [run,run]
      cases choose m (a 0) with
      | none =>
        change s+1 ≤ C*(t+1)
        rw [Nat.mul_succ]
        omega
      | some k => exact ih _ _ _ (by rw [Nat.mul_succ]; omega) _

end Pays
end Spanning.Memory
