import Spanning.Meter

namespace Spanning.Memory.Meter
open Random
variable {n j w d : ℕ} {A : Type}

def run (I : Input n) : Meter n A → ℕ → {d : ℕ} → Seed j w d → Option A × ℕ
| halt y, s, _, _ => (y,s)
| visit c p, s, _, a => run I p (s+c) a
| coin _ _ _, s, 0, _ => (none,s)
| listAt _ _ _ _, s, 0, _ => (none,s)
| coin m _ next, s, _+1, a =>
  match choose m (a 0) with
  | none => (none,s+1)
  | some k => run I (next k) (s+1) (fun i => a i.succ)
| listAt x m _ next, s, _+1, a =>
  match choose m (a 0) with
  | none => (none,s+1)
  | some k => run I (next (Port.pair x (I.reply (.entry x k)))) (s+1) (fun i => a i.succ)

theorem output (I : Input n) (p : Meter n A) (s : ℕ) (a : Seed j w d) :
    (run I p s a).1 = ((Port.tree a (erase p)).run I).1 := by
  induction p generalizing d s with
  | halt x => rw [run,erase,Port.tree]; rfl
  | visit c p ih => rw [run,erase,ih]
  | coin m pos next ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [run,erase,Port.tree]
      cases choose m (a 0) with
      | none => rfl
      | some k => rw [Port.pad_eq]; exact ih _ _ _
  | listAt x m pos next ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [run,erase,Port.tree]
      cases choose m (a 0) with
      | none => rfl
      | some k => exact ih _ _ _

theorem run_bound (I : Input n) (p : Meter n A) (s : ℕ) (a : Seed j w d)
    {cap : A → ℕ} (u : Track cap p s) {x : A} (ok : (run I p s a).1 = some x) :
    (run I p s a).2 ≤ cap x := by
  induction p generalizing d s with
  | halt y =>
    rw [run] at ok ⊢
    change y = some x at ok
    subst y
    exact u
  | visit c p ih =>
    rw [run] at ok ⊢
    exact ih _ _ u ok
  | coin m pos next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [run] at ok ⊢
      cases eq : choose m (a 0) with
      | none => rw [eq] at ok; contradiction
      | some k => rw [eq] at ok; exact ih k _ _ (u k) ok
  | listAt v m pos next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [run] at ok ⊢
      cases eq : choose m (a 0) with
      | none => rw [eq] at ok; contradiction
      | some k => rw [eq] at ok; exact ih _ _ _ (u _) ok

end Spanning.Memory.Meter
