import Spanning.FiniteExec

namespace Spanning.Memory.Register
open Bounds Random
variable {n L j w d : ℕ} {A : Type}

theorem direct_sample (s : Space n L) {m : ℕ} (cap : Fits L m) (a : Rect j w) (le : w ≤ L+L) :
    erase (decode (enc L m) a) = CPU.decode m a := by
  apply decode_eq s _ a le
  intro x _
  rw [exact_enc cap]

def direct (L : ℕ) (I : Input n) : Meter n A → ℕ → {d : ℕ} → Seed j w d → Option A × ℕ
| .halt y, s, _, _ => (y,s)
| .visit c p, s, _, a => direct L I p (s+c) a
| .coin _ _ _, s, 0, _ => (none,s+1)
| .listAt _ _ _ _, s, 0, _ => (none,s+1)
| .coin m _ next, s, _+1, a =>
  let y := erase (decode (enc L m) (a 0))
  let t := s+y.steps+12
  match y.val with
  | none => (none,t)
  | some k => direct L I (next k) t (fun i => a i.succ)
| .listAt x m _ next, s, _+1, a =>
  let y := erase (decode (enc L m) (a 0))
  let t := s+y.steps+12
  match y.val with
  | none => (none,t)
  | some k => direct L I (next (Port.pair x (I.reply (.entry x k)))) t (fun i => a i.succ)

theorem direct_eq (s : Space n L) (I : Input n) (p : Meter n A) (t : ℕ)
    (a : Seed j w d) (le : w ≤ L+L) (h : Legal I L p) :
    direct L I p t a = CPU.timed I p t a := by
  induction p generalizing t d with
  | halt => rfl
  | visit c p ih =>
    rw [direct,CPU.timed]
    exact ih _ _ h
  | coin m pos f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [Legal] at h
      simp only [direct,CPU.timed,direct_sample s h.1 _ le]
      cases e : (CPU.decode m (a 0)).val with
      | none => rfl
      | some k => exact ih k _ _ (h.2 k (choice_lt e))
  | listAt x m pos f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [Legal] at h
      simp only [direct,CPU.timed,direct_sample s h.2.1 _ le]
      cases (CPU.decode m (a 0)).val with
      | none => rfl
      | some k => exact ih _ _ _ (h.2.2 _)

end Spanning.Memory.Register
