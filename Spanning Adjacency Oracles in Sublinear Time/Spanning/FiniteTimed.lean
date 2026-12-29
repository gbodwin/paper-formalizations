import Spanning.FiniteDecode

namespace Spanning.Memory.Register
open Bounds Random
variable {n L j w d : ℕ} {A : Type}

/-- A bound larger than all powers tested, even the last one, has
the same behavior as the first such integer. This general representation
also covers arbitrary Meter programs unrelated to Section 2. -/
def sample (L d : ℕ) (a : Rect j w) :=
  erase (decode (enc L (min d (2^(L+L)+1))) a)

theorem sample_eq (s : Space n L) (d : ℕ) (a : Rect j w) (le : w ≤ L+L) :
    sample L d a = CPU.decode d a := decode_eq s (limit L d) a le

def timed (L : ℕ) (I : Input n) : Meter n A → ℕ → {d : ℕ} → Seed j w d → Option A × ℕ
| .halt y, s, _, _ => (y,s)
| .visit c p, s, _, a => timed L I p (s+c) a
| .coin _ _ _, s, 0, _ => (none,s+1)
| .listAt _ _ _ _, s, 0, _ => (none,s+1)
| .coin m _ next, s, _+1, a =>
  let y := sample L m (a 0)
  let t := s+y.steps+12
  match y.val with
  | none => (none,t)
  | some k => timed L I (next k) t (fun i => a i.succ)
| .listAt x m _ next, s, _+1, a =>
  let y := sample L m (a 0)
  let t := s+y.steps+12
  match y.val with
  | none => (none,t)
  | some k => timed L I (next (Port.pair x (I.reply (.entry x k)))) t (fun i => a i.succ)

theorem timed_eq (s : Space n L) (I : Input n) (p : Meter n A) (t : ℕ)
    (a : Seed j w d) (le : w ≤ L+L) : timed L I p t a = CPU.timed I p t a := by
  induction p generalizing t d with
  | halt => rfl
  | visit c p ih => rw [timed,CPU.timed,ih]
  | coin m pos f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [timed,CPU.timed,sample_eq s _ _ le,ih]
      cases (CPU.decode m (a 0)).val <;> rfl
  | listAt x m pos f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [timed,CPU.timed,sample_eq s _ _ le,ih]
      cases (CPU.decode m (a 0)).val <;> rfl

end Spanning.Memory.Register
