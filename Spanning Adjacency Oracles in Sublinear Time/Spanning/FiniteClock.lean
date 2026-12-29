import Spanning.FiniteUpper
import Spanning.ClockLocal

namespace Spanning.Memory.Register
open Bounds Random CPU Steps
variable {n j w d L : ℕ} {A : Type} {p q : Meter n A}

def trace (L : ℕ) (I : Input n) : Meter n A → {d : ℕ} → Seed j w d → Steps (Option A)
| .halt y, _, _ => .done y
| .visit c p, _, a => delay c (fun _ => trace L I p a)
| .coin _ _ _, 0, _ => .step (fun _ => .done none)
| .listAt _ _ _ _, 0, _ => .step (fun _ => .done none)
| .coin m _ next, _+1, a =>
  let y := erase (Register.decode (enc L m) (a 0))
  delay (y.steps+12) fun _ =>
    match y.val with
    | none => .done none
    | some k => trace L I (next k) (fun i => a i.succ)
| .listAt x m _ next, _+1, a =>
  let y := erase (Register.decode (enc L m) (a 0))
  delay (y.steps+12) fun _ =>
    match y.val with
    | none => .done none
    | some k => trace L I (next (Port.pair x (I.reply (.entry x k)))) (fun i => a i.succ)

theorem same_trace (h : Twin p q) (I : Input n) (s : Space n L) (u : Legal I L q)
    (a : Seed j w d) (le : w ≤ L+L) : trace L I p a = stream I q a := by
  induction h generalizing d with
  | halt => rfl
  | visit c _ ih =>
    rw [trace,stream]
    exact congrArg (delay c) (funext (fun _ => ih u a))
  | @coin m f g pos step ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [Legal] at u
      simp only [trace,stream,direct_sample s u.1 _ le]
      apply congrArg (delay _)
      funext _
      cases e : (CPU.decode m (a 0)).val with
      | none => rfl
      | some i => exact ih i (choice_lt e) (u.2 _ (choice_lt e)) _
  | @listAt x m f g pos step ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [Legal] at u
      simp only [trace,stream,direct_sample s u.2.1 _ le]
      apply congrArg (delay _)
      funext _
      cases (CPU.decode m (a 0)).val with
      | none => rfl
      | some i => exact ih _ (u.2.2 _) _

def start (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := resetSlots L (blank o.base) I.degree o 0
  delay (15*n+12+first.steps) fun _ => trace L I (wordProgram hn L R I) a

theorem start_same {R : ℕ} (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n) :
    start hn L R a I = boot hn L R a I := by
  simp only [start,Register.start_eq h,boot,same_trace (word_program I hn h) I (space h)
    (legal_program I hn h) a le_rfl]
  rfl

end Spanning.Memory.Register
