import Spanning.Clock

namespace Spanning.Memory.CPU
open Random Steps
variable {A : Type} {n j w d : ℕ}

def stream (I : Input n) : Meter n A → {d : ℕ} → Seed j w d → Steps (Option A)
| .halt y, _, _ => .done y
| .visit c p, _, a => delay c (fun _ => stream I p a)
| .coin _ _ _, 0, _ => .step (fun _ => .done none)
| .listAt _ _ _ _, 0, _ => .step (fun _ => .done none)
| .coin m _ next, _+1, a =>
  let y := decode m (a 0)
  delay (y.steps+12) fun _ =>
    match y.val with
    | none => .done none
    | some k => stream I (next k) (fun i => a i.succ)
| .listAt x m _ next, _+1, a =>
  let y := decode m (a 0)
  delay (y.steps+12) fun _ =>
    match y.val with
    | none => .done none
    | some k => stream I (next (Port.pair x (I.reply (.entry x k)))) (fun i => a i.succ)

theorem stream_spec (I : Input n) (p : Meter n A) (s : ℕ) (a : Seed j w d) :
    timed I p s a = ((stream I p a).finish.1,(stream I p a).finish.2+s) := by
  induction p generalizing d s with
  | halt y => simp [timed,stream,Steps.finish]
  | visit c p ih =>
    rw [timed,stream,delay_finish,ih]
    simp only [Nat.add_assoc,Nat.add_comm c s]
  | coin m pos f ih =>
    cases d with
    | zero => simp [timed,stream,Steps.finish,Nat.add_comm]
    | succ d =>
      simp only [timed,stream,delay_finish]
      cases (decode m (a 0)).val with
      | none => simp only [Steps.finish,Prod.mk.injEq,true_and]; omega
      | some k => simp only [ih,Prod.mk.injEq,true_and]; omega
  | listAt x m pos f ih =>
    cases d with
    | zero => simp [timed,stream,Steps.finish,Nat.add_comm]
    | succ d =>
      simp only [timed,stream,delay_finish]
      cases (decode m (a 0)).val with
      | none => simp only [Steps.finish,Prod.mk.injEq,true_and]; omega
      | some k => simp only [ih,Prod.mk.injEq,true_and]; omega

end Spanning.Memory.CPU
