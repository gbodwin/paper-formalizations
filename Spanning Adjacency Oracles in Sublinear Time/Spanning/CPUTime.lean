import Spanning.CPUWord
import Spanning.MeterRun

namespace Spanning.Memory.CPU
open Random
variable {n d j w : ℕ} {A : Type}

/-- The stream cursor advances by a whole rectangle at each call.
The 12 extra operations cover the tape-end test, block address and
cursor update, result branching, one optional list probe, range check,
and canonical ordering of its endpoints. -/
def timed (I : Input n) : Meter n A → ℕ → {d : ℕ} → Seed j w d → Option A × ℕ
| .halt y, s, _, _ => (y,s)
| .visit c p, s, _, a => timed I p (s+c) a
| .coin _ _ _, s, 0, _ => (none,s+1)
| .listAt _ _ _ _, s, 0, _ => (none,s+1)
| .coin m _ next, s, _+1, a =>
  let y := decode m (a 0)
  let t := s+y.steps+12
  match y.val with
  | none => (none,t)
  | some k => timed I (next k) t (fun i => a i.succ)
| .listAt x m _ next, s, _+1, a =>
  let y := decode m (a 0)
  let t := s+y.steps+12
  match y.val with
  | none => (none,t)
  | some k => timed I (next (Port.pair x (I.reply (.entry x k)))) t (fun i => a i.succ)

def price (j w : ℕ) := 7*w+18+j*(7*w+11)

theorem timed_spec (I : Input n) (p : Meter n A) (s t e : ℕ) (h : s ≤ t+e) (a : Seed j w d) :
    (timed I p s a).1 = (Meter.run I p t a).1 ∧
      (timed I p s a).2 ≤ (Meter.run I p t a).2 + (e+d*price j w+1) := by
  induction p generalizing d s t e with
  | halt y => exact ⟨rfl,show s ≤ t+(e+d*price j w+1) by omega⟩
  | visit c p ih =>
    rw [timed,Meter.run]
    exact ih _ _ _ (by omega) _
  | coin m pos f ih =>
    cases d with
    | zero => exact ⟨rfl,show s+1 ≤ t+(e+0*price j w+1) by omega⟩
    | succ d =>
      obtain ⟨eq,u⟩ := decode_spec m (a 0)
      have c : (decode m (a 0)).steps+12 ≤ price j w := by unfold price; omega
      simp only [timed,Meter.run,eq,Nat.succ_mul d]
      cases choose m (a 0) with
      | none => exact ⟨rfl,by dsimp only; omega⟩
      | some k =>
        obtain ⟨p1,p2⟩ := ih k (s+(decode m (a 0)).steps+12) (t+1) (e+price j w)
          (by omega) (fun i : Fin d => a i.succ)
        exact ⟨p1,p2.trans (by dsimp only; omega)⟩
  | listAt x m pos f ih =>
    cases d with
    | zero => exact ⟨rfl,show s+1 ≤ t+(e+0*price j w+1) by omega⟩
    | succ d =>
      obtain ⟨eq,u⟩ := decode_spec m (a 0)
      have c : (decode m (a 0)).steps+12 ≤ price j w := by unfold price; omega
      simp only [timed,Meter.run,eq,Nat.succ_mul d]
      cases choose m (a 0) with
      | none => exact ⟨rfl,by dsimp only; omega⟩
      | some k =>
        obtain ⟨p1,p2⟩ := ih (Port.pair x (I.reply (.entry x k)))
          (s+(decode m (a 0)).steps+12) (t+1) (e+price j w)
          (by omega) (fun i : Fin d => a i.succ)
        exact ⟨p1,p2.trans (by dsimp only; omega)⟩

end Spanning.Memory.CPU
