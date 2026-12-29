import Spanning.WordPass

/-! Give the continuation of the random rank decoder a separate
instruction trace. Charges occur only at local transitions. -/
namespace Spanning.Stage.Word
open Memory.CPU Random Shuffle
variable {A : Type} {d j w k : ℕ}

inductive Action where
  | row
  | terminal
  | rank
  | setup

/-- The per-iteration price includes an indexed row read, store,
pointer/control and loop operations. A rank additionally saves its
continuation, advances two counters and emits a list cell on return.
Setup branches on the cached volume and computes the prefix width. -/
def units : Action → ℕ
  | .row => 6
  | .terminal => 2
  | .rank => 12
  | .setup => 4

inductive Trace (A : Type) where
  | tick (a : Action) (t : Trace A)
  | stop (r : Option A)
  | ask (m : ℕ) (h : 0 < m) (next : ℕ → Trace A)

namespace Trace

def erase : Trace A → Random.Code A
  | .tick _ t => erase t
  | .stop r => .stop r
  | .ask m h next => .ask m h (fun i => erase (next i))

def fits : Trace A → ℕ → Prop
  | .tick a t, b => units a ≤ b ∧ fits t (b-units a)
  | .stop _, _ => True
  | .ask _ _ next, b => ∀ i, fits (next i) b

theorem more {u v : ℕ} {t : Trace A} (h : t.fits u) (e : u ≤ v) : t.fits v := by
  induction t generalizing u v with
  | stop => trivial
  | ask m g f ih => exact fun i => ih i (h i) e
  | tick a t ih => exact ⟨h.1.trans e,ih h.2 (Nat.sub_le_sub_right e _)⟩

theorem charge (a : Action) {t : Trace A} (h : t.fits k) :
    (tick a t).fits (k+units a) := by
  rw [fits,Nat.add_sub_cancel]
  exact ⟨Nat.le_add_left _ _,h⟩

def play : Trace A → {d : ℕ} → Seed j w d → Memory.CPU.Task (Option A)
  | .tick a t, _, z =>
    let y := play t z
    ⟨y.val,units a+y.steps⟩
  | .stop r, _, _ => ⟨r,1⟩
  | .ask _ _ _, 0,_ => ⟨none,1⟩
  | .ask m _ f, _+1,z =>
    let u := Memory.CPU.decode m (z 0)
    match u.val with
    | none => ⟨none,u.steps+6⟩
    | some i =>
      let b := play (f i) (fun x => z x.succ)
      ⟨b.val,u.steps+6+b.steps⟩

theorem play_refines (t : Trace A) (z : Seed j w d) (h : t.fits k) :
    (t.play z).val = (decodeRanks z t.erase).val ∧
    (t.play z).steps ≤ (decodeRanks z t.erase).steps+k := by
  induction t generalizing k d with
  | stop => simp [play,erase,decodeRanks]
  | tick a t ih =>
    rw [fits] at h
    obtain ⟨e,u⟩ := ih z h.2
    simp only [play,erase,e]
    exact ⟨trivial,by omega⟩
  | ask m p f ih =>
    cases d with
    | zero => simp [play,erase,decodeRanks]
    | succ d =>
      simp only [play,erase,decodeRanks]
      cases e : (Memory.CPU.decode m (z 0)).val with
      | none => exact ⟨rfl,Nat.le_add_right ..⟩
      | some i =>
        have t := ih i (fun x : Fin d => z x.succ) (h i)
        dsimp only
        exact ⟨t.1,by omega⟩

def pull : ℕ → ℕ → (List ℕ → Trace A) → Trace A
  | 0,_,f => .tick .terminal (f [])
  | _+1,0,f => .tick .terminal (f [])
  | u+1,v+1,f => .tick .rank (.ask (u+1) (Nat.succ_pos _)
    (fun i => pull u v (fun t => f (i::t))))

theorem pull_eq (u v : ℕ) (f : List ℕ → Trace A) :
    (pull u v f).erase = dice u v (fun t => (f t).erase) := by
  induction u generalizing v f with
  | zero => rfl
  | succ u ih =>
    cases v with
    | zero => rfl
    | succ v => simp only [pull,erase,dice,ih]

theorem pull_time (u v : ℕ) (f : List ℕ → Trace A) (h : ∀ y, (f y).fits k) :
    (pull u v f).fits (k+2+12*min v u) := by
  induction u generalizing v f with
  | zero => simpa [pull,units] using charge .terminal (h [])
  | succ u ih =>
    cases v with
    | zero => simpa [pull,units] using charge .terminal (h [])
    | succ v =>
      rw [pull,Nat.succ_min_succ,Nat.mul_succ,← Nat.add_assoc]
      apply charge .rank
      exact fun i => ih v _ (fun t => h (i::t))

end Trace
end Spanning.Stage.Word
