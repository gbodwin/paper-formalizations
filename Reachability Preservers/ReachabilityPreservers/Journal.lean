import ReachabilityPreservers.Schedule
namespace ReachabilityPreservers.Journal
open Finset Counters
variable {V : Type*} [DecidableEq V] {s : V} {e : V × V} {G P T U : Graph V}
  {L : List V}

/-- One entry stores the counter decremented by a queue pop. -/
inductive Trace (s : V) (e : V × V) : Graph V → List V → Graph V → Prop
  | stop {A} (done : queue s e A = ∅) : Trace s e A [] A
  | step {A B a w} (pop : a ∈ queue s e A) (tail : Trace s e (A.erase a) w B) :
      Trace s e A (a.2::w) B

theorem exists_trace {n : ℕ} (r : Counters.Run s e U T n) :
    ∃ w, Trace s e U w T ∧ w.length = n := by
  induction r with
  | stop z => exact ⟨[],.stop z,rfl⟩
  | step h _ ih =>
    obtain ⟨w,r,rfl⟩ := ih
    exact ⟨_,.step h r,rfl⟩

theorem as_run (r : Trace s e U L T) : Counters.Run s e U T L.length := by
  induction r with
  | stop z => exact .stop z
  | step h _ ih => exact .step h ih

def dec (d : V → ℕ) (a v : V) := d v - if a = v then 1 else 0
def inc (d : V → ℕ) (a v : V) := d v + if a = v then 1 else 0

def replay (d : V → ℕ) : List V → (V → ℕ)
  | [] => d
  | a::w => replay (dec d a) w

def restore (d : V → ℕ) : List V → (V → ℕ)
  | [] => d
  | a::w => inc (restore d w) a

def clear (P : Graph V) (s : V) (d : V → ℕ) : List V → Bool
  | [] => true
  | a::w => decide (d a ≠ 1 ∨ (s,a) ∉ P) && clear P s (dec d a) w

theorem down {a : V × V} (p : a ∈ queue s e U) :
    dec (count s U) a.2 = count s (U.erase a) := by
  funext v
  unfold dec
  have t := decrement (mem_filter.mp p).1 s v
  omega

theorem up {a : V × V} (p : a ∈ queue s e U) :
    inc (count s (U.erase a)) a.2 = count s U :=
  funext (decrement (mem_filter.mp p).1 s)

theorem rollback (r : Trace s e U L T) (i : ℕ) :
    restore (replay (count s U) (L.take i)) (L.take i) = count s U := by
  induction r generalizing i with
  | stop _ => simp [replay,restore]
  | step p _ ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.take_succ_cons,replay,down p,restore,ih,up p]

theorem commit (r : Trace s e U L T) : replay (count s U) L = count s T := by
  induction r with
  | stop _ => rfl
  | step p _ ih => rw [replay,down p,ih]

theorem notify (r : Trace s e U L T) (P : Graph V) :
    (∀ v, count s T v ≤ count s U v) ∧
    (clear P s (count s U) L = true ↔
      ∀ v, (s,v) ∈ P → 0 < count s U v → 0 < count s T v) := by
  induction r with
  | stop _ => exact ⟨fun _ => le_rfl,iff_of_true rfl (fun _ _ => id)⟩
  | @step A B a w p _ ih =>
    have h := decrement (mem_filter.mp p).1 s
    refine ⟨fun v => (ih.1 v).trans (by have := h v; omega),?_⟩
    rw [clear,down p,Bool.and_eq_true,decide_eq_true_eq,ih.2]
    constructor
    · rintro ⟨z,t⟩ v m l
      apply t v m
      have := h v
      split at this
      next eq => subst v; have t := z.resolve_right (not_not.mpr m); omega
      omega
    intro u
    constructor
    · by_cases z : (s,a.2) ∈ P
      · left
        intro one
        have := h a.2
        rw [ite_eq_left rfl] at this
        have := ih.1 a.2
        have := u a.2 z (by omega)
        omega
      exact .inr z
    intro v m l
    have := h v
    exact u v m (by omega)

end ReachabilityPreservers.Journal
