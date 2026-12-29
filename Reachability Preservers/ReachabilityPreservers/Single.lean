import ReachabilityPreservers.Draws
namespace ReachabilityPreservers.Thin
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G P : Graph V}
  {k b r j f : ℕ} {w : Level V}

abbrev Sampler (V : Type*) := ℕ → Level V → ℕ → Ticket V

/-- One execution, given a stream of tickets. A malformed tape is rejected.
A sampler receives the stage number, the current levels and a draw index. -/
def play (G P : Graph V) (k b r : ℕ) (tape : Sampler V) :
    ℕ → ℕ → Level V → Option (Graph V)
  | _, 0, _ => some G
  | i, fuel+1, u =>
    let T := pool u G ((i+1)*2^b-weight u G)
    let x : Fin ((i+1)*r) → Ticket V := fun a => tape i u a.val
    if ∀ a, x a ∈ T then
      match inspect G P k b u (draw x) with
      | .inl A => some A
      | .inr C => play G P k b r tape (i+1) fuel (raiseOn u C)
    else none

theorem accepts (tape : Sampler V) (A : Graph V)
    (run : play G P k b r tape j f w = some A) : A ∈ law G P k b r j f w := by
  induction f generalizing j w with
  | zero =>
    rw [play] at run
    rw [law,Multiset.mem_singleton,Option.some.inj run]
  | succ f ih =>
    rw [play] at run
    simp only at run
    split at run
    next h =>
      let x : Fin ((j+1)*r) → Ticket V := fun a => tape j w a.val
      have m : x ∈ space G w b j r := Fintype.mem_piFinset.mpr h
      rw [law,Multiset.mem_bind]
      refine ⟨x,mem_val.mpr m,?_⟩
      split
      next B z =>
        change inspect G P k b w (draw (fun a : Fin ((j+1)*r) => tape j w a.val)) = _ at z
        rw [z] at run
        exact Multiset.mem_replicate.mpr ⟨(total_pos _ _ _ _).ne',(Option.some.inj run).symm⟩
      next C z =>
        change inspect G P k b w (draw (fun a : Fin ((j+1)*r) => tape j w a.val)) = _ at z
        rw [z] at run
        exact ih run
    contradiction

theorem suffix (t u : Sampler V)
    (agree : ∀ i, j ≤ i → t i = u i) :
    play G P k b r t j f w = play G P k b r u j f w := by
  induction f generalizing j w with
  | zero => rfl
  | succ f ih =>
    rw [play,play,agree j le_rfl]
    simp only
    split
    · split
      · rfl
      exact ih (fun i h => agree i (by omega))
    rfl

def prepend (t : Sampler V) (j : ℕ) {n : ℕ} (x : Fin n → Ticket V) : Sampler V :=
  fun i w a => if i = j then if h : a < n then x ⟨a,h⟩ else .inr 0 else t i w a

theorem first (t : Sampler V) {x : Fin ((j+1)*r) → Ticket V}
    (m : x ∈ space G w b j r) :
    play G P k b r (prepend t j x) j (f+1) w =
      match inspect G P k b w (draw x) with
      | .inl A => some A
      | .inr C => play G P k b r t (j+1) f (raiseOn w C) := by
  have e : (fun i : Fin ((j+1)*r) => prepend t j x j w i.val) = x := by
    funext i
    simp [prepend]
  rw [play]
  simp only [e]
  have ok (i : Fin ((j+1)*r)) : prepend t j x j w i.val ∈ pool w G ((j+1)*2^b-weight w G) := by
    have q : prepend t j x j w i.val = x i := congrFun e i
    rw [q]
    exact Fintype.mem_piFinset.mp m i
  rw [ite_eq_left ok]
  split
  · rfl
  apply suffix
  intro i hi
  have ne : i ≠ j := by omega
  funext v a
  simp [prepend,ne]

theorem realizes {A : Graph V} {calls peak : ℕ} (p : Path G P k b r j f w A calls peak) :
    ∃ t, play G P k b r t j f w = some A := by
  induction p with
  | stop m eq =>
    exact ⟨_,(first (f := _) (k := k) (P := P) (fun _ _ _ => .inr 0) m).trans (by rw [eq])⟩
  | step m eq _ ih =>
    obtain ⟨u,r⟩ := ih
    refine ⟨_,(first (k := k) (P := P) u m).trans ?_⟩
    rw [eq]
    exact r

theorem play_iff (G P : Graph V) (k c : ℕ) (A : Graph V) :
    let b := levels (Fintype.card V)
    let r := block (Fintype.card V) k c
    A ∈ sample G P k c ↔
      ∃ t, play G P k b r t 0 (G.card*b+1) (fun _ => 0) = some A := by
  refine ⟨fun m => ?_,fun ⟨t,h⟩ => accepts t A h⟩
  have z : G.card ≤ 2^levels (Fintype.card V) := by
    apply (cap G).trans
    rw [levels,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _
  have opt : Preserves G G P := ⟨by rfl,fun _ _ => id⟩
  obtain ⟨_,_,path,_⟩ := trace k (block (Fintype.card V) k c) (G.card*levels (Fintype.card V)+1)
    opt (initial z G) (by omega) A m
  exact realizes path

end ReachabilityPreservers.Thin
