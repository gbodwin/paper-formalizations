import RestorableShortestPaths.CoreTagged

/-!
# Simulation of delayed bounded searches by local queues

A physical phase consists of cap slots. Only a participant needs the
delay of its job. Senders form tagged queues from the current states and
receivers use the packets on the surviving incoming ports. The trace
used for counting is absent from the program. The induction on phases
proves that the ideal independent searches are reproduced, even with
different delays for different jobs.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {m n bits d q cap t : Nat} {i : Fin m} {x : Fin n}

abbrev Jobs (n bits m : Nat) := Fin m → Search n bits
abbrev Shift (m q : Nat) := Fin m → Fin q
abbrev Memory (n m : Nat) := Fin m → Cell n

def On (d t : Nat) (a : Shift m q) (i : Fin m) : Prop :=
  (a i).val ≤ t ∧ t < (a i).val+d

instance (d t : Nat) (a : Shift m q) (i : Fin m) : Decidable (On d t a i) := by
  unfold On
  infer_instance

def transmit (J : Jobs n bits m) (d t : Nat) (a : Shift m q) (U : Memory n m)
    (x : Fin n) (i : Fin m) : Option (Packet n bits) :=
  if (J i).offset x = none then none
  else if On d t a i then (J i).sent (t-(a i).val) (U i) x else none

def tick (A : Search n bits) (x : Fin n) (j : Nat) (v : Option (Label n))
    (recv : Fin n → Option (Packet n bits)) :=
  if freeze j (A.offset x) v then v else best (pool (A.net x) (fun _ => v) recv A.source)

theorem tick_local (A : Search n bits) (x : Fin n) (j : Nat) (v : Option (Label n))
    {u z : Fin n → Option (Packet n bits)} (he : ∀ p ∈ A.net x, u p.1 = z p.1) :
    tick A x j v u = tick A x j v z := by
  unfold tick
  exact if_congr Iff.rfl rfl (congrFun (advance_local (A.net x) (fun _ => v) he) A.source)

def phase (J : Jobs n bits m) (d cap t : Nat) (a : Shift m q) (U : Memory n m) :
    Memory n m :=
  let senders := fun y => batch cap (transmit J d t a U y)
  fun i x => if (J i).offset x = none then U i x
    else if On d t a i then tick (J i) x (t-(a i).val) (U i x)
      (fun y => (senders y).lookup i)
    else U i x

def simulate (J : Jobs n bits m) (d cap : Nat) (a : Shift m q) : Nat → Memory n m
  | 0 => fun i => (J i).seed
  | t+1 => phase J d cap t a (simulate J d cap a t)

def ideal (J : Jobs n bits m) (d t : Nat) (a : Shift m q) : Memory n m :=
  fun i => (J i).run (min d (t-(a i).val))

def NoOverflow (J : Jobs n bits m) (d cap : Nat) (a : Shift m q) : Prop :=
  ∀ t, t < d+q → ∀ x, (present (transmit J d t a (ideal J d t a) x)).card ≤ cap

variable {J : Jobs n bits m} {a : Shift m q}

theorem transmit_on (h : On d t a i) (U : Memory n m) (x : Fin n) :
    transmit J d t a U x i = (J i).sent (t-(a i).val) (U i) x := by
  by_cases hh : (J i).offset x = none
  · cases he : U i x <;> simp [transmit,Search.sent,send,hh,he]
  · simp [transmit,hh,h]

theorem transmit_iff :
    i ∈ present (transmit J d t a (ideal J d t a) x) ↔
      On d t a i ∧ ((J i).output (t-(a i).val) x).isSome = true := by
  rw [mem_present]
  by_cases h : On d t a i
  · have hl : t-(a i).val ≤ d := by unfold On at h;omega
    rw [transmit_on h,ideal,min_eq_right hl,and_iff_right h]
    rfl
  · simp [transmit,h]

theorem NoOverflow.phase_ideal (h : NoOverflow J d cap a) (ht : t < d+q) :
    phase J d cap t a (ideal J d t a) = ideal J d (t+1) a := by
  funext i x
  dsimp only [phase]
  by_cases hon : On d t a i
  · have h₁ : min d (t-(a i).val) = t-(a i).val := by unfold On at hon;omega
    have h₂ : min d (t+1-(a i).val) = t-(a i).val+1 := by unfold On at hon;omega
    have hm (y : Fin n) :
        (batch cap (transmit J d t a (ideal J d t a) y)).lookup i =
          (J i).sent (t-(a i).val) ((J i).run (t-(a i).val)) y := by
      rw [batch_lookup (h _ ht _),transmit_on hon,ideal,h₁]
    simp only [hm,ideal,h₁,h₂,ite_eq_left hon,Search.run]
    split
    · rename_i hh
      rw [Search.next,hh]
      simp [freeze]
    · rfl
  · have h₁ : min d (t+1-(a i).val) = min d (t-(a i).val) := by unfold On at hon;omega
    simp [hon,ideal,h₁]

theorem NoOverflow.simulate_eq (h : NoOverflow J d cap a) (ht : t ≤ d+q) :
    simulate J d cap a t = ideal J d t a := by
  induction t with
  | zero => funext i; simp [simulate,ideal,Search.run]
  | succ t ih =>
    rw [simulate,ih (by omega)]
    exact h.phase_ideal ht

theorem NoOverflow.finish (h : NoOverflow J d cap a) (i : Fin m) :
    simulate J d cap a (d+q) i = (J i).run d := by
  rw [h.simulate_eq (Nat.le_refl _),ideal,min_eq_left (by omega)]

end RestorableShortestPaths.Distributed.Truncated
