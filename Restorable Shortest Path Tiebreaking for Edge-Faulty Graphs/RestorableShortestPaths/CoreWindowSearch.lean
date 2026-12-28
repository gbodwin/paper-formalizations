import RestorableShortestPaths.CoreCritical

/-!
# Synchronous search in a bounded window

Each independent search uses a local optional depth offset. Only vertices
with a defined offset participate. Seed labels arrive before the search.
The hop clock starts at the offset and a vertex broadcasts its first
settled label exactly once, retaining it permanently. A guard suppresses
out-of-range tentative labels. Proofs below do not require a bound on
the weight or length of arbitrary tentative walks.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n bits i j : Nat} {x y s : Fin n} {a : Label n}

def FitsLabel (bits : Nat) (a : Label n) : Prop :=
  a.hops < n+1 ∧ 0 ≤ a.weight ∧ a.weight < (2:Int)^bits

instance (bits : Nat) (a : Label n) : Decidable (FitsLabel bits a) := by
  unfold FitsLabel
  infer_instance

def freeze (j : Nat) (off : Option Nat) (l : Option (Label n)) : Bool :=
  match off,l with
  | none,_ => true
  | some d,some a => decide (a.hops ≤ d+j)
  | some _,none => false

def send (bits j : Nat) (s : Fin n) (off : Option Nat) (l : Option (Label n)) :
    Option (Packet n bits) :=
  match off,l with
  | some d,some a =>
    if a.hops = d+j ∧ FitsLabel bits a then some (packet bits s a) else none
  | _,_ => none

theorem send_iff {off : Option Nat} {l : Option (Label n)} {p : Packet n bits} :
    send bits j s off l = some p ↔
      ∃ d a, off = some d ∧ l = some a ∧ a.hops = d+j ∧
        FitsLabel bits a ∧ p = packet bits s a := by
  cases off <;> cases l <;> simp [send]
  grind

theorem receive_fits {w : Arc (Fin n) → Int} {q : Route (Fin n)}
    (h : FitsLabel bits (label w q)) :
    receive y (w (y,x)) (packet bits s (label w q)) = label w (q ++ [(y,x)]) := by
  obtain ⟨hl,hn,hu⟩ := h
  change q.length < n+1 at hl
  change 0 ≤ cost w q at hn
  change cost w q < (2:Int)^bits at hu
  have ht : (cost w q).toNat < 2^bits := by
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg hn,Int.natCast_pow]
    exact hu
  simp [receive,packet,label,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ht,Int.toNat_of_nonneg hn]

abbrev Cell (n : Nat) := Fin n → Option (Label n)

structure Search (n bits : Nat) where
  source : Fin n
  net : Inputs n
  offset : Fin n → Option Nat
  seed : Cell n

namespace Search

variable (A : Search n bits) {U : Cell n}

def sent (j : Nat) (U : Cell n) (x : Fin n) : Option (Packet n bits) :=
  send bits j A.source (A.offset x) (U x)

def next (j : Nat) (U : Cell n) (x : Fin n) : Option (Label n) :=
  if freeze j (A.offset x) (U x) then U x else
    best (pool (A.net x) (fun _ => U x) (A.sent j U) A.source)

def run : Nat → Cell n
  | 0 => A.seed
  | j+1 => A.next j (run j)

def output (j : Nat) (x : Fin n) := A.sent j (A.run j) x

theorem next_local {U W : Cell n}
    (hx : U x = W x) (h : ∀ p ∈ A.net x, A.sent j U p.1 = A.sent j W p.1) :
    A.next j U x = A.next j W x := by
  have ha := advance_local (A.net x) (fun _ => W x) h
  unfold next
  rw [hx]
  exact if_congr Iff.rfl rfl (congrFun ha A.source)

theorem locked {d : Nat} (hd : A.offset x = some d) (ha : A.run i x = some a)
    (hl : a.hops ≤ d+i) (hij : i ≤ j) : A.run j x = some a := by
  induction j, hij using Nat.le_induction with
  | base => exact ha
  | succ j hij ih =>
    rw [run,next,ih,hd]
    simp [freeze,show a.hops ≤ d+j by omega]

theorem once {p q : Packet n bits} (hp : A.output i x = some p)
    (hq : A.output j x = some q) : i = j := by
  obtain ⟨d,a,hd,ha,hl,_⟩ := send_iff.mp hp
  obtain ⟨d',b,hd',hb,hl',_⟩ := send_iff.mp hq
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  rcases Nat.le_total i j with hij | hji
  · obtain rfl := Option.some.inj (hb.symm.trans (A.locked hd ha hl.le hij))
    omega
  · obtain rfl := Option.some.inj (ha.symm.trans (A.locked hd hb hl'.le hji))
    omega

end Search

end RestorableShortestPaths.Distributed.Truncated
