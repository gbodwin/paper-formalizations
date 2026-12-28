import RestorableShortestPaths.PortCausality
namespace DeliveryBudget
open RestorableShortestPaths Binary Distributed Truncated Blocks Local

variable {n q m c bits σ H B k d : Nat}

def valid (n c k : Nat) (xs : Block) : Prop :=
  xs.length = k ∧ ∀ b, some b ∈ xs → b.length ≤ allowance n c

theorem padded {xs : List Bits} (h : PortMarks.bounded n c k xs) :
    valid n c k (pad k xs) ∧ (pad k xs).filterMap id = xs := by
  refine ⟨⟨pad_length _ _,fun b hb => h.2 b (pad_mem hb)⟩,?_⟩
  have blank (m : Nat) : (List.replicate m (none : Option Bits)).filterMap id = [] := by
    simp
  rw [pad,List.take_of_length_le h.1,List.filterMap_append,blank,List.append_nil]
  simp

theorem join {a b : Nat} {xs ys : Block} (h₁ : valid n c a xs) (h₂ : valid n c b ys) :
    valid n c (a+b) (xs++ys) := by
  refine ⟨by rw [List.length_append,h₁.1,h₂.1],?_⟩
  intro b h
  exact (List.mem_append.mp h).elim (h₁.2 b) (h₂.2 b)

def slots (k : Nat) (words : Nat → List Bits) (j : Nat) :=
  (List.range j).flatMap fun t => pad k (words t)

theorem slots_ok {words : Nat → List Bits} (h : ∀ t, PortMarks.bounded n c k (words t)) (j : Nat) :
    valid n c (j*k) (slots k words j) := by
  induction j with
  | zero => simp [valid,slots]
  | succ j ih =>
    rw [slots,List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.succ_mul]
    exact join ih (padded (h j)).1

def preparation (P : Neighbors n) (A : State n) (a : Shift (addresses₁ n) q)
    (bits σ H : Nat) (x y : Fin n) :=
  pad σ (PortMarks.offer σ A a x y) ++
    slots σ (fun j => PortMarks.packets σ (PortMarks.run P σ A a j x)) H ++
    PortMarks.base P A a bits σ H x

theorem preparation_ok (hn : 2 ≤ n) (limit : WireLimit n c bits q)
    (P : Neighbors n) (A : State n) (a : Shift (addresses₁ n) q)
    (σ H : Nat) (x y : Fin n) :
    valid n c (prepare σ H) (preparation P A a bits σ H x y) := by
  have caps (j : Nat) := PortMarks.limits limit σ A a x y (PortMarks.run P σ A a j x)
  refine join (join (padded (caps 0).1).1 (slots_ok (fun j => (caps j).2) H)) ?_
  exact ⟨stream_cost ..,fun _ h => stream_width limit (ids_bound hn) id h⟩

def search (J : Jobs n bits m) (d cap : Nat) (sh : Fin n → Shift m q) (j : Nat) (x : Fin n) :=
  slots cap (fun t => RawQueue.send J d cap t sh (RawQueue.run J d cap sh t) x) j

theorem search_ok (limit : WireLimit n c bits q) (hm : m ≤ n^5)
    (J : Jobs n bits m) (d cap : Nat) (sh : Fin n → Shift m q) (j : Nat) (x : Fin n) :
    valid n c (j*cap) (search J d cap sh j x) :=
  slots_ok (fun t => RawQueue.limits limit hm J d cap t sh _ x) j

def exchanges (P : Neighbors n) (raw : Mail n) (A : State n)
    (U : Memory n (addresses₁ n)) (bits σ H B : Nat) (x : Fin n) :=
  let R := baseFrom bits σ (stored H B) raw
  slots (capacity₁ σ H B) (fun j => PortRelay.outgoing P R U H B σ j x) H ++
    PortRelay.lower P raw A U bits σ H B x

theorem relay_ok (hn : 2 ≤ n) (limit : WireLimit n c bits q)
    (P : Neighbors n) (raw : Mail n) (A : State n) (U : Memory n (addresses₁ n))
    (σ H B : Nat) (x : Fin n) :
    valid n c (H*capacity₁ σ H B + capacity₁ σ H B*(H+2)) (exchanges P raw A U bits σ H B x) := by
  unfold exchanges
  dsimp only
  apply join
  · apply slots_ok
    intro j
    exact PortRelay.limits limit (ids₁_bound hn) _ _
  · exact ⟨stream_cost ..,fun _ h => stream_width limit (ids₁_bound hn) (Blocks.source n) h⟩

def delayed (P : Neighbors n) (A : State n) (net : Inputs n) (bits σ L k : Nat)
    (a : Shift (addresses₁ n) (delaySize σ L)) (x y : Fin n) :=
  let B := 2*L
  let H := stored L B
  let raw := PortMarks.base P A a bits σ H
  let J := readSingles net bits σ L B raw
  let shifts := PortMarks.delays P σ A a (width L B) (zeroDelay σ L)
  preparation P A a bits σ H x y ++ search J (L+B) (3*k) shifts (L+B+delaySize σ L) x

theorem delayed_ok {L : Nat} (hn : 2 ≤ n) (limit : WireLimit n c bits (delaySize σ L))
    (P : Neighbors n) (A : State n) (net : Inputs n) (k : Nat)
    (a : Shift (addresses₁ n) (delaySize σ L)) (x y : Fin n) :
    valid n c (delayedRounds σ L k) (delayed P A net bits σ L k a x y) := by
  unfold delayed delayedRounds
  dsimp only
  exact join (preparation_ok hn limit ..) (search_ok limit (ids₁_bound hn) ..)

def serial (P : Neighbors n) (A : State n) (net : Inputs n) (bits σ T : Nat) (x y : Fin n) :=
  let B := 4*T
  let H := stored T B
  let raw := PortMarks.base P A (plain _) bits σ (stored H B)
  let J := readSingles net bits σ H B raw
  let cap := capacity₁ σ H B
  let U := RawQueue.run J (H+B) cap (fun _ => plain _) (H+B+1)
  let lower := PortRelay.lower P raw A U bits σ H B
  let K := readDoubles net bits σ T B raw lower
  preparation P A (plain _) bits σ (stored H B) x y ++
    search J (H+B) cap (fun _ => plain _) (H+B+1) x ++
    exchanges P raw A U bits σ H B x ++
    search K (T+B) (capacity₂ σ T B) (fun _ => plain _) (T+B+1) x

theorem serial_ok (hn : 2 ≤ n) (limit : WireLimit n c bits 1)
    (P : Neighbors n) (A : State n) (net : Inputs n) (σ T : Nat) (x y : Fin n) :
    valid n c (serialRounds σ T) (serial P A net bits σ T x y) := by
  unfold serial serialRounds
  dsimp only
  rw [Nat.add_assoc (_ + _ * _) (_ * _) (_ * (_+2))]
  exact join (join (join (preparation_ok hn limit ..) (search_ok limit (ids₁_bound hn) ..))
    (relay_ok hn limit ..)) (search_ok limit (ids₂_bound n) ..)

#print axioms padded
#print axioms delayed_ok
#print axioms serial_ok
end DeliveryBudget
