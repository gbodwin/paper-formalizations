import RestorableShortestPaths.CoreWindowSuccess

/-! Bounded packet queues for truncated searches. The definitions and
proofs below are from the independent audit of c9d07df, QueueChecks.lean,
SHA-256 0ecb9029454ab1cc3be02abdea588892cb1b2c46209d79286f8434a35e069435.
The namespace and diagnostic commands differ. -/

namespace RestorableShortestPaths.Distributed.Truncated.RawQueue

open RestorableShortestPaths Distributed Truncated

variable {n m c bits L q d cap σ : Nat} {A : State n} {G : Graph (Fin n)}
    {net : Inputs n} {a : Shift (addresses₁ n) q}

def send (J : Jobs n bits m) (d cap t : Nat) (sh : Fin n → Shift m q) (U : Memory n m)
    (x : Fin n) :=
  (batch cap (transmit J d t (sh x) U x)).map (fun z => tag z.1 (wire z.2))

theorem decoded (J : Jobs n bits m) (d cap t : Nat) (sh : Fin n → Shift m q)
    (U : Memory n m) (x : Fin n) :
    (send J d cap t sh U x).filterMap (decodePacket n m bits) =
      batch cap (transmit J d t (sh x) U x) := by
  simp [send,List.filterMap_map,packet_decode]

theorem limits (h : WireLimit n c bits q) (hm : m ≤ n^5) (J : Jobs n bits m) (d cap t : Nat)
    (sh : Fin n → Shift m q) (U : Memory n m) (x : Fin n) :
    (send J d cap t sh U x).length ≤ cap ∧
      ∀ word ∈ send J d cap t sh U x, word.length ≤ allowance n c := by
  refine ⟨?_,?_⟩
  · rw [send,List.length_map]
    exact batch_bound _ _
  · intro w hw
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    exact h.data hm z.1 z.2

theorem sends_local {J J' : Jobs n bits m} {x : Fin n} {U V : Memory n m}
    {a b : Fin n → Shift m q} (hU : ∀ i, U i x = V i x) (ha : a x = b x)
    (he : ∀ i, (J i).source = (J' i).source ∧ (J i).offset x = (J' i).offset x)
    (d cap t : Nat) : send J d cap t a U x = send J' d cap t b V x := by
  have hh : transmit J d t (a x) U x = transmit J' d t (b x) V x := by
    funext i
    simp only [transmit,ha,Search.sent,(he i).1,(he i).2,hU]
  simp only [send,hh]

def input (J : Jobs n bits m) (d cap t : Nat) (sh : Fin n → Shift m q) (U : Memory n m)
    (i : Fin m) (x y : Fin n) :=
  if ((J i).net x).any (fun p => p.1 == y) then
    ((send J d cap t sh U y).filterMap (decodePacket n m bits)).lookup i
  else none

def step (J : Jobs n bits m) (d cap t : Nat) (sh : Fin n → Shift m q) (U : Memory n m) :
    Memory n m :=
  fun i x => if (J i).offset x = none then U i x
    else if On d t (sh x) i then tick (J i) x (t-(sh x i).val) (U i x) (input J d cap t sh U i x)
    else U i x

theorem step_eq (J : Jobs n bits m) (d cap t : Nat) (sh : Fin n → Shift m q) (U : Memory n m) :
    step J d cap t sh U = localPhase J d cap t sh U := by
  funext i x
  have he : tick (J i) x (t-(sh x i).val) (U i x) (input J d cap t sh U i x) =
      tick (J i) x (t-(sh x i).val) (U i x)
        (fun y => (batch cap (transmit J d t (sh y) U y)).lookup i) := by
    apply tick_local
    intro p hp
    have h : ((J i).net x).any (fun e => e.1 == p.1) = true :=
      List.any_eq_true.mpr ⟨p,hp,by simp⟩
    simp only [input,h,ite_true,decoded]
  simp only [step,localPhase,he]

def run (J : Jobs n bits m) (d cap : Nat) (sh : Fin n → Shift m q) : Nat → Memory n m
  | 0 => fun i => (J i).seed
  | t+1 => step J d cap t sh (run J d cap sh t)

theorem run_eq (J : Jobs n bits m) (d cap : Nat) (sh : Fin n → Shift m q) (t : Nat) :
    run J d cap sh t = localRun J d cap sh t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,step_eq,localRun]

theorem delayed (h : Delayed G A net bits σ L cap a) (fallback : Fin q) :
    run (singles A net bits L (2*L)) (L+2*L) cap (recovered A a (width L (2*L)) fallback)
      (L+2*L+q) = fun i => ((singles A net bits L (2*L)) i).run (L+2*L) := by
  rw [run_eq,h.localResult fallback,run₁,h.safe.result]

theorem plain_run (J : Jobs n bits m) (d cap : Nat) :
    run J d cap (fun _ => plain m) (d+1) = Truncated.result J d cap (plain m) := by
  have he : LocalShifts J (plain m) (fun _ => plain m) := fun _ _ _ => rfl
  rw [run_eq,he.run]
  rfl

theorem serial (h : Serial G A net bits σ L) :
    let B := 4*L
    let H := stored L B
    let k := capacity₁ σ H B
    let U := run (singles A net bits H B) (H+B) k (fun _ => plain _) (H+B+1)
    let J := nextJobs A U net bits L B
    run J (L+B) (capacity₂ σ L B) (fun _ => plain _) (L+B+1) =
      fun i => (J i).run (L+B) := by
  dsimp only
  rw [plain_run,plain_run]
  exact h.final.result

end RestorableShortestPaths.Distributed.Truncated.RawQueue
