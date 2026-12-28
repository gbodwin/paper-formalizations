import RestorableShortestPaths.CoreDoubleCount

/-!
# Reading the actual physical simulation memories

These functions take the outputs of the bounded-capacity queues. In
particular the two-failure jobs read records recovered from the previous
physical stage. The definitions never consult the reference path family.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n m bits L B H cap q d : Nat} {A : State n} {net : Inputs n}
    {J : Jobs n bits m} {a : Shift m q}

def publish (J : Key (Fin n)) (D : Data n) (base ans : Cell n)
    (L B : Nat) (x : Fin n) : Option (Label n) := do
  let r ← base x
  let a ← ans x
  if allNear J D x L ∧ a.hops ≤ r.hops+B then some a else none

def posted₁ (A : State n) (U : Memory n (addresses₁ n)) (s : Fin n) (e : Arc (Fin n))
    (L B : Nat) :=
  publish (one e) (data₀ (row A s) L B) (row A s) (U (id₁ n (s,e))) L B

def published₁ (A : State n) (U : Memory n (addresses₁ n)) (L : Nat) : Finset (Arc (Fin n)) :=
  Finset.univ.filter fun z => ∃ s e,
    (posted₁ A U s e L (2*L) z.2).bind Label.parent = some z.1

def plan₁ (A : State n) (U : Memory n (addresses₁ n)) (s : Fin n) (e : Arc (Fin n))
    (L B H : Nat) : Plan n :=
  let offsets := offset (one e) (data₀ (row A s) L B) L B
  ⟨fun x => if (offsets x).isSome then (U (id₁ n (s,e)) x).bind Label.parent else none,
    fun x => (basePlan (row A s)).collect H x⟩

def intermediate (A : State n) (U : Memory n (addresses₁ n)) (s : Fin n) (H B : Nat) :
    Data n :=
  fun x K => match K with
    | [g] => if tested (row A s) H g x then
        (posted₁ A U s g H B x).map fun l => Record.mk l ((plan₁ A U s g H B H).collect H x)
      else gather (row A s) H x
    | _ => none

def nextJobs (A : State n) (U : Memory n (addresses₁ n)) (net : Inputs n) (bits L B : Nat) :
    Jobs n bits (addresses₂ n) :=
  fun i => let z := (id₂ n).symm i
           search (two z.2.1 z.2.2) (intermediate A U z.1 (stored L B) B) net z.1 bits L B

def published₂ (A : State n) (U : Memory n (addresses₁ n)) (V : Memory n (addresses₂ n))
    (L : Nat) : Finset (Arc (Fin n)) :=
  Finset.univ.filter fun z => ∃ s e g,
    (publish (two e g) (intermediate A U s (stored L (4*L)) (4*L))
      (row A s) (V (id₂ n (s,e,g))) L (4*L) z.2).bind Label.parent = some z.1

def result (J : Jobs n bits m) (d cap : Nat) (a : Shift m q) :=
  simulate J d cap a (d+q)

def plain (m : Nat) : Shift m 1 := fun _ => 0

def run₁ (A : State n) (net : Inputs n) (bits L B cap : Nat) (a : Shift (addresses₁ n) q) :=
  result (singles A net bits L B) (L+B) cap a

def run₂ (A : State n) (net : Inputs n) (bits L B cap₁ cap₂ : Nat) :=
  let U := run₁ A net bits (stored L B) B cap₁ (plain _)
  result (nextJobs A U net bits L B) (L+B) cap₂ (plain _)

theorem NoOverflow.result (h : NoOverflow J d cap a) :
    Truncated.result J d cap a = fun i => (J i).run d :=
  funext h.finish

theorem run₁_at {a : Shift (addresses₁ n) q}
    (h : NoOverflow (singles A net bits L B) (L+B) cap a) (s : Fin n) (e : Arc (Fin n)) :
    run₁ A net bits L B cap a (id₁ n (s,e)) =
      (single (row A s) net s e bits L B).run (L+B) := by
  simp only [run₁,h.result,singles_id]

theorem posted₁_eq {a : Shift (addresses₁ n) q}
    (h : NoOverflow (singles A net bits L B) (L+B) cap a) (s : Fin n) (e : Arc (Fin n)) :
    posted₁ A (run₁ A net bits L B cap a) s e L B = oneReport (row A s) net s e bits L B := by
  rw [posted₁,run₁_at h]
  rfl

theorem published₁_eq {a : Shift (addresses₁ n) q}
    (h : NoOverflow (singles A net bits L (2*L)) (L+2*L) cap a) :
    published₁ A (run₁ A net bits L (2*L) cap a) L = oneEdges A net bits L := by
  ext ⟨y,x⟩
  simp only [published₁,oneEdges,Finset.mem_filter,posted₁_eq h]

theorem plan₁_eq {a : Shift (addresses₁ n) q}
    (h : NoOverflow (singles A net bits L B) (L+B) cap a) (s : Fin n) (e : Arc (Fin n)) :
    plan₁ A (run₁ A net bits L B cap a) s e L B H = onePlan (row A s) net s e bits L B H := by
  simp only [plan₁,run₁_at h]
  rfl

theorem intermediate_eq {a : Shift (addresses₁ n) q}
    (h : NoOverflow (singles A net bits H B) (H+B) cap a) (s : Fin n) :
    intermediate A (run₁ A net bits H B cap a) s H B = lowerRows (row A s) net s bits H B := by
  funext x K
  simp only [intermediate,lowerRows,oneRecord,posted₁_eq h,plan₁_eq h]
  rfl

theorem nextJobs_eq {a : Shift (addresses₁ n) q}
    (h : NoOverflow (singles A net bits (stored L B) B) (stored L B+B) cap a) :
    nextJobs A (run₁ A net bits (stored L B) B cap a) net bits L B = doubles A net bits L B := by
  funext i
  simp only [nextJobs,doubles,intermediate_eq h]

theorem published₂_eq {cap₁ cap₂ : Nat}
    (h : NoOverflow (singles A net bits (stored L (4*L)) (4*L))
      (stored L (4*L)+4*L) cap₁ (plain _))
    (h' : NoOverflow (doubles A net bits L (4*L)) (L+4*L) cap₂ (plain _)) :
    published₂ A (run₁ A net bits (stored L (4*L)) (4*L) cap₁ (plain _))
      (run₂ A net bits L (4*L) cap₁ cap₂) L = twoEdges A net bits L := by
  ext ⟨y,x⟩
  simp only [published₂,run₂,nextJobs_eq h,h'.result,doubles_id,intermediate_eq h,
    twoEdges,Finset.mem_filter]
  rfl

end RestorableShortestPaths.Distributed.Truncated
