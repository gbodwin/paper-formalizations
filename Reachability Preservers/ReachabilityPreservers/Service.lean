import ReachabilityPreservers.Journal
namespace ReachabilityPreservers.Service
open Finset Counters Journal Schedule Uniform
variable {V : Type*} [DecidableEq V] {G P : Graph V} {S : Finset V} {k : ℕ}
  {x : Fin k → V × V} {w : Fin k → V → List V}

def Valid (G : Graph V) (S : Finset V) (x : Fin k → V × V) (w : Fin k → V → List V) :=
  ∀ i, ∀ s ∈ S, Trace s (x i) (live G s) (w i s) (live (G.erase (x i)) s)

theorem total {rank : V → ℕ} (dag : Ranked G rank) (S : Finset V) (x : Fin k → V × V) :
    ∃ w, Valid G S x w := by
  have h (i) (s : V) : ∃ L, Trace s (x i) (live G s) L (live (G.erase (x i)) s) := by
    obtain ⟨T,n,r⟩ := Counters.total s (x i) (live G s)
    obtain ⟨w,t,_⟩ := exists_trace r
    rw [← (exact_run dag r).1]
    exact ⟨w,t⟩
  exact ⟨fun i s => (h i s).choose,fun i s _ => (h i s).choose_spec⟩

/-- An interrupted source update restores its starting counters for every
prefix. Afterwards the winner's journal synchronizes any replica. -/
theorem sync (v : Valid G S x w) (i winner : Fin k) (s : V) (hs : s ∈ S) (q : ℕ) :
    let old := count s (live G s)
    let partialLog := (w i s).take q
    let recovered := restore (replay old partialLog) partialLog
    recovered = old ∧ replay recovered (w winner s) = count s (live (G.erase (x winner)) s) ∧
    partialLog.length ≤ q ∧ partialLog.length ≤ (w i s).length := by
  have r := rollback (v i s hs) q
  simp only [r,List.length_take]
  exact ⟨trivial,commit (v winner s hs),min_le_left _ _,min_le_right _ _⟩

def duration (S : Finset V) (w : Fin k → V → List V) (i : Fin k) :=
  S.card + ∑ s ∈ S, (w i s).length

def passes (P : Graph V) (S : Finset V) (d : V → V → ℕ)
    (w : Fin k → V → List V) (i : Fin k) :=
  decide (∀ s ∈ S, clear P s (d s) (w i s) = true)

noncomputable def initial (G : Graph V) (s : V) := count s (live G s)

theorem timing {rank : V → ℕ} (dag : Ranked G rank) (src : ∀ p ∈ P, p.1 ∈ S)
    (hx : x ∈ samples k G) (v : Valid G S x w) :
    duration S w = (fun i => scans S [] G (x i)) ∧
    passes P S (initial G) w = legal G P x := by
  have r (i) := trial dag (x i) P S src (fun s => live (G.erase (x i)) s)
    (fun s => (w i s).length) (fun s h => as_run (v i s h))
  refine ⟨funext fun i => (r i).2.2,?_⟩
  funext i
  have m := Fintype.mem_piFinset.mp hx i
  apply Bool.eq_iff_iff.mpr
  simp only [passes,legal,decide_eq_true_eq,mem_blocked,m,true_and,not_not,(r i).2.1]
  constructor
  · intro a p h
    exact (notify (v i p.1 (src p h)) P).2.mp (a p.1 (src p h)) p.2 h
  · intro a s hs
    exact (notify (v i s hs) P).2.mpr (fun t h => a (s,t) h)

def run (P : Graph V) (S : Finset V) (d : V → V → ℕ)
    (w : Fin k → V → List V) (limit : ℕ) : Option (Fin k) × ℕ :=
  let t := duration S w
  let chosen := sweep t (passes P S d w) 1 limit
  match chosen with
  | none => (none,k + ticks t limit)
  | some i => (some i,k + 2*ticks t (t i) + k*t i)

open scoped Classical in
theorem exact_row {rank : V → ℕ} (dag : Ranked G rank) (src : ∀ p ∈ P, p.1 ∈ S)
    (hx : x ∈ samples k G) (hs : 0 < S.card) (v : Valid G S x w) :
    let z := run P S (initial G) w (energy G S)
    (z.1.map x, z.2) =
      if h : failed G P x then (none,failedCharge G S x)
      else
        let a := winner G P (scans S) x h
        (some a,raceCharge G S x a) := by
  obtain ⟨a,b⟩ := timing dag src hx v
  simp only [run,a,b]
  split
  next m =>
    split
    · rename_i f
      have q := Schedule.fail hx f S
      exact Prod.ext rfl q.2
    next f =>
      have q := (Schedule.win hx hs f).1
      rw [m] at q
      contradiction
  next i m =>
    split
    next f =>
      have q := (Schedule.fail hx f S).1
      rw [m] at q
      contradiction
    next f =>
      obtain ⟨u,z⟩ := Schedule.win hx hs f
      rw [m,Option.map_some] at u
      simp only [Option.map_some,Option.some.injEq] at u ⊢
      rw [u]
      exact Prod.ext rfl z

end ReachabilityPreservers.Service
