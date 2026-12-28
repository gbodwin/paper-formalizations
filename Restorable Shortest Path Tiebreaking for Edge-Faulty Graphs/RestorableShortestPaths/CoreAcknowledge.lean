import RestorableShortestPaths.CorePopulation

/-!
# One final bit on each oriented port

Each processor knows the incoming arcs selected from its own labels and
published records. The bit sent to neighbor y says whether y was chosen.
The disjunction of that bit and the reverse bit gives the incident edges
of the undirected output.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Local

abbrev Notices (n : Nat) := Fin n → Fin n → Bool

variable {n m q σ bits j L T cap : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {E F : Finset (Arc (Fin n))} {a b : Notices n} {A : State n} {net : Inputs n}
    {S R Q : Finset (Fin n)}

def Reports (a : Notices n) (E : Finset (Arc (Fin n))) : Prop :=
  ∀ x y, a x y = true ↔ (y,x) ∈ E

def acknowledge (P : Neighbors n) (a : Notices n) (x y : Fin n) : Bool :=
  decide (y ∈ P x) && (a x y || a y x)

def Known (P : Neighbors n) (a : Notices n) (E : Finset (Arc (Fin n))) : Prop :=
  ∀ x y, acknowledge P a x y = true ↔ (graphOf E).adj x y

theorem Reports.known (h : Reports a E) (hp : Input G P) (he : Subgraph (graphOf E) G) :
    Known P a E := by
  intro x y
  simp only [acknowledge,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,h x y,h y x,hp x y]
  constructor
  · rintro ⟨hxy,hh⟩
    exact ⟨fun h => G.loopless (h ▸ hxy),hh.symm⟩
  · exact fun h => ⟨he h,h.2.symm⟩

def merge (a b : Notices n) : Notices n := fun x y => a x y || b x y

theorem Reports.union (ha : Reports a E) (hb : Reports b F) :
    Reports (merge a b) (E ∪ F) := by
  intro x y
  rw [merge,Bool.or_eq_true,ha,hb,Finset.mem_union]

def baseNote (A : State n) : Notices n := fun x y => decide (y ∈ parents (A x))

theorem baseNote_reports (A : State n) : Reports (baseNote A) (selected A) := by
  intro x y
  simp [baseNote,mem_selected,parents]

def oneNote (A : State n) (U : Memory n (addresses₁ n)) (L : Nat) : Notices n :=
  fun x y => decide (∃ s e, (posted₁ A U s e L (2*L) x).bind Label.parent = some y)

theorem oneNote_reports (A : State n) (U : Memory n (addresses₁ n)) (L : Nat) :
    Reports (oneNote A U L) (published₁ A U L) := by
  intro x y
  simp [oneNote,published₁]

def twoNote (A : State n) (U : Memory n (addresses₁ n)) (V : Memory n (addresses₂ n))
    (L : Nat) : Notices n :=
  fun x y => decide (∃ s e g, (publish (two e g) (intermediate A U s (stored L (4*L)) (4*L))
    (row A s) (V (id₂ n (s,e,g))) L (4*L) x).bind Label.parent = some y)

theorem twoNote_reports (A : State n) (U : Memory n (addresses₁ n))
    (V : Memory n (addresses₂ n)) (L : Nat) :
    Reports (twoNote A U V L) (published₂ A U V L) := by
  intro x y
  simp [twoNote,published₂]

def notice₂ (net : Inputs n) (bits j : Nat) (S R : Finset (Fin n)) (L cap : Nat)
    (a : Shift (addresses₁ n) q) : Notices n :=
  let A := live net bits S j
  let U := run₁ A net bits L (2*L) cap a
  merge (baseNote (live net bits (S ∪ R) j)) (oneNote A U L)

def notice₃ (net : Inputs n) (bits j σ : Nat) (S R Q : Finset (Fin n)) (L T cap : Nat)
    (a : Shift (addresses₁ n) q) : Notices n :=
  let A := live net bits S j
  let B := 4*T
  let H := stored T B
  let k₁ := capacity₁ σ H B
  let k₂ := capacity₂ σ T B
  let U := run₁ A net bits H B k₁ (plain _)
  let V := run₂ A net bits T B k₁ k₂
  merge (notice₂ net bits j (S ∪ R) Q L cap a) (twoNote A U V T)

theorem reports₂ (a : Shift (addresses₁ n) q) :
    Reports (notice₂ net bits j S R L cap a) (physical₂ net bits j S R L cap a) :=
  (baseNote_reports _).union (oneNote_reports _ _ _)

theorem reports₃ (a : Shift (addresses₁ n) q) :
    Reports (notice₃ net bits j σ S R Q L T cap a) (physical₃ net bits j σ S R Q L T cap a) :=
  (reports₂ a).union (twoNote_reports _ _ _ _)

end RestorableShortestPaths.Distributed.Truncated
