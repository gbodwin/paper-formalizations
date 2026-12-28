import RestorableShortestPaths.CoreFrameLocal
import RestorableShortestPaths.CoreTheorem9

/-!
# Local job inputs and publication bits from streams

The bit values in these publications are computed directly from the
received records, local row and final queues. Their computation has no
access to a list of records sent on any nonincident port.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

variable {n bits H L B σ q cap T : Nat} {G : Graph (Fin n)} {A : State n}
    {a : Shift (addresses₁ n) q} {U : Memory n (addresses₁ n)}
    {s x : Fin n} {e : Arc (Fin n)} {net : Inputs n}

def readSingles (net : Inputs n) (bits σ L B : Nat) (raw : Mail n) :
    Jobs n bits (addresses₁ n) :=
  fun i => let z := (id₁ n).symm i
           let R := baseView net bits σ (stored L B) raw z.1
           localSearch (one z.2) R net z.1 bits L B

def readDoubles (net : Inputs n) (bits σ L B : Nat) (raw lower : Mail n) :
    Jobs n bits (addresses₂ n) :=
  fun i => let z := (id₂ n).symm i
           let R := lowerView net bits σ (stored L B) B raw lower z.1
           localSearch (two z.2.1 z.2.2) R net z.1 bits L B

def voted₁ (A : State n) (U : Memory n (addresses₁ n)) (net : Inputs n)
    (bits σ L : Nat) (raw : Mail n) : Notices n :=
  fun x y => decide (∃ s e, (publish (one e) (baseView net bits σ (stored L (2*L)) raw s x)
    (row A s) (U (id₁ n (s,e))) L (2*L) x).bind Label.parent = some y)

def voted₂ (A : State n) (V : Memory n (addresses₂ n)) (net : Inputs n)
    (bits σ T : Nat) (raw lower : Mail n) : Notices n :=
  fun x y => decide (∃ s e g, (publish (two e g)
    (lowerView net bits σ (stored T (4*T)) (4*T) raw lower s x)
    (row A s) (V (id₂ n (s,e,g))) T (4*T) x).bind Label.parent = some y)

theorem base_match (h : Preparation G A a bits σ (stored L B)) (s : Fin n) :
    View net (baseView net bits σ (stored L B) (sendBase A bits σ (stored L B)) s)
      (data₀ (row A s) L B) := by
  rw [← baseFrom_eq h]
  exact view_base

theorem lower_match (h : Preparation G A a bits σ (stored H B))
    (ht : ∀ x, Frameable bits H (capacity₁ σ H B) (records A U H B x)) (s : Fin n) :
    View net (lowerView net bits σ H B (sendBase A bits σ (stored H B))
      (sendLower A U bits σ H B) s) (intermediate A U s H B) := by
  rw [← lowerFrom_eq h ht]
  exact view_lower

theorem singles_match (h : Preparation G A a bits σ (stored L B)) (net : Inputs n) :
    readSingles net bits σ L B (sendBase A bits σ (stored L B)) = singles A net bits L B := by
  funext i
  exact (base_match h _).search _ _ _ _ _

theorem doubles_match (h : Preparation G A a bits σ (stored (stored L B) B))
    (ht : ∀ x, Frameable bits (stored L B) (capacity₁ σ (stored L B) B)
      (records A U (stored L B) B x)) (net : Inputs n) :
    readDoubles net bits σ L B (sendBase A bits σ (stored (stored L B) B))
      (sendLower A U bits σ (stored L B) B) = nextJobs A U net bits L B := by
  funext i
  exact (lower_match h ht _).search _ _ _ _ _

theorem vote₁_match (h : Preparation G A a bits σ (stored L (2*L)))
    (U : Memory n (addresses₁ n)) (net : Inputs n) :
    voted₁ A U net bits σ L (sendBase A bits σ (stored L (2*L))) = oneNote A U L := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [voted₁,oneNote,decide_eq_true_eq]
  simp only [posted₁,(base_match (net := net) h _).post]

theorem vote₂_match (h : Preparation G A a bits σ (stored (stored T (4*T)) (4*T)))
    (ht : ∀ x, Frameable bits (stored T (4*T)) (capacity₁ σ (stored T (4*T)) (4*T))
      (records A U (stored T (4*T)) (4*T) x))
    (V : Memory n (addresses₂ n)) (net : Inputs n) :
    voted₂ A V net bits σ T (sendBase A bits σ (stored (stored T (4*T)) (4*T)))
      (sendLower A U bits σ (stored T (4*T)) (4*T)) = twoNote A U V T := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [voted₂,twoNote,decide_eq_true_eq,(lower_match (net := net) h ht _).post]

end RestorableShortestPaths.Distributed.Truncated.Blocks
