import RestorableShortestPaths.CoreFrameJobs

/-!
# Running truncated publications with stream receivers

The same delayed memory and both serial memories are now computed from
jobs seeded with the independently decoded incoming blocks. Success
implies exact equality to the notice bits used in the earlier proofs.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

variable {n bits H L B σ q cap T : Nat} {G : Graph (Fin n)} {A : State n}
    {a : Shift (addresses₁ n) q} {net : Inputs n}

def delayedVote (A : State n) (net : Inputs n) (bits σ L cap : Nat)
    (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  let B := 2*L
  let raw := sendBase A bits σ (stored L B)
  let inputs := readSingles net bits σ L B raw
  let words := recovered A a (width L B) fallback
  let U := localRun inputs (L+B) cap words (L+B+q)
  voted₁ A U net bits σ L raw

def serialVote (A : State n) (net : Inputs n) (bits σ T : Nat) : Notices n :=
  let B := 4*T
  let H := stored T B
  let raw := sendBase A bits σ (stored H B)
  let inputs := readSingles net bits σ H B raw
  let U := result inputs (H+B) (capacity₁ σ H B) (plain _)
  let lower := sendLower A U bits σ H B
  let jobs := readDoubles net bits σ T B raw lower
  let V := result jobs (T+B) (capacity₂ σ T B) (plain _)
  voted₂ A V net bits σ T raw lower

theorem delayedVote_match (h : Delayed G A net bits σ L cap a) (fallback : Fin q) :
    delayedVote A net bits σ L cap a fallback =
      oneNote A (run₁ A net bits L (2*L) cap a) L := by
  simp only [delayedVote,singles_match h.prepare,h.localResult,vote₁_match h.prepare]

theorem serialVote_match (h : Serial G A net bits σ T) :
    let H := stored T (4*T)
    let k₁ := capacity₁ σ H (4*T)
    let k₂ := capacity₂ σ T (4*T)
    let U := run₁ A net bits H (4*T) k₁ (plain _)
    let V := run₂ A net bits T (4*T) k₁ k₂
    serialVote A net bits σ T = twoNote A U V T := by
  let B := 4*T
  let H := stored T B
  let U := run₁ A net bits H B (capacity₁ σ H B) (plain _)
  have hf : ∀ x, Frameable bits H (capacity₁ σ H B) (records A U H B x) := h.frames
  have hj := doubles_match h.prepare hf net
  have hv := vote₂_match h.prepare hf
  simp only [serialVote,singles_match h.prepare]
  change voted₂ A (result (readDoubles net bits σ T B (sendBase A bits σ (stored H B))
    (sendLower A U bits σ H B)) (T+B) (capacity₂ σ T B) (plain _))
    net bits σ T (sendBase A bits σ (stored H B)) (sendLower A U bits σ H B) = _
  rw [hj,hv]
  rfl

def wireNotice₂ (net : Inputs n) (bits j σ : Nat) (S R : Finset (Fin n)) (L cap : Nat)
    (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  merge (baseNote (live net bits (S ∪ R) j))
    (delayedVote (live net bits S j) net bits σ L cap a fallback)

def wireNotice₃ (net : Inputs n) (bits j σ μ : Nat) (S R Q : Finset (Fin n))
    (L T cap : Nat) (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  merge (wireNotice₂ net bits j μ (S ∪ R) Q L cap a fallback)
    (serialVote (live net bits S j) net bits σ T)

theorem wireNotice₂_match {S R : Finset (Fin n)} {j : Nat}
    (h : Delayed G (live net bits S j) net bits σ L cap a) (fallback : Fin q) :
    wireNotice₂ net bits j σ S R L cap a fallback = notice₂ net bits j S R L cap a := by
  simp only [wireNotice₂,notice₂,delayedVote_match h]

theorem wireNotice₃_match {S R Q : Finset (Fin n)} {j μ : Nat}
    (hd : Delayed G (live net bits (S ∪ R) j) net bits μ L cap a)
    (hs : Serial G (live net bits S j) net bits σ T) (fallback : Fin q) :
    wireNotice₃ net bits j σ μ S R Q L T cap a fallback = notice₃ net bits j σ S R Q L T cap a := by
  simp only [wireNotice₃,notice₃,wireNotice₂_match hd,serialVote_match hs]

end RestorableShortestPaths.Distributed.Truncated.Blocks
