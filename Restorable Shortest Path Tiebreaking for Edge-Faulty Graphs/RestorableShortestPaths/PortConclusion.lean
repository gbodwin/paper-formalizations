import RestorableShortestPaths.RelayRecords

/-! The final notices now take the capped mark, relay and queue streams
as inputs. Correctness uses the prepared capacities only on certified tapes. -/
namespace RestorableShortestPaths.Distributed.Truncated.PortExecution
open Local Discovery Blocks

variable {n m q c D T L σ μ j cap bits : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {edge : Fin m → Arc (Fin n)} {S R Q : Finset (Fin n)}
    {net : Inputs n} {A : State n} {a : Shift (addresses₁ n) q}

def delayed (P : Neighbors n) (A : State n) (net : Inputs n) (bits σ L cap : Nat)
    (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  let B := 2*L
  let raw := PortMarks.base P A a bits σ (stored L B)
  let J := readSingles net bits σ L B raw
  let W := PortMarks.delays P σ A a (width L B) fallback
  let U := RawQueue.run J (L+B) cap W (L+B+q)
  voted₁ A U net bits σ L raw

def serial (P : Neighbors n) (A : State n) (net : Inputs n) (bits σ T : Nat) : Notices n :=
  let B := 4*T
  let H := stored T B
  let raw := PortMarks.base P A (plain _) bits σ (stored H B)
  let J := readSingles net bits σ H B raw
  let U := RawQueue.run J (H+B) (capacity₁ σ H B) (fun _ => plain _) (H+B+1)
  let lower := PortRelay.lower P raw A U bits σ H B
  let K := readDoubles net bits σ T B raw lower
  let V := RawQueue.run K (T+B) (capacity₂ σ T B) (fun _ => plain _) (T+B+1)
  voted₂ A V net bits σ T raw lower

theorem delayed_match (hp : Input G P) (h : Delayed G A net bits σ L cap a) (fallback : Fin q) :
    delayed P A net bits σ L cap a fallback =
      oneNote A (run₁ A net bits L (2*L) cap a) L := by
  have le : width L (2*L) ≤ stored L (2*L) := by unfold stored;omega
  rw [←delayedVote_match h fallback,←RawQueue.delayed_all]
  simp only [delayed,RawQueue.delayedBits,PortMarks.base_eq hp h.prepare,
    PortMarks.delays_eq hp h.prepare le]

theorem serial_match (hp : Input G P) (h : Serial G A net bits σ T) :
    serial P A net bits σ T = serialVote A net bits σ T := by
  let B := 4*T
  let H := stored T B
  let k := capacity₁ σ H B
  let U := run₁ A net bits H B k (plain _)
  have links : PortRelay.Links G A U H B σ := ⟨h.relayPort,h.signals⟩
  have he := PortRelay.lower_eq hp h.prepare links
  rw [←RawQueue.serial_all]
  simp only [serial,RawQueue.serialBits,PortMarks.base_eq hp h.prepare,
    singles_match h.prepare,RawQueue.plain_run]
  change voted₂ A (result (readDoubles net bits σ T B (sendBase A bits σ (stored H B))
    (PortRelay.lower P (sendBase A bits σ (stored H B)) A U bits σ H B))
    (T+B) (capacity₂ σ T B) (plain _)) net bits σ T (sendBase A bits σ (stored H B))
    (PortRelay.lower P (sendBase A bits σ (stored H B)) A U bits σ H B) = _
  rw [he]
  rfl

def notices₂ (P : Neighbors n) (net : Inputs n) (bits j σ : Nat) (S R : Finset (Fin n))
    (L cap : Nat) (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  merge (baseNote (live net bits (S ∪ R) j))
    (delayed P (live net bits S j) net bits σ L cap a fallback)

def notices₃ (P : Neighbors n) (net : Inputs n) (bits j σ μ : Nat) (S R Q : Finset (Fin n))
    (L T cap : Nat) (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  merge (notices₂ P net bits j μ (S ∪ R) Q L cap a fallback)
    (serial P (live net bits S j) net bits σ T)

theorem eq₂ (hp : Input G P) (hd : Delayed G (live net bits S j) net bits σ L cap a)
    (fallback : Fin q) :
    notices₂ P net bits j σ S R L cap a fallback = notice₂ net bits j S R L cap a := by
  simp only [notices₂,notice₂,delayed_match hp hd]

theorem eq₃ (hp : Input G P) (hd : Delayed G (live net bits (S ∪ R) j) net bits μ L cap a)
    (hs : Serial G (live net bits S j) net bits σ T) (fallback : Fin q) :
    notices₃ P net bits j σ μ S R Q L T cap a fallback = notice₃ net bits j σ S R Q L T cap a := by
  simp only [notices₃,notice₃,eq₂ hp hd,serial_match hp hs,serialVote_match hs]

def outputs₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) : Decoder₂ n m c :=
  fun {σ} j S z =>
    let net := setup P (distribute (ordered edge) z.1)
    notices₂ P net (distanceSize n (c+5)) j σ S (roots z.2.1)
      (target n c (root n σ 2)) (3*roundsLog n c) z.2.2 (zeroDelay _ _)

def outputs₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) : Decoder₃ n m c :=
  fun {σ} j S z =>
    let net := setup P (distribute (ordered edge) z.1)
    let r := root n σ 8
    notices₃ P net (distanceSize n (c+5)) j σ (middle n σ r) S (roots z.2.1) (roots z.2.2.1)
      (target n c r) (target n c (r^2)) (3*roundsLog n c) z.2.2.2 (zeroDelay _ _)

theorem correct₂ (hp : Input G P) : Correct₂ G P edge (outputs₂ P edge c) :=
  fun h => eq₂ hp h.1 _

theorem correct₃ (hp : Input G P) : Correct₃ G P edge (outputs₃ P edge c) :=
  fun h => eq₃ hp h.1 h.2.1 _

theorem preserver (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) (c : Nat) :
    Preserved₂ G P edge D S (outputs₂ P edge c) ∧ Preserved₃ G P edge D S (outputs₃ P edge c) :=
  ⟨Correct₂.preserve (correct₂ hp) h hp hn hc hd hs,Correct₃.preserve (correct₃ hp) h hp hn hc hd hs⟩

theorem spanner (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (c : Nat) :
    Spanned₂ G P edge D c (outputs₂ P edge (c+2)) ∧ Spanned₃ G P edge D c (outputs₃ P edge (c+2)) :=
  ⟨Correct₂.span (correct₂ hp) h hp hn hd,Correct₃.span (correct₃ hp) h hp hn hd⟩

end RestorableShortestPaths.Distributed.Truncated.PortExecution
