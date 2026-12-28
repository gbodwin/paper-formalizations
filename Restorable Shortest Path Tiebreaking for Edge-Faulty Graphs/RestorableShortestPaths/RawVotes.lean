import RestorableShortestPaths.RawQueue
import RestorableShortestPaths.CoreFrameConclusion

/-! Feed bit-decoded port queues directly to the vote functions.
These equalities include tapes where the queue capacity truncates a batch. -/
namespace RestorableShortestPaths.Distributed.Truncated.RawQueue
open Blocks Local Discovery
variable {n m q c D : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {edge : Fin m → Arc (Fin n)} {S : Finset (Fin n)}

def delayedBits (A : State n) (net : Inputs n) (bits σ L cap : Nat)
    (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  let B := 2*L
  let raw := sendBase A bits σ (stored L B)
  let J := readSingles net bits σ L B raw
  let W := recovered A a (width L B) fallback
  let U := run J (L+B) cap W (L+B+q)
  voted₁ A U net bits σ L raw

def serialBits (A : State n) (net : Inputs n) (bits σ T : Nat) : Notices n :=
  let B := 4*T
  let H := stored T B
  let raw := sendBase A bits σ (stored H B)
  let J := readSingles net bits σ H B raw
  let U := run J (H+B) (capacity₁ σ H B) (fun _ => plain _) (H+B+1)
  let lower := sendLower A U bits σ H B
  let K := readDoubles net bits σ T B raw lower
  let V := run K (T+B) (capacity₂ σ T B) (fun _ => plain _) (T+B+1)
  voted₂ A V net bits σ T raw lower

theorem delayed_all (A : State n) (net : Inputs n) (bits σ L cap : Nat)
    (a : Shift (addresses₁ n) q) (fallback : Fin q) :
    delayedBits A net bits σ L cap a fallback = delayedVote A net bits σ L cap a fallback := by
  simp only [delayedBits,delayedVote,run_eq]

theorem serial_all (A : State n) (net : Inputs n) (bits σ T : Nat) :
    serialBits A net bits σ T = serialVote A net bits σ T := by
  simp only [serialBits,serialVote,plain_run]

def notices₂ (net : Inputs n) (bits j σ : Nat) (S R : Finset (Fin n)) (L cap : Nat)
    (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  merge (baseNote (live net bits (S ∪ R) j))
    (delayedBits (live net bits S j) net bits σ L cap a fallback)

def notices₃ (net : Inputs n) (bits j σ μ : Nat) (S R Q : Finset (Fin n))
    (L T cap : Nat) (a : Shift (addresses₁ n) q) (fallback : Fin q) : Notices n :=
  merge (notices₂ net bits j μ (S ∪ R) Q L cap a fallback)
    (serialBits (live net bits S j) net bits σ T)

def outputs₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) : Decoder₂ n m c :=
  fun {σ} j S z =>
    let net := setup P (distribute (ordered edge) z.1)
    notices₂ net (distanceSize n (c+5)) j σ S (roots z.2.1)
      (target n c (root n σ 2)) (3*roundsLog n c) z.2.2 (zeroDelay _ _)

def outputs₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) : Decoder₃ n m c :=
  fun {σ} j S z =>
    let net := setup P (distribute (ordered edge) z.1)
    let r := root n σ 8
    notices₃ net (distanceSize n (c+5)) j σ (middle n σ r) S (roots z.2.1) (roots z.2.2.1)
      (target n c r) (target n c (r^2)) (3*roundsLog n c) z.2.2.2 (zeroDelay _ _)

theorem agree₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) :
    @outputs₂ n m P edge c = @block₂ n m P edge c := by
  funext σ j S z
  simp only [outputs₂,block₂,received₂,notices₂,wireNotice₂,delayed_all]

theorem agree₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (c : Nat) :
    @outputs₃ n m P edge c = @block₃ n m P edge c := by
  funext σ j S z
  simp only [outputs₃,block₃,received₃,notices₃,notices₂,wireNotice₃,wireNotice₂,
    delayed_all,serial_all]

theorem preserver (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) (c : Nat) :
    Preserved₂ G P edge D S (outputs₂ P edge c) ∧ Preserved₃ G P edge D S (outputs₃ P edge c) := by
  rw [agree₂,agree₃]
  exact theorem8_streams h hp hn hc hd hs c

theorem spanner (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (c : Nat) :
    Spanned₂ G P edge D c (outputs₂ P edge (c+2)) ∧ Spanned₃ G P edge D c (outputs₃ P edge (c+2)) := by
  rw [agree₂,agree₃]
  exact corollary9_streams h hp hn hd c

end RestorableShortestPaths.Distributed.Truncated.RawQueue
