import RestorableShortestPaths.CorePipeline
import RestorableShortestPaths.CoreDecoder

/-!
# Bit-level broadcasts, message counts, and the bounded form of Lemma 34

Each nonempty transmission is a bit list containing exactly three fields.
No transmission is represented by none. The receiver reads only its
incident ports. Decoding recovers every transmitted packet, and the
bit-level run agrees at each time with the ranked protocol.
-/

namespace RestorableShortestPaths.Distributed

open Binary
open RestorableShortestPaths.Label (readID readID_code)

variable {n bits k D : Nat} {G : Graph (Fin n)} {w : Arc (Fin n) → Int}
    {π : Scheme (Fin n)} {S : Finset (Fin n)} {s x : Fin n} {net : Inputs n}

def wire (p : Packet n bits) : Bits :=
  vertexCode p.source ++ (vertexCode p.hops ++ vertexCode p.weight)

def readPacket (n bits : Nat) (bs : Bits) : Option (Packet n bits) :=
  let d := n.log2+1
  let d' := (n+1).log2+1
  let tail := bs.drop d
  do
    let s ← readID n (bs.take d)
    let h ← readID (n+1) (tail.take d')
    let b ← readID (2^bits) (tail.drop d')
    return ⟨s,h,b⟩

theorem wire_decode (p : Packet n bits) : readPacket n bits (wire p) = some p := by
  simp only [readPacket,wire,List.take_left' (vertex_width p.source),
    List.drop_left' (vertex_width p.source),List.take_left' (vertex_width p.hops),
    List.drop_left' (vertex_width p.hops),readID_code]
  rfl

theorem wire_length (p : Packet n bits) : (wire p).length ≤ 2*n.log2 + 4 + bits := by
  have hl : (n+1).log2 < n.log2 + 2 := by
    rw [Nat.log2_lt (Nat.succ_ne_zero n),Nat.pow_succ]
    have h : n < 2^(n.log2+1) := Nat.lt_log2_self
    omega
  simp only [wire,List.length_append,vertex_width,Nat.log2_two_pow]
  omega

theorem wire_short {K : Nat} (hn : 2 ≤ n) (hb : bits ≤ K*n.log2) (p : Packet n bits) :
    (wire p).length ≤ (K+6)*n.log2 := by
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have h := wire_length p
  rw [Nat.add_mul]
  omega

def broadcast (bits k : Nat) (r : Row n) : Option Bits := (emit bits k r).map wire

def process (bits : Nat) (ports : Ports n) (r : Row n) (recv : Fin n → Option Bits) : Row n :=
  advance ports r (fun y => (recv y).bind (readPacket n bits))

theorem process_local (ports : Ports n) (r : Row n) {i j : Fin n → Option Bits}
    (h : ∀ p ∈ ports, i p.1 = j p.1) :
    process bits ports r i = process bits ports r j := by
  apply advance_local
  intro p hp
  rw [h p hp]

def live (net : Inputs n) (bits : Nat) (S : Finset (Fin n)) : Nat → State n
  | 0 => fun x => start x (decide (x ∈ S))
  | k+1 =>
    let prev := live net bits S k
    let sent := fun y => broadcast bits k (prev y)
    fun x => process bits (net x) (prev x) sent

theorem live_eq (net : Inputs n) (bits : Nat) (S : Finset (Fin n)) (k : Nat) :
    live net bits S k = run net bits S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw (r : Row n) : (broadcast bits k r).bind (readPacket n bits) = emit bits k r := by
      unfold broadcast
      cases emit bits k r <;> simp [wire_decode]
    simp only [live,run,ih,process,hw]

def sentSlots (net : Inputs n) (bits : Nat) (S : Finset (Fin n)) (x : Fin n) (K : Nat) :=
  (Finset.range K).filter fun k => (broadcast bits k (live net bits S k x)).isSome

theorem per_port (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (S : Finset (Fin n)) (x : Fin n) (K : Nat) :
    (sentSlots net bits S x K).card ≤ S.card := by
  apply Nat.le_trans _ (Finset.card_image_le (s := S) (f := deadline G w π S x))
  apply Finset.card_le_card
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [broadcast,live_eq,Option.isSome_map] at h
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨s,hs,_,hd,_⟩ := ((valid_run hg hn hf S i).emit_iff hg).mp hp
  exact Finset.mem_image.mpr ⟨s,hs,hd⟩

/-- Bounded-precision Lemma 34. The source tree is available at D rounds
and stays fixed. Parent and directed distance are recoverable at the node.
Each oriented port sends at most one nonempty packet over the entire run.
The final clause is a physical length bound for every possible packet. -/
theorem lemma34 (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (hD : Diameter G D) (s : Fin n) :
    (∀ k, D ≤ k → live net bits {s} k = reference G w π {s}) ∧
    (∀ x, Reach G s x → live net bits {s} D x s = some (label w (π s x))) ∧
    (∀ x K, (sentSlots net bits {s} x K).card ≤ 1) ∧
    (∀ p : Packet n bits, (wire p).length ≤ 2*n.log2+4+bits) := by
  have h (k : Nat) (hk : D ≤ k) : live net bits {s} k = reference G w π {s} := by
    rw [live_eq]
    exact run_exact hg hn hf hD _ (by simpa)
  refine ⟨h,?_,fun x K => by simpa using per_port hg hn hf {s} x K,wire_length⟩
  intro x hr
  rw [h D (Nat.le_refl _)]
  exact reference_hit (Finset.mem_singleton_self _) hr _ _

end RestorableShortestPaths.Distributed
