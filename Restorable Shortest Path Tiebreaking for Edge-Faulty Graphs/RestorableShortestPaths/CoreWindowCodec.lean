import RestorableShortestPaths.CoreWindowPort

/-!
# Bit representations of tagged data, ancestor edges and record frames

A tag is a single finite job identifier. A replacement record occupies
one tagged header, one optional-parent word and one word per suffix
edge. Per-record frames can be padded with empty slots to H+2 rounds.
Every nonempty slot has an explicit decoder.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Binary
open RestorableShortestPaths.Label (readID readID_code)

variable {n m bits H q : Nat} {a : Label n} {r : Record n}

def tag (i : Fin m) (b : Bits) : Bits := vertexCode i ++ b

def untag (m : Nat) (b : Bits) : Option (Fin m × Bits) :=
  let d := m.log2+1
  (readID m (b.take d)).map fun i => (i,b.drop d)

theorem untag_tag (i : Fin m) (b : Bits) : untag m (tag i b) = some (i,b) := by
  simp [untag,tag,List.take_left' (vertex_width i),List.drop_left' (vertex_width i),readID_code]

def decodePacket (n m bits : Nat) (b : Bits) : Option (Fin m × Packet n bits) := do
  let (i,p) ← untag m b
  return (i,← readPacket n bits p)

theorem packet_decode (i : Fin m) (p : Packet n bits) :
    decodePacket n m bits (tag i (wire p)) = some (i,p) := by
  simp [decodePacket,untag_tag,wire_decode]

def arcWord (e : Arc (Fin n)) := vertexCode (finProdFinEquiv e)

def readArc (n : Nat) (b : Bits) : Option (Arc (Fin n)) :=
  (readID (n*n) b).map finProdFinEquiv.symm

theorem arc_decode (e : Arc (Fin n)) : readArc n (arcWord e) = some e := by
  simp [readArc,arcWord,readID_code]

def markWord (s : Fin n) (a : Mark n q) :=
  tag s (tag (finProdFinEquiv a.edge) (tag a.forward (vertexCode a.backward)))

def readMark (n q : Nat) (b : Bits) : Option (Fin n × Mark n q) := do
  let (s,u) ← untag n b
  let (e,v) ← untag (n*n) u
  let (d,z) ← untag q v
  return (s,⟨finProdFinEquiv.symm e,d,← readID q z⟩)

theorem mark_decode (s : Fin n) (a : Mark n q) :
    readMark n q (markWord s a) = some (s,a) := by
  simp [readMark,markWord,untag_tag,readID_code]
  have he := finProdFinEquiv.symm_apply_apply a.edge
  change Mark.mk (finProdFinEquiv.symm (finProdFinEquiv a.edge)) a.forward a.backward = a
  rw [he]

def encodeRecord (bits : Nat) (i : Fin m) (s : Fin n) (r : Record n) : List Bits :=
  tag i (wire (packet bits s r.val)) :: vertexCode ((finSuccEquiv n).symm r.val.parent) ::
    r.trail.map arcWord

def decodeRecord (n m bits : Nat) : List Bits → Option (Fin m × Fin n × Record n)
  | h :: p :: l => do
    let (i,a) ← decodePacket n m bits h
    let y ← readID (n+1) p
    return (i,a.source,⟨⟨a.hops.val,a.weight.val,finSuccEquiv n y⟩,l.filterMap (readArc n)⟩)
  | _ => none

theorem read_arcs (p : Route (Fin n)) : (p.map arcWord).filterMap (readArc n) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [arc_decode,ih]

theorem record_decode (i : Fin m) (s : Fin n) (h : Small bits H r) :
    decodeRecord n m bits (encodeRecord bits i s r) = some (i,s,r) := by
  have hq : r.val.weight.toNat < 2^bits := by
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg h.fits.2.1,Int.natCast_pow]
    exact h.fits.2.2
  simp only [decodeRecord,encodeRecord,packet_decode,readID_code,read_arcs]
  dsimp
  simp [packet,Nat.mod_eq_of_lt h.fits.1,Nat.mod_eq_of_lt hq,
    Int.toNat_of_nonneg h.fits.2.1]

theorem record_frames (i : Fin m) (s : Fin n) (h : Small bits H r) :
    (encodeRecord bits i s r).length ≤ H+2 := by
  have := h.length
  simp only [encodeRecord,List.length_cons,List.length_map]
  omega

theorem batch_frames {α : Type} {k cap : Nat} (size : α → Nat)
    (f : Fin m → Option α) (h : ∀ i a, f i = some a → size a ≤ k) :
    ((batch cap f).map (fun p => size p.2)).sum ≤ cap*k := by
  have he : ∀ p ∈ batch cap f, size p.2 ≤ k := by
    intro p hp
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hp)
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact h i _ ha
  apply Nat.le_trans _ (Nat.mul_le_mul_right k (batch_bound cap f))
  generalize batch cap f = l at *
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.forall_mem_cons.mp he
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add hp (ih hl)

end RestorableShortestPaths.Distributed.Truncated
