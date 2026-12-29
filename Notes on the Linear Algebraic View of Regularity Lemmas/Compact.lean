import TheoremEleven
namespace Balanced
open Notes Certified Finset
variable {n : ℕ} {P : Parts (V n)}

/-- Stable gathering in vertex order. A membership lookup is charged the
whole linear scan of the parent plus one branch. -/
def gather (U : Finset (V n)) : List (V n) → List (V n) × ℕ
  | [] => ([],0)
  | x::xs =>
    let t := gather U xs
    (if x ∈ U then x::t.1 else t.1, t.2 + (U.card+1))

theorem gather_spec (U : Finset (V n)) (l : List (V n)) :
    (gather U l).1 = l.filter (fun x => decide (x ∈ U)) ∧
    (gather U l).2 = l.length * (U.card+1) := by
  induction l with
  | nil => simp [gather]
  | cons x xs ih =>
    simp only [gather,ih.1,ih.2,List.length_cons,Nat.succ_mul xs.length]
    by_cases hx : x ∈ U <;> simp [hx]

theorem gathered (U : Finset (V n)) :
    (gather U (List.finRange n)).1 = U.sort (· ≤ ·) := by
  let l := (List.finRange n).filter (fun x => decide (x ∈ U))
  have he : l.toFinset = U := by ext; simp [l]
  have hn : l.Nodup := (List.nodup_finRange n).filter _
  have ho : l.Pairwise (· ≤ ·) := (List.pairwise_le_finRange n).filter _
  rw [(gather_spec _ _).1]
  exact ((List.toFinset_sort (· ≤ ·) hn).mpr ho).symm.trans (congrArg (fun s : Finset (V n) =>
    s.sort (· ≤ ·)) he)

structure Packet (n : ℕ) where
  chunks : List (List (V n))
  rest : List (V n)

def Packet.cells (p : Packet n) := (p.chunks.map List.toFinset).toFinset
def Packet.payload (p : Packet n) := p.chunks.flatten.length + p.rest.length
def Packet.words (p : Packet n) := 2 + p.chunks.length + p.payload

/-- Each step charges d positions to take, d to drop and one header.
The base case returns the suffix by reference. -/
def slice (d : ℕ) : ℕ → List (V n) → Packet n × ℕ
  | 0,xs => (⟨[],xs⟩,1)
  | k+1,xs =>
    let t := slice d k (xs.drop d)
    (⟨xs.take d :: t.1.chunks,t.1.rest⟩, t.2 + (2*d+1))

theorem slice_spec (d k : ℕ) (xs : List (V n)) :
    let s := slice d k xs
    s.1.cells = pieces d k xs ∧ s.1.rest = xs.drop (k*d) ∧
    s.1.chunks.flatten ++ s.1.rest = xs ∧ s.1.chunks.length = k ∧
    s.2 = 1 + k*(2*d+1) := by
  induction k generalizing xs with
  | zero => simp [slice,Packet.cells,pieces]
  | succ k ih =>
    obtain ⟨hc,hr,hf,hl,ht⟩ := ih (xs.drop d)
    rw [hr,List.drop_drop] at hf
    simp only [slice,pieces,Packet.cells,List.map_cons,List.toFinset_cons,List.flatten_cons,
      List.append_assoc,hf,List.take_append_drop,hl,List.length_cons,ht,hr,List.drop_drop]
    unfold Packet.cells at hc
    rw [hc,Nat.succ_mul k d,Nat.add_comm (k*d),Nat.succ_mul k (2*d+1)]
    simp [Nat.add_assoc]

def emit (d : ℕ) (U : Finset (V n)) :=
  let t := gather U (List.finRange n)
  let s := slice d (U.card/d) t.1
  (s.1, t.2 + s.2)

theorem emit_spec (d : ℕ) (U : Finset (V n)) :
    let p := emit d U
    p.1.cells = blocks d U ∧ p.1.rest.toFinset = tailSet d U ∧
    p.1.chunks.flatten ++ p.1.rest = U.sort (· ≤ ·) ∧
    p.1.payload = U.card ∧ p.1.chunks.length = U.card/d ∧
    p.2 = n*(U.card+1) + (1 + U.card/d*(2*d+1)) := by
  simp only [emit,gathered,(gather_spec _ _).2,List.length_finRange]
  obtain ⟨hc,hr,hf,hl,ht⟩ := slice_spec d (U.card/d) (U.sort (· ≤ ·))
  refine ⟨hc,congrArg List.toFinset hr,hf,?_,hl,by rw [ht]⟩
  rw [Packet.payload,← List.length_append,hf,length_sort]

/-- Each parent contributes one packet. The outer collection is unordered. -/
def stream (d : ℕ) (P : Parts (V n)) : Multiset (Packet n) :=
  P.val.map fun U => (emit d U).1

def decode (d : ℕ) (s : Multiset (Packet n)) : Output (V n) :=
  ⟨(s.bind fun p => p.cells.val).toFinset,(s.bind fun p => (p.rest : Multiset (V n))).toFinset,d⟩

theorem decode_stream (d : ℕ) (P : Parts (V n)) :
    decode d (stream d P) = assemble d P := by
  have h1 : ((stream d P).bind fun p => p.cells.val).toFinset = pack d P := by
    ext W
    simp [stream,pack,Multiset.mem_bind,(emit_spec _ _).1]
  have h2 : ((stream d P).bind fun p => (p.rest : Multiset (V n))).toFinset = spare d P := by
    ext x
    simp [stream,spare,Multiset.mem_bind,← (emit_spec _ _).2.1]
  rw [decode,assemble,h1,h2]

def compact (E : EdgeList n) (e : ℚ) :=
  let P := (parent E e).classes
  let d := width n (scale e) P.card
  (d,stream d P)

theorem compact_eq (E : EdgeList n) (e : ℚ) :
    decode (compact E e).1 (compact E e).2 = graph11 E e := by
  simp only [compact,decode_stream,graph11,finish,refineOrdered,V,Fintype.card_fin]
end Balanced
