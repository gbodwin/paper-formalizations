import RestorableShortestPaths.CoreWindowCertificate

/-!
# Reading a table of records solely from received bits

Every key occupies H+2 physical slots, including trailing silence.
The sender always uses exactly cap blocks, adding empty blocks if needed.
The receiver knows only the public dimensions and the raw slot values.
-/
namespace RestorableShortestPaths.Distributed.Truncated.Blocks

open Binary
variable {n m c bits H cap q : Nat} {R : Fin m → Option (Record n)}

abbrev Block := List (Option Bits)

def pad (k : Nat) (l : List Bits) : Block :=
  (l.take k).map some ++ List.replicate (k-l.length) none

theorem pad_length (k : Nat) (l : List Bits) : (pad k l).length = k := by
  simp only [pad,List.length_append,List.length_map,List.length_take,List.length_replicate]
  omega

theorem pad_mem {k : Nat} {l : List Bits} {b : Bits} (h : some b ∈ pad k l) : b ∈ l := by
  rcases List.mem_append.mp h with hm | hm
  · obtain ⟨a,ha,hb⟩ := List.mem_map.mp hm
    obtain rfl := Option.some.inj hb
    exact List.mem_of_mem_take ha
  · simp at hm

private theorem clear_none (k : Nat) :
    (List.replicate k (none : Option Bits)).filterMap id = [] := by
  simp

theorem unpad {k : Nat} {l : List Bits} (hl : l.length ≤ k) :
    (pad k l).filterMap id = l := by
  rw [pad,List.take_of_length_le hl,List.filterMap_append,clear_none,List.append_nil]
  simp

def put (bits H : Nat) (source : Fin m → Fin n) (z : Fin m × Record n) : Block :=
  pad (H+2) (encodeRecord bits z.1 (source z.1) z.2)

def slots (bits H cap : Nat) (source : Fin m → Fin n) (R : Fin m → Option (Record n)) :
    List Block :=
  let rows := batch cap R
  rows.map (put bits H source) ++ List.replicate (cap-rows.length) (pad (H+2) [])

def read (n m bits : Nat) (b : Block) : Option (Fin m × Record n) :=
  (decodeRecord n m bits (b.filterMap id)).map (fun z => (z.1,z.2.2))

def receive (n m bits : Nat) (raw : List Block) := raw.filterMap (read n m bits)

theorem slot_count (bits H cap : Nat) (source : Fin m → Fin n)
    (R : Fin m → Option (Record n)) : (slots bits H cap source R).length = cap := by
  have := batch_bound cap R
  simp only [slots,List.length_append,List.length_map,List.length_replicate]
  omega

theorem block_width (source : Fin m → Fin n) {row : Block} (hr : row ∈ slots bits H cap source R) :
    row.length = H+2 := by
  rcases List.mem_append.mp hr with hh | hh
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    exact pad_length _ _
  · rw [(List.mem_replicate.mp hh).2]
    exact pad_length _ _

theorem slots_bounded (h : WireLimit n c bits q) (hm : m ≤ n^5) (source : Fin m → Fin n)
    {row : Block} {b : Bits} (hr : row ∈ slots bits H cap source R) (hb : some b ∈ row) :
    b.length ≤ allowance n c := by
  rcases List.mem_append.mp hr with hh | hh
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    exact h.frame hm z.1 _ z.2 b (pad_mem hb)
  · rw [(List.mem_replicate.mp hh).2] at hb
    exact False.elim (List.not_mem_nil (pad_mem hb))

theorem read_put (source : Fin m → Fin n) (z : Fin m × Record n) (hz : Small bits H z.2) :
    read n m bits (put bits H source z) = some z := by
  rw [read,put,unpad (record_frames _ _ hz),record_decode _ _ hz]
  rfl

private theorem empty_blocks (n m bits k H : Nat) :
    (List.replicate k (pad (H+2) [])).filterMap (read n m bits) = [] := by
  have hnil : read n m bits (pad (H+2) []) = none := by
    rw [read,unpad (by simp)]
    rfl
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,hnil,ih]

theorem decode_slots (h : Frameable bits H cap R) (source : Fin m → Fin n) :
    receive n m bits (slots bits H cap source R) = batch cap R := by
  simp only [receive,slots,List.filterMap_append,empty_blocks,List.append_nil]
  have hs : ∀ z ∈ batch cap R, Small bits H z.2 := by
    intro z hz
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hz)
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact h.small i _ ha
  generalize batch cap R = rows at *
  induction rows with
  | nil => rfl
  | cons z rows ih =>
    obtain ⟨hz,hs⟩ := List.forall_mem_cons.mp hs
    simp [read_put source z hz,ih hs]

theorem lookup (h : Frameable bits H cap R) (source : Fin m → Fin n) (i : Fin m) :
    (receive n m bits (slots bits H cap source R)).lookup i = R i := by
  rw [decode_slots h,batch_lookup h.count]

/-- The raw trace is a single sequence of packets and silent slots. -/
def stream (bits H cap : Nat) (source : Fin m → Fin n) (R : Fin m → Option (Record n)) :=
  (slots bits H cap source R).flatten

def split (H : Nat) : Nat → Block → List Block
  | 0,_ => []
  | t+1,l => l.take (H+2) :: split H t (l.drop (H+2))

theorem reconstruct (rows : List Block) (h : ∀ row ∈ rows, row.length = H+2) :
    split H rows.length rows.flatten = rows ∧ rows.flatten.length = rows.length*(H+2) := by
  induction rows with
  | nil => simp [split]
  | cons row rows ih =>
    obtain ⟨hr,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨hh,hc⟩ := ih hs
    simp only [List.length_cons,List.flatten_cons,split,List.take_left' hr,List.drop_left' hr,hh,
      List.length_append,hr,hc,Nat.succ_mul]
    exact ⟨trivial,Nat.add_comm _ _⟩

theorem stream_cost (bits H cap : Nat) (source : Fin m → Fin n)
    (R : Fin m → Option (Record n)) :
    (stream bits H cap source R).length = cap*(H+2) := by
  exact (reconstruct _ (fun _ h => block_width source h)).2.trans
    (congrArg (· * (H+2)) (slot_count bits H cap source R))

theorem stream_width (h : WireLimit n c bits q) (hm : m ≤ n^5) (source : Fin m → Fin n)
    {b : Bits} (hb : some b ∈ stream bits H cap source R) : b.length ≤ allowance n c := by
  obtain ⟨_,hr,hh⟩ := List.mem_flatten.mp hb
  exact slots_bounded h hm source hr hh

/-- The receiver needs no record-level lengths, presence flags or key lists. -/
def recover (n m bits H cap : Nat) (l : Block) : Fin m → Option (Record n) :=
  fun i => (receive n m bits (split H cap l)).lookup i

theorem stream_exact (h : Frameable bits H cap R) (source : Fin m → Fin n) :
    recover n m bits H cap (stream bits H cap source R) = R := by
  have hh := (reconstruct (slots bits H cap source R) (fun _ hr => block_width source hr)).1
  rw [slot_count] at hh
  funext i
  rw [recover,stream,hh,lookup h]

end RestorableShortestPaths.Distributed.Truncated.Blocks

/- The preceding 6364 bytes preserve the independently checked FrameBlocks.lean.
   Their SHA-256 is 523a78feffc22d393b1db4c5a2afc1390fefde47be66f9a5ab69cc0b1702334b. -/
