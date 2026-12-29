import PolynomialVFT.Integrated

namespace PolynomialVFT.Generate

/-- Mixed-radix set address. The low digit changes fastest. -/
def addr (q i b c : ℕ) := c + q * (b + q*i)

def block (q i y b : ℕ) : List ℕ :=
  if b = y then ((List.range q).filter (· != y)).map (addr q i b)
  else [addr q i b y]

def chunk (q i y : ℕ) := (List.range q).flatMap (block q i y)

theorem mem_block {q i y b z : ℕ} (hy : y < q) :
    z ∈ block q i y b ↔ ∃ c < q, c ≠ b ∧ (b = y ∨ c = y) ∧ z = addr q i b c := by
  unfold block
  split <;> simp only [List.mem_map,List.mem_filter,List.mem_range,bne_iff_ne,List.mem_singleton]
  all_goals grind

theorem mem_chunk {q i y z : ℕ} (hy : y < q) :
    z ∈ chunk q i y ↔ ∃ b < q, ∃ c < q, c ≠ b ∧ (b = y ∨ c = y) ∧ z = addr q i b c := by
  simp only [chunk,List.mem_flatMap,List.mem_range,mem_block hy]

theorem increase {a b c d q : ℕ} (h : a < b) (hc : c < q) :
    c + q*a < d + q*b := by
  have := Nat.mul_le_mul_left q h
  rw [Nat.mul_succ] at this
  omega

theorem across {q i j y t z w : ℕ} (hy : y < q) (ht : t < q) (h : i < j)
    (hz : z ∈ chunk q i y) (hw : w ∈ chunk q j t) : z < w := by
  obtain ⟨b,hb,c,hc,_,_,rfl⟩ := (mem_chunk hy).mp hz
  obtain ⟨b',_,c',_,_,_,rfl⟩ := (mem_chunk ht).mp hw
  exact increase (increase h hb) hc

theorem ordered {q i y : ℕ} (hy : y < q) :
    (chunk q i y).Pairwise (· < ·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro b _
    unfold block
    split
    · apply List.pairwise_map.mpr
      apply List.pairwise_filter.mpr
      exact List.pairwise_lt_range.imp fun h _ _ => Nat.add_lt_add_right h _
    · simp
  · apply List.pairwise_lt_range.imp
    intro b b' h z hz w hw
    obtain ⟨c,hc,_,_,rfl⟩ := (mem_block hy).mp hz
    obtain ⟨c',_,_,_,rfl⟩ := (mem_block hy).mp hw
    exact increase (Nat.add_lt_add_right h _) hc

theorem chunk_size {q i y : ℕ} (hy : y < q) :
    (chunk q i y).length ≤ 2*q := by
  let left := (List.range q).map (addr q i y)
  let right := (List.range q).map (fun b => addr q i b y)
  have sub : chunk q i y ⊆ left ++ right := by
    intro z hz
    obtain ⟨b,hb,c,hc,_,e,rfl⟩ := (mem_chunk hy).mp hz
    rcases e with rfl|rfl
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hc))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hb))
  simpa [left,right,two_mul] using (ordered (i:=i) hy).nodup.length_le_of_subset sub

structure Plan where
  keys : ℕ
  q : ℕ
  setup : ℕ
  eval : ℕ → ℕ → ℕ × ℕ

def row (g : Plan) (x : ℕ) :=
  (List.range g.keys).flatMap fun i => chunk g.q i (g.eval i x).1

def table (g : Plan) (n : ℕ) := (List.range n).map (row g)

theorem row_sorted {g : Plan} {x : ℕ} (ok : ∀ i < g.keys, (g.eval i x).1 < g.q) :
    (row g x).Pairwise (· < ·) := by
  apply List.pairwise_flatMap.mpr
  exact ⟨fun i hi => ordered (ok i (List.mem_range.mp hi)),
    List.pairwise_lt_range.imp_of_mem fun hi hj h _ hz _ hw =>
      across (ok _ (List.mem_range.mp hi)) (ok _ (List.mem_range.mp hj)) h hz hw⟩

theorem row_size {g : Plan} {x : ℕ} (ok : ∀ i < g.keys, (g.eval i x).1 < g.q) :
    (row g x).length ≤ g.keys * (2*g.q) := by
  unfold row
  rw [List.length_flatMap]
  apply le_trans (List.sum_le_length_nsmul _ (2*g.q) ?_)
  · simp
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact chunk_size (ok i (List.mem_range.mp hi))

theorem digits_eq {q i b c j d e : ℕ} (hb : b < q) (hc : c < q)
    (hd : d < q) (he : e < q) (h : addr q i b c = addr q j d e) :
    i = j ∧ b = d ∧ c = e := by
  unfold addr at h
  have hn : 0 < q := by omega
  have hh := congrArg (· / q) h
  simp only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hc,Nat.div_eq_of_lt he,zero_add] at hh
  have hi := congrArg (· / q) hh
  simp only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hd,zero_add] at hi
  rw [hi] at hh h
  rw [hh] at h
  omega
end PolynomialVFT.Generate
