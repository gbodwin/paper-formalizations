import LightEFTSpanners.CorrectedStoredFrames

/-! Execute the generated input tables, raw schedule, tape decoder,
binary decisions and output scan together. Seed and packing charges
are kept separate from the machine below. -/
namespace LightEFTSpanners.Raw.Binary
open Fair Hosts StoredForestHosts CorrectedRuntime
variable {n b q : ℕ}

def initial (xs : List (Row n)) (z : SeedData n) :=
  fromPairs (Reference.pairs (restrictRows xs z.1))

theorem initial_eq (xs : List (Row n)) (z : SeedData n) :
    initial xs z = flags (seedKeys xs z).toFinset := by
  rw [initial,fromPairs_eq]
  simp only [StoredSample.edgeSet,Reference.pairs,List.map_map,seedKeys]
  rfl

/-- Pairwise validation, restriction and copying, membership mask,
weight-table scans, and control/setup. The caller pays the measured
candidate cost and the random bits separately. -/
def setupSlots (n m s : ℕ) :=
  64 + 8*(s+1) + m*(32*m+32) + 2*maskSlots n m

structure Report (n : ℕ) where
  accepted : Bool
  rows : List (Row n)
  work : ℕ

abbrev Words (xs : List (Row n)) (z : SeedData n) (es : Forests n (q+1)) (f s : ℕ) :=
  let _ := finiteIndex es
  TapeWords (Fin n) (Index es) (reps n (s+1))
    (wordWidth n f s (Index es) (order xs z).length) (order xs z).length

/-- Execute using the very buffers from which the job dimensions were read. -/
def executePrepared {m w : ℕ} (xs : List (Row n)) (b : ℕ) (z : SeedData n)
    (es : Forests n (q+1)) (cs : List (Key n) × ℕ)
    (tables : List (Index es × Tables n)) (js : List (Index es))
    (bits f h k s : ℕ) (eps : ℚ)
    (x : TapeWords (Fin n) (Index es) m w cs.1.length) : Report n :=
  let W := Binary.width n b
  let p := prepareWithTables b f es tables js cs.1 x
  let r := loop W m h (initial xs z) (weights (weight xs))
    (encode (introStretch eps k)) p.2.1
  let base := setupSlots n xs.length s + cs.2 + outputSlots xs.length
  ⟨p.1,extract xs r.1,bits+base*arithmeticFee W+p.2.2+r.2⟩

def execute (xs : List (Row n)) (b : ℕ) (z : SeedData n) (es : Forests n (q+1))
    (f h k s : ℕ) (eps : ℚ) (x : Words xs z es f s) : Report n :=
  let _ := finiteIndex es
  let cs := candidates xs (seedKeys xs z)
  let tables := compileTables b es
  executePrepared xs b z es cs tables (tables.map Prod.fst)
    (sourceBits n f s (Index es) cs.1.length) f h k s eps x

def totalSlots (n m s l : ℕ) :=
  let j := n*n
  let r := 128*(s+1+5)*n+1
  setupSlots n m s + (2+m*(4*m+10+6*m)) + outputSlots m +
    ((n*(forestSlots n l+4)+1) + drawSlots n m j r) + loopSlots n r j m

def afterProducers (n m b s l : ℕ) :=
  bitBound n m s + totalSlots n m s l * arithmeticFee (Binary.width n b)

theorem run_size (xs : List (Row n)) (z : SeedData n) :
    (order xs z).length ≤ xs.length ∧
    (candidates xs (seedKeys xs z)).2 ≤ 2+xs.length*(4*xs.length+10+6*xs.length) := by
  constructor
  · rw [order,candidates_value,List.length_map]
    exact prepare_length _ _
  · have hl : (seedKeys xs z).length ≤ xs.length := by
      rw [seedKeys,List.length_map]
      exact List.length_filter_le _ _
    exact (candidates_work xs (seedKeys xs z)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem tape_bound (xs : List (Row n)) (z : SeedData n) (es : Forests n (q+1))
    (f s : ℕ) (hq : q+1 ≤ n) (hf : f ≤ n) :
    let _ := finiteIndex es
    sourceBits n f s (Index es) (order xs z).length ≤ bitBound n xs.length s := by
  have hm : slotBound n s xs.length ((q+1)*n) ≤ slotBound n s xs.length (n*n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq))
  exact (random_budget xs z es f s).trans (Nat.mul_le_mul hm (by omega))

theorem slots_bound (xs : List (Row n)) (z : SeedData n) (es : Forests n (q+1))
    (s l : ℕ) (hq : q+1 ≤ n) (hl : ∀ i, (es i).length ≤ l) :
    let d := (order xs z).length
    let j := (indices es).length
    let r := reps n (s+1)
    setupSlots n xs.length s + (candidates xs (seedKeys xs z)).2 + outputSlots xs.length +
      (tableCharge es + drawSlots n d j r) + loopSlots n r j d ≤ totalSlots n xs.length s l := by
  have hj := (indices_length es).trans (Nat.mul_le_mul_right _ hq)
  obtain ⟨hd,hc⟩ := run_size xs z
  have ht := (tableCharge_le es l hl).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) 1)
  simp only [totalSlots,reps_eq]
  unfold drawSlots scanSlots frameSlots loopSlots tallySlots
  gcongr

end LightEFTSpanners.Raw.Binary
