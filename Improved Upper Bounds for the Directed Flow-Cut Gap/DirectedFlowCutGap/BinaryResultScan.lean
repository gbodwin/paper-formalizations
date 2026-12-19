import DirectedFlowCutGap.CachedBinaryIndex

/-! Convert a typed output vector to an ordered list, descending from a
binary count. Every read uses the checked address of the decremented
counter. The loop never materializes an index list. -/
namespace DirectedFlowCutGap.BinaryResultScan

open BinaryArithmetic
open CachedBinaryIndex (compute)
variable {A B : Type} {n : ℕ}

private theorem previous {left : Bits} (within : value left ≤ n)
    (more : (isZero left).1 ≠ true) : value (predCore left).1 < n := by
  have nz : 0 < value left := Nat.pos_of_ne_zero (fun e => more ((isZero_spec left).1.mpr e))
  exact ((predCore_spec left).1 nz).le.trans within

private def index (n : ℕ) (word : Bits) (fits : value word < n) : Fin n × ℕ :=
  let checked := compute n word
  (⟨checked.address,by dsimp only [checked]; rw [(CachedBinaryIndex.values n word).1]; exact fits⟩,
    checked.work)

private def loop (xs : Vector A n) (convert : A → B × ℕ)
    (left : Bits) (within : value left ≤ n) (acc : List B) (paid : ℕ) : List B × ℕ :=
  let stop := isZero left
  if done : stop.1 = true then
    (acc,paid + stop.2 + 4)
  else
    let next := predCore left
    have lt : value next.1 < n := previous within done
    let pos := index n next.1 lt
    let out := convert xs[pos.1.val]
    loop xs convert next.1 lt.le (out.1::acc)
      (paid + stop.2 + next.2 + pos.2 + out.2 + 12)
termination_by value left
decreasing_by
  have nz : 0 < value left := Nat.pos_of_ne_zero (fun e => done ((isZero_spec left).1.mpr e))
  exact ((predCore_spec left).1 nz).le

def step {R : Type*} [Semiring R] (width cap : R) : R :=
  4*(width+1) + 8*(width+1) + 128*(width+2)^2 + cap + 12

def budget {R : Type*} [Semiring R] (count width cap : R) : R :=
  16*(width+1)^2 + count * step width cap + 4*(width+1) + 4

def run (xs : Vector A n) (convert : A → B × ℕ) : List B × ℕ :=
  let size := BinaryNaturalView.encode n
  loop xs convert size.1 (BinaryNaturalView.encode_value n).le [] size.2

private theorem loop_spec (xs : Vector A n) (convert : A → B × ℕ) (view : A → B)
    {cap width : ℕ} (ok : ∀ a, (convert a).1 = view a ∧ (convert a).2 ≤ cap)
    (dim : n.size ≤ width) (left : Bits) (within : value left ≤ n)
    (fits : left.length ≤ width) (acc : List B) (paid k : ℕ) (eq : value left = k) :
    let result := loop xs convert left within acc paid
    result.1 = (xs.toList.take k).map view ++ acc ∧
    result.2 ≤ paid + k * step width cap + 4*(width+1) + 4 := by
  dsimp only
  induction k generalizing left acc paid with
  | zero =>
    have done := (isZero_spec left).1.mpr eq
    have test := (isZero_spec left).2
    rw [loop,dite_eq_left done]
    simp only [List.take_zero,List.map_nil,List.nil_append,Nat.zero_mul,Nat.add_zero]
    exact ⟨trivial,by omega⟩
  | succ k ih =>
    have nz : 0 < value left := by omega
    have more : (isZero left).1 ≠ true := fun h => (Nat.ne_of_gt nz) ((isZero_spec left).1.mp h)
    have next : value (predCore left).1 = k := by
      have e := (predCore_spec left).1 nz
      omega
    have bounded := previous within more
    have width' := (predCore_spec left).2.1.trans fits
    let i := (index n (predCore left).1 bounded).1
    have addr : i.val = k := (CachedBinaryIndex.values n _).1.trans next
    rw [loop,dite_eq_right more]
    have recur := ih (predCore left).1 bounded.le width' ((convert xs[i.val]).1::acc)
      (paid + (isZero left).2 + (predCore left).2 + (compute n (predCore left).1).work +
        (convert xs[i.val]).2 + 12) next
    refine ⟨recur.1.trans ?_,recur.2.trans ?_⟩
    · have good : k < xs.toList.length := by rw [Vector.length_toList]; omega
      rw [List.take_succ_eq_append_getElem good,List.map_append,List.append_assoc,
        List.map_singleton,List.singleton_append,Vector.getElem_toList,(ok _).1]
      simp only [addr]
    · have cost := (ok xs[i.val]).2
      have check := CachedBinaryIndex.paid (predCore left).1 width' dim
      have sub := (predCore_spec left).2.2
      have test := (isZero_spec left).2
      rw [Nat.succ_mul k]
      unfold step
      omega

theorem spec (xs : Vector A n) (convert : A → B × ℕ) (view : A → B)
    {cap width : ℕ} (ok : ∀ a, (convert a).1 = view a ∧ (convert a).2 ≤ cap)
    (dim : n.size ≤ width) :
    (run xs convert).1 = xs.toList.map view ∧ (run xs convert).2 ≤ budget n width cap := by
  have size : (BinaryNaturalView.encode n).1.length ≤ width := by
    rw [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact dim
  obtain ⟨data,cost⟩ := loop_spec xs convert view ok dim _ (BinaryNaturalView.encode_value n).le
    size [] (BinaryNaturalView.encode n).2 n (BinaryNaturalView.encode_value n)
  rw [List.take_of_length_le (Vector.length_toList ..).le,
    List.append_nil] at data
  have enc := (BinaryNaturalView.encode_paid n).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right dim 1) 2))
  refine ⟨data,cost.trans ?_⟩
  unfold budget
  omega

end DirectedFlowCutGap.BinaryResultScan
