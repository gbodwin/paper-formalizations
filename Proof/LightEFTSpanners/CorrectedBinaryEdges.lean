import LightEFTSpanners.CorrectedBinaryHosts

/-! Paid edge decisions in candidate order. Read stored host records,
compare the vote count with the quota, and materialize a new mask on
insertion. The order is tail first, including ties. -/
namespace LightEFTSpanners.Raw.Binary
open CorrectedExecution CorrectedRuntime CorrectedVoting
variable {n b m : ℕ} {J : Type*} [DecidableEq J]

structure Frame (n : ℕ) where
  u : Fin n
  v : Fin n
  items : List (Visit n)

def ends : Key n → Fin n × Fin n :=
  Sym2.lift ⟨fun u v => (min u v, max u v),fun u v => by dsimp; rw [min_comm,max_comm]⟩

theorem ends_key (e : Key n) : s((ends e).1,(ends e).2) = e := by
  obtain ⟨u,v⟩ := e
  rcases le_total u v with h | h
  · simp [ends,min_eq_left h,max_eq_right h]
  · simp only [ends,Sym2.lift_mk,min_eq_right h,max_eq_left h]
    exact Sym2.eq_swap

def frames (js : List J) (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (a : Assignment (Fin n) J m) (l : List (Key n)) : List (Frame n) :=
  l.map fun e => ⟨(ends e).1,(ends e).2,visits eligible host a e js⟩

def addEdge (E : Mask n) (u v : Fin n) : Mask n :=
  Vector.ofFn fun i => Vector.ofFn fun j => decide (s(i,j) = s(u,v)) || get E i j

theorem addEdge_flags (E : Finset (Key n)) (u v : Fin n) :
    addEdge (flags E) u v = flags (insert s(u,v) E) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp [addEdge,get,flags,grid,Finset.mem_insert]

def updateSlots (n : ℕ) := 4+n*(2+n*8)

def loop (W m h : ℕ) (Q : Mask n) (w : Weights n) (t : Fraction) :
    List (Frame n) → Mask n × ℕ :=
  List.rec (Q,arithmeticFee W) (fun r _ prev =>
    let z := tally W m Q prev.1 w r.u r.v t r.items
    (if h ≤ z.1 then addEdge prev.1 r.u r.v else prev.1,
      prev.2+z.2+updateSlots n * arithmeticFee W))

theorem loop_cons (W m h : ℕ) (Q : Mask n) (w : Weights n) (t : Fraction)
    (r : Frame n) (rs : List (Frame n)) :
    loop W m h Q w t (r::rs) =
    let prev := loop W m h Q w t rs
    let z := tally W m Q prev.1 w r.u r.v t r.items
    (if h ≤ z.1 then addEdge prev.1 r.u r.v else prev.1,
      prev.2+z.2+updateSlots n * arithmeticFee W) := rfl

def loopSlots (n m j d : ℕ) := 1+d*(tallySlots n m j+updateSlots n)

set_option maxHeartbeats 800000 in
theorem loop_spec {xs : List (Row n)} {k : ℕ} {eps : ℚ} (hv : Valid xs) (he : Encoded xs b)
    (hk : k < 2^b) (heps : Fits b eps) (Q : Finset (Key n)) (h : ℕ)
    (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (a : Assignment (Fin n) J m) (js : List J) (hd : js.Nodup) (l : List (Key n)) :
    let W := width n b
    let t := introStretch eps k
    let r := loop W m h (flags Q) (weights (weight xs)) (encode t)
      (frames js eligible host a l)
    let z := CorrectedExecution.edgesWork js Q (weight xs) (weight_nonneg hv) t
      eligible host (assignmentTape a) h l
    r.1 = flags z.1 ∧ r.2 ≤ loopSlots n m js.length l.length * arithmeticFee W := by
  induction l with
  | nil =>
    simp only [frames,List.map_nil,CorrectedExecution.edgesWork_nil,loopSlots,List.length_nil,
      zero_mul,add_zero,one_mul]
    exact ⟨rfl,le_rfl⟩
  | cons e es ih =>
    obtain ⟨hv',hc⟩ := ih
    unfold frames at hv' hc
    let E := (CorrectedExecution.edgesWork js Q (weight xs) (weight_nonneg hv) (introStretch eps k)
      eligible host (assignmentTape a) h es).1
    have ht := tally_spec hv he hk heps Q E (ends e).1 (ends e).2 eligible host a js hd
    rw [ends_key e] at ht
    obtain ⟨hvot,hcost⟩ := ht
    simp only [frames,List.map_cons,loop_cons,hv',CorrectedExecution.edgesWork_cons,List.length_cons]
    dsimp only [E] at hvot hcost
    constructor
    · rw [hvot,addEdge_flags,ends_key]
      split <;> rfl
    · rw [show loopSlots n m js.length (es.length+1) = loopSlots n m js.length es.length +
        tallySlots n m js.length + updateSlots n by unfold loopSlots; ring,add_mul,add_mul]
      exact Nat.add_le_add_right (Nat.add_le_add hc hcost) _

end LightEFTSpanners.Raw.Binary
