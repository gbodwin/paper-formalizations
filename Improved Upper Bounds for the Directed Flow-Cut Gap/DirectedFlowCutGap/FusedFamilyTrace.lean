import DirectedFlowCutGap.FusedFamilyRejection

/-! A single successful reference trace, including the possible default.
The tape guard is applied to this trace even if a missing bit was padded
by the raw machine. -/
namespace DirectedFlowCutGap.FusedFamilyTrace
open ImmutableReferenceSimulation BinaryArithmetic
open BooleanTableRead (BoolList)
open FusedFamilyProgram (program state seekLabel seek_slots chain)
open FusedFamilyRejection (result index_width reject)
open StoredFamilyProgram (Spine)

def limit (m b : ℕ) :=
  21*m+5+(PhysicalBoundedDrawProgram.instructionBound b b+2)+StoredFamilyTrace.budget m b

def gas (N : ℕ) := limit N N

theorem fits {n N : ℕ} (inside : n ≤ N) : limit n n.size ≤ gas N := by
  have k := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))).trans inside
  unfold gas limit PhysicalBoundedDrawProgram.instructionBound StoredFamilyTrace.budget
  gcongr

theorem in_range {n : ℕ} (positive : 0 < n) (tape : Bits) :
    value (result n tape).index < n :=
  (PhysicalBoundedDrawProgram.index_lt n.bits n.size tape
    (by rw [value_bits]; exact positive)).trans_eq (value_bits n)

theorem seek {heap : NaturalHeap} {a key pair p : ℕ} {xs : List ℕ} (tape : Bits)
    (spine : Spine heap a xs) (word : BoolList heap key (result xs.length tape).index)
    (within : xs[value (result xs.length tape).index]? = some p) :
    let suffix := (result xs.length tape).suffix
    ∃ t ext u v, t ≤ StoredFamilyTrace.budget xs.length xs.length.size ∧
      NaturalRun program t (state heap key a a pair suffix 153) []
        (state (heap++ext) u v a p suffix 168) := by
  have width := index_width xs.length.bits xs.length.size tape
  rw [Nat.size_eq_bits_len] at width
  have fit : value (result xs.length tape).index + 1 ≤ xs.length :=
    List.getElem?_eq_some_iff.mp within |>.choose
  obtain ⟨t,ext,u,v,paid,_,run⟩ := StoredFamilyTrace.access word spine within width a pair
    (result xs.length tape).suffix
  exact ⟨t,ext,u,v,paid.trans (Nat.mul_le_mul_right _ fit),
    ReferenceProgramLabels.run seekLabel StoredFamilyProgram.program program seek_slots run⟩

theorem trace {heap : NaturalHeap} {a p : ℕ} {xs : List ℕ} (tape : Bits)
    (spine : Spine heap a xs) (within : xs[value (result xs.length tape).index]? = some p) :
    let got := result xs.length tape
    ∃ t ext u v, t ≤ limit xs.length xs.length.size ∧
      NaturalRun program t (state heap a 0 a 0 tape 102) (got.requests.map Event.request)
        (state (heap++ext) u v a p got.suffix 168) := by
  obtain ⟨h,b,bound,kept,first⟩ := FusedFamilyCount.count spine tape
  obtain ⟨k,key,pair,still,word,second⟩ := reject kept bound tape
  obtain ⟨t,f,u,v,paid,last⟩ := seek (pair:=pair) tape still word within
  have run := chain (chain first second) last
  have len := (StoredCountCost.exact_cost xs.length).1
  have draw := PhysicalBoundedDrawProgram.instructions_le xs.length.bits xs.length.size tape
  rw [Nat.size_eq_bits_len] at draw
  refine ⟨BinaryLengthProgram.scanSteps xs.length []+4+
    (PhysicalBoundedDrawProgram.instructions xs.length.bits xs.length.size tape+3)+t,h++k++f,u,v,?_,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add (show BinaryLengthProgram.scanSteps xs.length []+4 ≤
      21*xs.length+5 by omega) (show PhysicalBoundedDrawProgram.instructions xs.length.bits xs.length.size tape+3 ≤
      PhysicalBoundedDrawProgram.instructionBound xs.length.size xs.length.size+2 by omega)) paid
  · simpa only [List.append_assoc,List.nil_append,List.append_nil] using run

end DirectedFlowCutGap.FusedFamilyTrace
