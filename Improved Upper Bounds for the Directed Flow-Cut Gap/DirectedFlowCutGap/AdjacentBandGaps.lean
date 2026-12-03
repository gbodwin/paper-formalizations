import DirectedFlowCutGap.PotentialBandGapCounts
import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.BinaryDivision

/-! Once the breakpoint list is sorted, the next bucket endpoint is the
adjacent item, or the period after the final representative. -/
namespace DirectedFlowCutGap.AdjacentBandGaps

open PotentialBandCut (breaks break_lt nextBreak nextCandidates nextBreak_spec gapFrequency)
open BinaryNaturalView (encode encode_value encode_bits encode_paid decode decode_value decode_paid)
open BinaryDivision (sub sub_spec)
open BinaryArithmetic (value_lt)

theorem successor_of_sorted {k period start : Nat} (P : Fin k → Nat) (positive : 0 < period)
    (front suffix : List Nat) (partition : (breaks P period).sort = front ++ start::suffix) :
    nextBreak P period start = suffix.headD period := by
  have startListed : start ∈ breaks P period := by
    apply (Finset.mem_sort (· ≤ ·)).mp
    rw [partition]
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have inPeriod := break_lt positive startListed
  have order : List.Pairwise (· ≤ ·) (front ++ start::suffix) := by
    rw [← partition]
    exact Finset.pairwise_sort _ _
  have tailOrder := (List.pairwise_append.mp order).2.1
  have before : ∀ a ∈ front, a ≤ start := fun a included =>
    (List.pairwise_append.mp order).2.2 a included start List.mem_cons_self
  have notSame : start ∉ suffix := by
    have nodup : (front ++ start::suffix).Nodup := by rw [← partition]; exact Finset.sort_nodup _ _
    exact List.nodup_cons.mp (List.nodup_append.mp nodup).2.1 |>.1
  let after := suffix.headD period
  have fromBreak (a : Nat) (listed : a ∈ suffix) : a ∈ breaks P period := by
    apply (Finset.mem_sort (· ≤ ·)).mp
    rw [partition]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ listed))
  have candidate : after ∈ nextCandidates P period start := by
    cases suffix with
    | nil =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,inPeriod⟩
    | cons next later =>
      have first := List.mem_cons_self (a:=next) (l:=later)
      have ordered := (List.pairwise_cons.mp tailOrder).1 next first
      have strict := lt_of_le_of_ne ordered (fun eq => notSame (eq.symm ▸ first))
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (fromBreak next first),strict⟩
  have smallest (a : Nat) (listed : a ∈ nextCandidates P period start) : after ≤ a := by
    obtain ⟨actual,larger⟩ := Finset.mem_filter.mp listed
    rcases Finset.mem_insert.mp actual with boundary | representative
    · subst a
      cases suffix with
      | nil => exact le_rfl
      | cons next later => exact (break_lt positive (fromBreak next List.mem_cons_self)).le
    · have inside := (Finset.mem_sort (· ≤ ·)).mpr representative
      rw [partition] at inside
      have remaining : a ∈ suffix := by
        rcases List.mem_append.mp inside with earlier | atOrAfter
        · exact False.elim (not_le_of_gt larger (before a earlier))
        · rcases List.mem_cons.mp atOrAfter with same | later
          · subst a
            exact False.elim ((Nat.lt_irrefl _) larger)
          · exact later
      cases suffix with
      | nil => exact False.elim (List.not_mem_nil remaining)
      | cons next later =>
        rcases List.mem_cons.mp remaining with same | further
        · exact same ▸ le_rfl
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp tailOrder).2).1 a further
  obtain ⟨member,minimal⟩ := nextBreak_spec (potential:=P) inPeriod
  exact le_antisymm (minimal _ candidate) (smallest _ member)

def gap (next start : Nat) : Nat × Nat :=
  let upper := encode next
  let lower := encode start
  let distance := sub upper.1 lower.1
  let out := decode distance.1
  (out.1,upper.2+lower.2+distance.2+out.2+4)

theorem gap_value (next start : Nat) : (gap next start).1 = next-start := by
  simp only [gap,decode_value,sub_spec,encode_value]

theorem measured_gap_of_sorted {k period start : Nat} (P : Fin k → Nat) (positive : 0 < period)
    (front suffix : List Nat) (partition : (breaks P period).sort = front ++ start::suffix) :
    (gap (suffix.headD period) start).1 = gapFrequency P period start := by
  rw [gap_value,gapFrequency,successor_of_sorted P positive front suffix partition]

def gapBudget (width : Nat) : Nat :=
  48*(width+1)^2+64*(2*width+1)+4

private theorem gap_paid {next start width : Nat} (nextFit : next.size ≤ width) (startFit : start.size ≤ width) :
    (gap next start).2 ≤ gapBudget width := by
  let upper := encode next
  let lower := encode start
  let distance := sub upper.1 lower.1
  have upFit : upper.1.length ≤ width := by
    simpa only [upper,encode_bits,Nat.size_eq_bits_len] using nextFit
  have lowFit : lower.1.length ≤ width := by
    simpa only [lower,encode_bits,Nat.size_eq_bits_len] using startFit
  have first := (encode_paid next).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right nextFit 1) 2))
  have second := (encode_paid start).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right startFit 1) 2))
  have subtraction := (sub_spec upper.1 lower.1).2.2
  have movedFit : distance.1.length ≤ width := by
    rw [(sub_spec upper.1 lower.1).2.1]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt upper.1)).trans upFit)
  have count := (decode_paid distance.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right movedFit 1) 2))
  change upper.2 ≤ _ at first
  change lower.2 ≤ _ at second
  change distance.2 ≤ _ at subtraction
  change upper.2+lower.2+distance.2+(decode distance.1).2+4 ≤ _
  unfold gapBudget
  omega

def scan (period : Nat) : List Nat → List (Nat × Nat) × Nat
  | [] => ([],1)
  | a::tail =>
    let interval := gap (tail.headD period) a
    let rest := scan period tail
    ((a,interval.1)::rest.1,interval.2+rest.2+4)

private theorem scan_suffix {k period : Nat} (P : Fin k → Nat) (positive : 0 < period)
    (front suffix : List Nat) (partition : (breaks P period).sort = front ++ suffix) :
    (scan period suffix).1 = suffix.map (fun start => (start,gapFrequency P period start)) := by
  induction suffix generalizing front with
  | nil => rfl
  | cons start tail ih =>
    have first := measured_gap_of_sorted P positive front tail partition
    have remaining : (breaks P period).sort = (front++[start])++tail := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using partition
    simp only [scan,List.map_cons,first,ih (front++[start]) remaining]

theorem scan_value {k period : Nat} (P : Fin k → Nat) (positive : 0 < period) :
    (scan period (breaks P period).sort).1 =
      (breaks P period).sort.map (fun start => (start,gapFrequency P period start)) :=
  scan_suffix P positive [] _ rfl

theorem scan_paid {period width : Nat} (points : List Nat) (periodFit : period.size ≤ width)
    (fits : ∀ a ∈ points, a ≤ period) :
    (scan period points).2 ≤ points.length*(gapBudget width+4)+1 := by
  induction points with
  | nil => simp [scan]
  | cons a tail ih =>
    have remaining (p : Nat) (listed : p ∈ tail) : p ≤ period :=
      fits p (List.mem_cons_of_mem _ listed)
    have nextFit : (tail.headD period).size ≤ width := by
      cases tail with
      | nil => exact periodFit
      | cons b bs => exact (Nat.size_le_size (remaining b List.mem_cons_self)).trans periodFit
    have first := gap_paid nextFit ((Nat.size_le_size (fits a List.mem_cons_self)).trans periodFit)
    have charges := ih remaining
    simp only [scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end DirectedFlowCutGap.AdjacentBandGaps
