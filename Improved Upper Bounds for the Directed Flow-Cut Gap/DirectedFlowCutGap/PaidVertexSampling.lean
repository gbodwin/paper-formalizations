import DirectedFlowCutGap.EncodedFrameStack
import DirectedFlowCutGap.PhysicalAmplifiedVertexSolver
import DirectedFlowCutGap.BinaryRowFrameCodec
import DirectedFlowCutGap.AddressedLiveSampleLoad

/-! The work of earlier rows remains available when a later row runs out of tape. -/
namespace DirectedFlowCutGap.PaidVertexSampling

open BinaryArithmetic BinaryFractionalRows BinaryRational EncodedVertexSolver
open RetainedGridState (Flags)
open PhysicalIntegerRounding (Result)
open PhysicalCoverAccess (Read)
open PackedWordPairTable (Extends)

abbrev Runner (n : ℕ) := ℕ → RoundingInput n → Bits → Read (Result n)

private theorem score_adds {n : ℕ} {costs : Row n} (mask : Flags n) (head tail : ℕ)
    (prior : Option (ChargedCutSelection.Scored costs)) :
    let s := ChargedCutSelection.select (mask,0) (prior,0)
    ChargedCutSelection.select (mask,head) (prior,tail) = (s.1,head+tail+s.2) := by
  unfold ChargedCutSelection.select
  dsimp only
  cases prior <;> simp only [Nat.zero_add,Nat.add_assoc]

private abbrev RowResult {n : ℕ} (D : BinaryFractionalGuesses.Input n) :=
  (Option (ChargedCutSelection.Scored D.costs) × ℕ) × Bits

private def selectResult {n : ℕ} {D : BinaryFractionalGuesses.Input n} (a : Result n)
    (tail : RowResult D) : Read (RowResult D) :=
  let score := ChargedCutSelection.select (a.mask,0) (tail.1.1,0)
  (some ((score.1,a.paid+tail.1.2+score.2),tail.2),score.2)

def chooseRowsWith {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) : List (FractionalCoverRawCore.RawRow n) → Bits → Read (RowResult D)
  | [], tape => (some ((none,1),tape),1)
  | y::ys, tape =>
      let r : Read (RowResult D) := do
        let a ← round T ⟨D.adjacency,y,costs⟩ tape
        let rest ← chooseRowsWith D costs round T ys a.suffix
        selectResult a rest
      (r.1,r.2+4)

private theorem chooseRows_cons {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (y : FractionalCoverRawCore.RawRow n) (ys : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    chooseRowsWith D costs round T (y::ys) tape=match first.1 with
      | none => (none,first.2+4)
      | some a =>
        let rest := chooseRowsWith D costs round T ys a.suffix
        let chosen := match rest.1 with
          | none => Read.failure
          | some tail => selectResult a tail
        (chosen.1,first.2+rest.2+chosen.2+4) := by
  let first := round T ⟨D.adjacency,y,costs⟩ tape
  let more (a : Result n) := Read.bind (chooseRowsWith D costs round T ys a.suffix) (selectResult a)
  change ((Read.bind first more).1,(Read.bind first more).2+4)=_
  cases h : first.1 with
  | none =>
    simp only [Read.bind,h]
    rfl
  | some a =>
    simp only [Read.bind,h,more]
    cases (chooseRowsWith D costs round T ys a.suffix).1 with
    | none => rfl
    | some result =>
      simp only [Nat.add_assoc]
      rfl

private def selectResultWithControl {n : ℕ} {D : BinaryFractionalGuesses.Input n} (a : Result n)
    (tail : RowResult D) : Read (RowResult D) × ℕ :=
  let score := ChargedCutSelection.selectWithControl (a.mask,0) (tail.1.1,0)
  let paid := CachedScalarRead.sumMeasured [a.paid,tail.1.2,score.1.2]
  ((some ((score.1.1,paid.1),tail.2),score.1.2),score.2+paid.2+4)

private theorem selectResultWithControl_reference {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (a : Result n) (tail : RowResult D) :
    (selectResultWithControl a tail).1=selectResult a tail := by
  simp only [selectResultWithControl,selectResult,ChargedCutSelection.selectWithControl_value,
    CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

def chooseRowsWithSelectionWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → Bits → Read (RowResult D) × ℕ
  | [], tape => ((some ((none,1),tape),1),1)
  | y::ys, tape =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    match first.1 with
    | none =>
      let amount := BinaryNaturalOperations.add first.2 4
      ((none,amount.1),amount.2+4)
    | some a =>
      let rest := chooseRowsWithSelectionWork D costs round T ys a.suffix
      let chosen : Read (RowResult D) × ℕ := match rest.1.1 with
        | none => (Read.failure,0)
        | some tail => selectResultWithControl a tail
      let amount := CachedScalarRead.sumMeasured [first.2,rest.1.2,chosen.1.2,4]
      ((chosen.1.1,amount.1),rest.2+chosen.2+amount.2+8)

theorem chooseRowsWithSelectionWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    (chooseRowsWithSelectionWork D costs round T rows tape).1=chooseRowsWith D costs round T rows tape := by
  induction rows generalizing tape with
  | nil => rfl
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    simp only [chooseRowsWithSelectionWork,chooseRows_cons]
    cases h : first.1 with
    | none =>
      simp only [BinaryNaturalOperations.add_value]
    | some a =>
      dsimp only
      rw [ih a.suffix]
      let rest := chooseRowsWith D costs round T ys a.suffix
      cases later : rest.1 with
      | none =>
        simp only [Read.failure,CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
      | some tail =>
        simp only [selectResultWithControl_reference,
          CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

private def selectedRowBudget {R : Type*} [Semiring R] (n B : R) : R :=
  ChargedCutSelection.rowSelectionBudget n B+3*(96*(B+2)^2+4)+5

private theorem selectResultWithControl_paid {n B : ℕ} {D : BinaryFractionalGuesses.Input n}
    (a : Result n) (tail : RowResult D)
    (charge : (selectResult a tail).2.size≤B)
    (value : (a.paid+tail.1.2+(selectResult a tail).2).size≤B) :
    (selectResultWithControl a tail).2 ≤ selectedRowBudget n B := by
  let chosen := ChargedCutSelection.selectWithControl (a.mask,0) (tail.1.1,0)
  let prior := selectResult a tail
  let amounts := [a.paid,tail.1.2,chosen.1.2]
  have price : chosen.2≤ChargedCutSelection.rowSelectionBudget n B :=
    ChargedCutSelection.selectWithControl_paid (a.mask,0) (tail.1.1,0) charge
  have same : chosen.1.2=prior.2 := congrArg Prod.snd (ChargedCutSelection.selectWithControl_value ..)
  have sumWidth : amounts.sum.size≤B := by
    simpa only [amounts,same,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using value
  have addition := CachedScalarRead.sum_paid amounts sumWidth
  simp only [amounts,List.length_cons,List.length_nil] at addition
  change chosen.2+(CachedScalarRead.sumMeasured [a.paid,tail.1.2,chosen.1.2]).2+4≤_
  unfold selectedRowBudget
  omega

def rowWorkBudget {R : Type*} [Semiring R] (n B : R) : R :=
  selectedRowBudget n B+4*(96*(B+2)^2+4)+9+BinaryRawRational.budget B+8

theorem chooseRowsWithSelectionWork_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (paid : (chooseRowsWith D costs round T rows tape).2.size≤B)
    (returned : ∀ out ∈ (chooseRowsWith D costs round T rows tape).1, out.1.2.size≤B) :
    (chooseRowsWithSelectionWork D costs round T rows tape).2≤rows.length*rowWorkBudget n B+1 := by
  induction rows generalizing tape with
  | nil => simp only [chooseRowsWithSelectionWork,List.length_nil,Nat.zero_mul,Nat.zero_add,le_refl]
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    let before := chooseRowsWith D costs round T (y::ys) tape
    cases h : first.1 with
    | none =>
      have original : before=(none,first.2+4) := by
        unfold before
        rw [chooseRows_cons]
        change (match first.1 with | none => _ | some _ => _) = _
        rw [h]
      have cap : (first.2+4).size≤B := by simpa only [before,original] using paid
      have a := (Nat.size_le_size (Nat.le_add_right first.2 4)).trans cap
      have b := (Nat.size_le_size (Nat.le_add_left 4 first.2)).trans cap
      have add := BinaryNaturalOperations.add_paid a b
      simp only [chooseRowsWithSelectionWork,show (round T ⟨D.adjacency,y,costs⟩ tape).1=none from h]
      change (BinaryNaturalOperations.add first.2 4).2+4≤_
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold rowWorkBudget
      omega
    | some a =>
      let rest := chooseRowsWith D costs round T ys a.suffix
      let next := chooseRowsWithSelectionWork D costs round T ys a.suffix
      let chosen : Read (RowResult D) := match rest.1 with
        | none => Read.failure
        | some out => selectResult a out
      let measured : Read (RowResult D) × ℕ := match rest.1 with
        | none => (Read.failure,0)
        | some out => selectResultWithControl a out
      let fees := [first.2,rest.2,chosen.2,4]
      have original : before=(chosen.1,first.2+rest.2+chosen.2+4) := by
        unfold before
        rw [chooseRows_cons]
        change (match first.1 with | none => _ | some _ => _) = _
        rw [h]
      have sum : fees.sum=before.2 := by
        rw [original]
        simp only [fees,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
      have fits {x : ℕ} (rel : x≤fees.sum) : x.size≤B := by
        apply (Nat.size_le_size (rel.trans_eq sum)).trans paid
      have tailFee : rest.2.size≤B := fits (by simp only [fees,List.sum_cons,List.sum_nil]; omega)
      have headFee : chosen.2.size≤B := fits (by simp only [fees,List.sum_cons,List.sum_nil]; omega)
      have outputFits (out : RowResult D) (visible : rest.1=some out) :
          (a.paid+out.1.2+(selectResult a out).2).size≤B := by
        let s := ChargedCutSelection.select (a.mask,0) (out.1.1,0)
        let answer : RowResult D := ((s.1,a.paid+out.1.2+s.2),out.2)
        have whole : before.1=some answer := by
          rw [original]
          simp only [chosen,visible,selectResult,answer,s]
        exact returned answer (Option.mem_def.mpr whole)
      have tailFits : ∀ out ∈ rest.1, out.1.2.size≤B := by
        intro out present
        apply (Nat.size_le_size ?_).trans (outputFits out (Option.mem_def.mp present))
        omega
      have prior : next.2≤ys.length*rowWorkBudget n B+1 := ih a.suffix tailFee tailFits
      have same : measured.1=chosen := by
        unfold measured chosen
        cases rest.1 with
        | none => rfl
        | some result => exact selectResultWithControl_reference a result
      have selection : measured.2 ≤ selectedRowBudget n B := by
        unfold measured
        cases visible : rest.1 with
        | none => exact Nat.zero_le _
        | some out =>
          have one : (selectResult a out).2.size≤B := by simpa only [chosen,visible] using headFee
          exact selectResultWithControl_paid a out one (outputFits out visible)
      have amount := CachedScalarRead.sum_paid fees (fits (Nat.le_refl _))
      simp only [fees,List.length_cons,List.length_nil] at amount
      simp only [chooseRowsWithSelectionWork,show (round T ⟨D.adjacency,y,costs⟩ tape).1=some a from h,
        chooseRowsWithSelectionWork_reference]
      change next.2+measured.2+(CachedScalarRead.sumMeasured [first.2,rest.2,measured.1.2,4]).2+8≤_
      rw [same,List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold rowWorkBudget at prior ⊢
      omega

theorem chooseRows_value {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    (chooseRowsWith D costs round T rows tape).1 =
      PhysicalVertexSampling.chooseRowsWith D costs (fun T input tape => (round T input tape).1) T rows tape := by
  induction rows generalizing tape with
  | nil => rfl
  | cons y ys ih =>
      simp only [chooseRowsWith,PhysicalVertexSampling.chooseRowsWith,Read.bind_value]
      cases h : (round T ⟨D.adjacency,y,costs⟩ tape).1 with
      | none => rfl
      | some a =>
          simp only [Option.bind_some,← ih]
          cases tail : (chooseRowsWith D costs round T ys a.suffix).1 with
          | none => rfl
          | some pair =>
              rcases pair with ⟨⟨best,paid⟩,rest⟩
              simp only [selectResult,Option.bind_some,Option.map_some]
              rw [score_adds a.mask a.paid paid best]

private theorem select_paid {n B : ℕ} {D : BinaryFractionalGuesses.Input n}
    (a : Result n) (tail : RowResult D) (positive : 1 ≤ B)
    (cost : ∀ i, StoredBounded (get D.costs i) B)
    (bounded : ∀ s ∈ tail.1.1, StoredBounded s.price (n*(B+1)+1)) :
    (∀ r, (selectResult a tail).1=some r → ∀ s ∈ r.1.1, StoredBounded s.price (n*(B+1)+1)) ∧
      (selectResult a tail).2 ≤ ChargedCutSelection.rowBound n B 0 := by
  let scored := BinaryCutPriceSelection.maskScore D.costs a.mask
  let x : ChargedCutSelection.Scored D.costs :=
    ⟨a.mask,scored.1,BinaryCutPriceSelection.maskScore_decodes D.costs a.mask⟩
  obtain ⟨width,fee⟩ := BinaryCutPriceSelection.maskScore_charge D.costs a.mask positive cost
  change StoredBounded x.price (n*(B+1)+1) at width
  change scored.2 ≤ sumBound n B at fee
  rcases tail with ⟨⟨prior,paid⟩,rest⟩
  cases prior with
  | none =>
      constructor
      · intro r done s member
        have same : (some ((some x,a.paid+paid+(0+0+scored.2+10)),rest) : Option (RowResult D))=some r := done
        rw [← Option.some.inj same] at member
        exact (Option.mem_some_iff.mp member).symm ▸ width
      · change 0+0+scored.2+10 ≤ _
        unfold ChargedCutSelection.rowBound
        omega
  | some y =>
      have kept := bounded y (by simp)
      let compare := BinaryRational.le x.price y.price
      have cmp : compare.2 ≤ 2048*(n*(B+1)+2)^2 := le_charge width kept
      constructor
      · intro r done s member
        let chosen := if compare.1 then x else y
        have same : (some ((some chosen,a.paid+paid+(0+0+scored.2+10+compare.2)),rest) :
            Option (RowResult D))=some r := done
        rw [← Option.some.inj same] at member
        have stored : StoredBounded chosen.price (n*(B+1)+1) := by
          unfold chosen
          split
          · exact width
          · exact kept
        exact (Option.mem_some_iff.mp member).symm ▸ stored
      · change 0+0+scored.2+10+compare.2 ≤ _
        unfold ChargedCutSelection.rowBound
        omega

theorem chooseRows_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T budget : ℕ)
    (positive : 1 ≤ B) (cost : ∀ i, StoredBounded (get D.costs i) B)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (bound : ∀ y ∈ rows, ∀ tape, (round T ⟨D.adjacency,y,costs⟩ tape).2 ≤ budget) :
    let r := chooseRowsWith D costs round T rows tape
    (∀ a, r.1=some a → ∀ s ∈ a.1.1, StoredBounded s.price (n*(B+1)+1)) ∧
      r.2 ≤ rows.length*(budget+ChargedCutSelection.rowBound n B 0+4)+1 := by
  induction rows generalizing tape with
  | nil => simp [chooseRowsWith]
  | cons y ys ih =>
      let head := round T ⟨D.adjacency,y,costs⟩ tape
      let tail (a : Result n) := chooseRowsWith D costs round T ys a.suffix
      let run : Read (RowResult D) := head >>= fun a => tail a >>= selectResult a
      change (∀ a, run.1=some a → _) ∧ run.2+4 ≤ _
      have recursive (a : Result n) := ih a.suffix (fun y mem => bound y (List.mem_cons_of_mem _ mem))
      constructor
      · intro answer done s member
        change (head >>= fun a => tail a >>= selectResult a).1=some answer at done
        rw [Read.bind_value] at done
        cases first : head.1 with
        | none => simp [first] at done
        | some a =>
            simp only [first,Option.bind_some,Read.bind_value] at done
            cases later : (tail a).1 with
            | none => simp [later] at done
            | some rest =>
                simp only [later,Option.bind_some] at done
                exact (select_paid a rest positive cost ((recursive a).1 rest later)).1 answer done s member
      · have paid : run.2 ≤ budget+(ys.length*(budget+ChargedCutSelection.rowBound n B 0+4)+1+
            ChargedCutSelection.rowBound n B 0) := by
          apply Read.bind_bound (bound y List.mem_cons_self tape)
          intro a _
          apply Read.bind_bound (recursive a).2
          intro rest valid
          exact (select_paid a rest positive cost ((recursive a).1 rest valid)).2
        apply (Nat.add_le_add_right paid 4).trans_eq
        rw [List.length_cons,Nat.add_mul,Nat.one_mul]
        ac_rfl

def fromPlanWith {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) : PhysicalCoverReader.Plan n → Bits → Read ((Output n × ℕ) × Bits)
  | .invalid,tape => (some ((.invalid,4*n+10),tape),4*n+10)
  | .infeasible d,tape => (some ((.infeasible d,4*n+10),tape),4*n+10)
  | .zero mask,tape => (some ((.cut mask,4*n+10),tape),4*n+10)
  | .covers rows,tape =>
      let choice := chooseRowsWith D costs round T rows tape
      (choice.1.map (fun (best,rest) => (((ChargedCutSelection.result best).elim .invalid .cut,best.2+4*n+10),rest)),
        choice.2+4*n+10)

private theorem chooseRows_result_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (paid : ∀ input bits out, (round T input bits).1=some out → out.paid ≤ (round T input bits).2)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) {out : RowResult D}
    (reached : (chooseRowsWith D costs round T rows tape).1=some out) :
    out.1.2 ≤ (chooseRowsWith D costs round T rows tape).2 := by
  induction rows generalizing tape out with
  | nil =>
    obtain rfl := Option.some.inj reached
    exact le_rfl
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    have branch := chooseRows_cons D costs round T y ys tape
    rw [branch] at reached ⊢
    cases arrived : first.1 with
    | none =>
      dsimp only [first] at arrived
      simp only [arrived,reduceCtorEq] at reached
    | some head =>
      let tail := chooseRowsWith D costs round T ys head.suffix
      have prior := paid ⟨D.adjacency,y,costs⟩ tape head arrived
      dsimp only [first] at arrived
      simp only [arrived] at reached ⊢
      cases later : tail.1 with
      | none =>
        dsimp only [tail] at later
        simp only [later,Read.failure,reduceCtorEq] at reached
      | some rest =>
        have remaining := ih head.suffix later
        dsimp only [tail] at later
        simp only [later,selectResult,Option.some.injEq] at reached
        obtain rfl := reached
        simp only [selectResult]
        omega

theorem fromPlan_result_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (paid : ∀ input bits out, (round T input bits).1=some out → out.paid ≤ (round T input bits).2)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) {out : (Output n × ℕ) × Bits}
    (reached : (fromPlanWith D costs round T plan tape).1=some out) :
    out.1.2 ≤ (fromPlanWith D costs round T plan tape).2 := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    obtain rfl := Option.some.inj reached
    exact le_rfl
  | covers rows =>
    obtain ⟨prior,read,rfl⟩ := Option.map_eq_some_iff.mp reached
    exact Nat.add_le_add_right (Nat.add_le_add_right (chooseRows_result_paid D costs round T paid rows tape read) (4*n)) 10

def fromPlanWithSelectionWork {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read ((Output n × ℕ) × Bits) × ℕ :=
  match plan with
  | .covers rows =>
    let choice := chooseRowsWithSelectionWork D costs round T rows tape
    let overhead := 4*n+10
    let billed := CachedScalarRead.sumMeasured [choice.1.2,4*n,10]
    match choice.1.1 with
    | none => ((none,billed.1),choice.2+billed.2+4)
    | some (best,rest) =>
      let charge := BinaryNaturalOperations.add best.2 overhead
      ((some (((ChargedCutSelection.result best).elim .invalid .cut,charge.1),rest),billed.1),
        choice.2+billed.2+charge.2+8)
  | _ => (fromPlanWith D costs round T plan tape,0)

theorem fromPlanWithSelectionWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    (fromPlanWithSelectionWork D costs round T plan tape).1=fromPlanWith D costs round T plan tape := by
  cases plan with
  | invalid | infeasible _ | zero _ => rfl
  | covers rows =>
    simp only [fromPlanWithSelectionWork,fromPlanWith,chooseRowsWithSelectionWork_reference]
    cases (chooseRowsWith D costs round T rows tape).1 with
    | none => simp only [Option.map_none,CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,
        Nat.add_zero,Nat.add_assoc]
    | some out =>
      obtain ⟨best,rest⟩ := out
      simp only [Option.map_some,BinaryNaturalOperations.add_value,CachedScalarRead.sum_value,List.sum_cons,
        List.sum_nil,Nat.add_zero,Nat.add_assoc]

def planWorkBudget {R : Type*} [Semiring R] (n count B : R) : R :=
  count*rowWorkBudget n B+3*(96*(B+2)^2+4)+BinaryRawRational.budget B+14

theorem planWorkBudget_mono {n count B n' count' B' : ℕ}
    (dimensions : n≤n') (rows : count≤count') (width : B≤B') :
    planWorkBudget n count B ≤ planWorkBudget n' count' B' := by
  unfold planWorkBudget rowWorkBudget selectedRowBudget ChargedCutSelection.rowSelectionBudget
    BinaryRawRational.budget
  gcongr
  exact BinaryCutPriceSelection.fieldControlBudget_mono dimensions

open Polynomial in
theorem planWorkBudget_eval (n count B : Polynomial ℕ) (x : ℕ) :
    (planWorkBudget n count B).eval x=planWorkBudget (n.eval x) (count.eval x) (B.eval x) := by
  simp only [planWorkBudget,rowWorkBudget,selectedRowBudget,ChargedCutSelection.rowSelectionBudget,
    BinaryCutPriceSelection.fieldControlBudget_eval,BinaryRawRational.budget,eval_add,eval_mul,eval_pow,eval_ofNat]

theorem fromPlanWithSelectionWork_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (paid : (fromPlanWith D costs round T plan tape).2.size≤B)
    (returned : ∀ out ∈ (fromPlanWith D costs round T plan tape).1, out.1.2.size≤B) :
    (fromPlanWithSelectionWork D costs round T plan tape).2≤
      planWorkBudget n (ChargedPhysicalVertexSolver.rowsCount plan) B := by
  cases plan with
  | invalid | infeasible _ | zero _ => exact Nat.zero_le _
  | covers rows =>
    let old := chooseRowsWith D costs round T rows tape
    let actual := chooseRowsWithSelectionWork D costs round T rows tape
    let overhead := 4*n+10
    let amounts := [old.2,4*n,10]
    have billed : amounts.sum.size≤B := by
      simpa only [amounts,fromPlanWith,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using paid
    have previous : old.2.size≤B :=
      (Nat.size_le_size (show old.2≤amounts.sum by simp [amounts])).trans billed
    have exposed (result : RowResult D) (ready : old.1=some result) : (result.1.2+overhead).size≤B := by
      let out : (Output n × ℕ) × Bits :=
        (((ChargedCutSelection.result result.1).elim .invalid .cut,result.1.2+overhead),result.2)
      have found : (fromPlanWith D costs round T (.covers rows) tape).1=some out := by
        simp only [fromPlanWith,show (chooseRowsWith D costs round T rows tape).1=some result from ready,
          Option.map_some,out,overhead,Nat.add_assoc]
      exact returned out (Option.mem_def.mpr found)
    have rowValues : ∀ result ∈ old.1, result.1.2.size≤B := fun result ready =>
      (Nat.size_le_size (Nat.le_add_right _ _)).trans (exposed result (Option.mem_def.mp ready))
    have rowWork : actual.2≤rows.length*rowWorkBudget n B+1 :=
      chooseRowsWithSelectionWork_paid D costs round T rows tape previous rowValues
    have sum := CachedScalarRead.sum_paid amounts billed
    simp only [amounts,List.length_cons,List.length_nil] at sum
    simp only [fromPlanWithSelectionWork,chooseRowsWithSelectionWork_reference,ChargedPhysicalVertexSolver.rowsCount]
    cases ready : old.1 with
    | none =>
      change actual.2+(CachedScalarRead.sumMeasured [old.2,4*n,10]).2+4≤_
      unfold planWorkBudget
      omega
    | some result =>
      obtain ⟨best,rest⟩ := result
      have total := exposed (best,rest) ready
      have b : best.2.size≤B := (Nat.size_le_size (Nat.le_add_right _ _)).trans total
      have d : overhead.size≤B := (Nat.size_le_size (Nat.le_add_left _ _)).trans total
      have extra := BinaryNaturalOperations.add_paid b d
      change actual.2+(CachedScalarRead.sumMeasured [old.2,4*n,10]).2+
        (BinaryNaturalOperations.add best.2 overhead).2+8≤_
      unfold planWorkBudget
      omega

theorem fromPlan_value {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    (fromPlanWith D costs round T plan tape).1 =
      PhysicalVertexSampling.fromPlanWith D costs (fun T input tape => (round T input tape).1) T plan tape := by
  cases plan with
  | invalid | infeasible _ | zero _ => rfl
  | covers _ => simp only [fromPlanWith,PhysicalVertexSampling.fromPlanWith,chooseRows_value]

theorem fromPlan_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T budget : ℕ)
    (positive : 1 ≤ B) (cost : ∀ i, StoredBounded (get D.costs i) B)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (bound : ∀ rows, plan=.covers rows → ∀ y ∈ rows, ∀ tape,
      (round T ⟨D.adjacency,y,costs⟩ tape).2 ≤ budget) :
    (fromPlanWith D costs round T plan tape).2 ≤
      ChargedPhysicalVertexSolver.rowsCount plan*(budget+ChargedCutSelection.rowBound n B 0+4)+4*n+11 := by
  cases plan with
  | invalid | infeasible _ | zero _ => simp [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
  | covers rows =>
      have paid := (chooseRows_paid D costs round T budget positive cost rows tape (bound rows rfl)).2
      simp only [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
      omega

/-- The continuation sees the same paid result. Only the work returned by
reached branches can increase. -/
theorem bind_extra {A B : Type} {a b : Read A} {f g : A → Read B} {d e : ℕ}
    (same : b.1=a.1) (extra : b.2 ≤ a.2+d)
    (later : ∀ x, a.1=some x → (g x).2 ≤ (f x).2+e) :
    (b >>= g).2 ≤ (a >>= f).2+d+e := by
  change (Read.bind b g).2 ≤ (Read.bind a f).2+d+e
  unfold Read.bind
  rw [same]
  cases first : a.1 with
  | none => exact extra.trans (Nat.le_add_right _ _)
  | some x =>
    have tail := later x first
    dsimp only
    omega

theorem chooseRows_extra_on_rows {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ y ∈ rows, ∀ bits, (newer T ⟨D.adjacency,y,costs⟩ bits).2 ≤
      (old T ⟨D.adjacency,y,costs⟩ bits).2+cap) :
    (chooseRowsWith D costs newer T rows tape).2 ≤
      (chooseRowsWith D costs old T rows tape).2+rows.length*cap := by
  have sameRounds : (fun t input bits => (newer t input bits).1) = (fun t input bits => (old t input bits).1) :=
    funext fun t => funext fun i => funext fun bits => same t i bits
  induction rows generalizing tape with
  | nil => simp [chooseRowsWith]
  | cons y ys ih =>
      let a := old T ⟨D.adjacency,y,costs⟩ tape
      let b := newer T ⟨D.adjacency,y,costs⟩ tape
      let prior (h : Result n) := chooseRowsWith D costs old T ys h.suffix
      let current (h : Result n) := chooseRowsWith D costs newer T ys h.suffix
      have nextSame (h : Result n) : (current h).1=(prior h).1 := by
        simp only [current,prior,chooseRows_value,sameRounds]
      have tail (h : Result n) :
          (current h >>= selectResult h).2 ≤ (prior h >>= selectResult h).2+ys.length*cap := by
        have paid : (current h).2 ≤ (prior h).2+ys.length*cap :=
          ih h.suffix (fun q hq bits => extra q (List.mem_cons_of_mem y hq) bits)
        exact (bind_extra (e := 0) (nextSame h) paid (fun _ _ => Nat.le_add_right _ _)).trans_eq (Nat.add_zero _)
      have paid : (b >>= fun h => current h >>= selectResult h).2 ≤
          (a >>= fun h => prior h >>= selectResult h).2+cap+ys.length*cap :=
        bind_extra (same T _ _) (extra y List.mem_cons_self tape) (fun h _ => tail h)
      unfold chooseRowsWith
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      change (b >>= fun h => current h >>= selectResult h).2+4 ≤
        (a >>= fun h => prior h >>= selectResult h).2+4+(ys.length*cap+cap)
      omega

theorem chooseRows_extra {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ input bits, (newer T input bits).2 ≤ (old T input bits).2+cap) :
    (chooseRowsWith D costs newer T rows tape).2 ≤
      (chooseRowsWith D costs old T rows tape).2+rows.length*cap :=
  chooseRows_extra_on_rows D costs old newer T cap rows tape same (fun _ _ bits => extra _ bits)

theorem fromPlan_extra_on_rows {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ rows, plan=.covers rows → ∀ y ∈ rows, ∀ bits,
      (newer T ⟨D.adjacency,y,costs⟩ bits).2 ≤ (old T ⟨D.adjacency,y,costs⟩ bits).2+cap) :
    (fromPlanWith D costs newer T plan tape).2 ≤ (fromPlanWith D costs old T plan tape).2+
      ChargedPhysicalVertexSolver.rowsCount plan*cap := by
  cases plan with
  | invalid | infeasible _ | zero _ => simp [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
  | covers rows =>
    have paid := chooseRows_extra_on_rows D costs old newer T cap rows tape same (extra rows rfl)
    simp only [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
    omega

theorem fromPlan_extra {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ input bits, (newer T input bits).2 ≤ (old T input bits).2+cap) :
    (fromPlanWith D costs newer T plan tape).2 ≤ (fromPlanWith D costs old T plan tape).2+
      ChargedPhysicalVertexSolver.rowsCount plan*cap :=
  fromPlan_extra_on_rows D costs old newer T cap plan tape same (fun _ _ _ _ bits => extra _ bits)


private abbrev PendingRow (n : ℕ) := Result n × ℕ

private def resumeRow {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (saved : PendingRow n) : Read (RowResult D) × ℕ :=
  let chosen : Read (RowResult D) × ℕ := match later.1.1 with
    | none => (Read.failure,0)
    | some tail => selectResultWithControl saved.1 tail
  let amount := CachedScalarRead.sumMeasured [saved.2,later.1.2,chosen.1.2,4]
  ((chosen.1.1,amount.1),later.2+chosen.2+amount.2+8)

private def descendRows {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → Bits → List (PendingRow n) →
      (Read (RowResult D) × ℕ) × List (PendingRow n)
  | [],tape,stack => (((some ((none,1),tape),1),1),stack)
  | y::ys,tape,stack =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    match first.1 with
    | none =>
      let amount := BinaryNaturalOperations.add first.2 4
      (((none,amount.1),amount.2+4),stack)
    | some answer => descendRows D costs round T ys answer.suffix ((answer,first.2)::stack)

/-- An explicit stack of successful row calls. The walk consumes the tape
forward, then closes the pending rows in the original selection order. -/
def chooseRowsWithFrameStack {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) : Read (RowResult D) × ℕ :=
  let endOfRows := descendRows D costs round T rows tape []
  endOfRows.2.foldl resumeRow endOfRows.1

private theorem descend_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (stack : List (PendingRow n)) :
    let reached := descendRows D costs round T rows tape stack
    reached.2.foldl resumeRow reached.1 =
      stack.foldl resumeRow (chooseRowsWithSelectionWork D costs round T rows tape) := by
  induction rows generalizing tape stack with
  | nil => rfl
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    simp only [descendRows,chooseRowsWithSelectionWork]
    cases found : first.1 with
    | none => rfl
    | some answer =>
      have later := ih answer.suffix ((answer,first.2)::stack)
      dsimp only at later
      exact later

theorem chooseRowsWithFrameStack_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    chooseRowsWithFrameStack D costs round T rows tape=chooseRowsWithSelectionWork D costs round T rows tape :=
  descend_reference D costs round T rows tape []

private theorem descend_frames {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (stack : List (PendingRow n)) :
    (descendRows D costs round T rows tape stack).2.length ≤ stack.length+rows.length := by
  induction rows generalizing tape stack with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [descendRows,List.length_cons]
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    cases found : first.1 with
    | none => exact Nat.le_add_right _ _
    | some answer =>
      have after := ih answer.suffix ((answer,first.2)::stack)
      simp only [List.length_cons] at after
      exact after.trans_eq (by omega)

theorem frameStack_bound {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    (descendRows D costs round T rows tape []).2.length ≤ rows.length := by
  simpa only [List.length_nil,Nat.zero_add] using descend_frames D costs round T rows tape []


open EncodedArrayStorage in
def rowFrameCode {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) : List (Instruction Unit) :=
  EncodedFrameStack.trace (descendRows D costs round T rows tape []).2

open EncodedArrayStorage in
theorem rowFrameCode_bounds {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    let code := rowFrameCode D costs round T rows tape
    fresh code≤2*rows.length ∧ code.length≤8*rows.length := by
  obtain ⟨work,space⟩ := EncodedFrameStack.counts (descendRows D costs round T rows tape []).2
  have count := frameStack_bound D costs round T rows tape
  unfold rowFrameCode
  exact ⟨space.trans_le (Nat.mul_le_mul_left _ count),work.trans_le (Nat.mul_le_mul_left _ count)⟩

private def finishFrameRows {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D) × ℕ) : Read ((Output n × ℕ) × Bits) × ℕ :=
  let overhead := 4*n+10
  let billed := CachedScalarRead.sumMeasured [choice.1.2,4*n,10]
  match choice.1.1 with
  | none => ((none,billed.1),choice.2+billed.2+4)
  | some (best,rest) =>
    let charge := BinaryNaturalOperations.add best.2 overhead
    ((some (((ChargedCutSelection.result best).elim .invalid .cut,charge.1),rest),billed.1),
      choice.2+billed.2+charge.2+8)

def fromPlanWithFrameStack {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read ((Output n × ℕ) × Bits) × ℕ :=
  match plan with
  | .covers rows => finishFrameRows (chooseRowsWithFrameStack D costs round T rows tape)
  | _ => (fromPlanWith D costs round T plan tape,0)

theorem fromPlanWithFrameStack_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    fromPlanWithFrameStack D costs round T plan tape=fromPlanWithSelectionWork D costs round T plan tape := by
  cases plan with
  | invalid | infeasible _ | zero _ => rfl
  | covers rows =>
    simp only [fromPlanWithFrameStack,finishFrameRows,fromPlanWithSelectionWork,chooseRowsWithFrameStack_reference]

private def frameWord {n : ℕ} (saved : PendingRow n) : AddressedRowFrameWords.Frame n :=
  ⟨saved.1.mask, saved.1.paid, saved.2⟩

private def resumeFrame {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (frame : AddressedRowFrameWords.Frame n) : Read (RowResult D) × ℕ :=
  resumeRow later (⟨frame.mask, [], frame.paid⟩, frame.fee)

private theorem resumeFrame_exact {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (saved : PendingRow n) : resumeFrame later (frameWord saved) = resumeRow later saved := by
  unfold resumeFrame resumeRow
  cases later.1.1 <;> rfl

private theorem resumeRow_fees {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (saved : PendingRow n) :
    saved.2 ≤ (resumeRow later saved).1.2 ∧ later.1.2 ≤ (resumeRow later saved).1.2 := by
  simp only [resumeRow, CachedScalarRead.sum_value, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem saved_fee_le {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (stack : List (PendingRow n)) :
    later.1.2 ≤ (stack.foldl resumeRow later).1.2 ∧
      ∀ saved ∈ stack, saved.2 ≤ (stack.foldl resumeRow later).1.2 := by
  induction stack generalizing later with
  | nil => simp
  | cons head rest ih =>
    have fees := resumeRow_fees later head
    have subsequent := ih (resumeRow later head)
    refine ⟨fees.2.trans subsequent.1, fun saved member => ?_⟩
    rcases List.mem_cons.mp member with rfl | other
    · exact fees.1.trans subsequent.1
    · exact subsequent.2 saved other

private theorem reached_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (stack : List (PendingRow n))
    (owned : ∀ saved ∈ stack, saved.1.paid ≤ saved.2)
    (accounted : ∀ y ∈ rows, ∀ bits out, (round T ⟨D.adjacency, y, costs⟩ bits).1 = some out →
      out.paid ≤ (round T ⟨D.adjacency, y, costs⟩ bits).2) :
    ∀ saved ∈ (descendRows D costs round T rows tape stack).2, saved.1.paid ≤ saved.2 := by
  induction rows generalizing tape stack with
  | nil => exact owned
  | cons y ys ih =>
    simp only [descendRows]
    let current := round T ⟨D.adjacency, y, costs⟩ tape
    cases found : current.1 with
    | none => exact owned
    | some out =>
      apply ih out.suffix ((out,current.2)::stack)
      · intro saved member
        rcases List.mem_cons.mp member with rfl | earlier
        · exact accounted y (List.mem_cons_self ..) tape out found
        · exact owned _ earlier
      · exact fun row member => accounted row (List.mem_cons_of_mem _ member)

/-- Move just the masks and fees of reached frames through the addressed
word store before resuming. Each row receives the original unread tape. -/
def chooseRowsWithAddressedFrames {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) : Option ((Read (RowResult D) × ℕ) × ℕ) := do
  let reached := descendRows D costs round T rows tape []
  let (frames, work) ← BinaryRowFrameCodec.run (reached.2.map frameWord)
  pure (frames.foldl resumeFrame reached.1, work)

theorem chooseRowsWithAddressedFrames_spec {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (accounted : ∀ y ∈ rows, ∀ bits out, (round T ⟨D.adjacency, y, costs⟩ bits).1 = some out →
      out.paid ≤ (round T ⟨D.adjacency, y, costs⟩ bits).2) :
    let reference := chooseRowsWithFrameStack D costs round T rows tape
    ∃ work ≤ BinaryRowFrameCodec.runBudget n rows.length reference.1.2.size,
      chooseRowsWithAddressedFrames D costs round T rows tape = some (reference, work) := by
  let reached := descendRows D costs round T rows tape []
  let reference := reached.2.foldl resumeRow reached.1
  have fees := (saved_fee_le reached.1 reached.2).2
  have recorded := reached_paid D costs round T rows tape [] (by simp) accounted
  have fits : ∀ stored ∈ reached.2.map frameWord, stored.paid.size ≤ reference.1.2.size ∧
      stored.fee.size ≤ reference.1.2.size := by
    intro stored member
    obtain ⟨saved, inStack, rfl⟩ := List.mem_map.mp member
    have maximum : saved.2 ≤ reference.1.2 := fees saved inStack
    exact ⟨Nat.size_le_size ((recorded saved inStack).trans maximum), Nat.size_le_size maximum⟩
  obtain ⟨work, paid, saved⟩ := BinaryRowFrameCodec.run_spec (reached.2.map frameWord) fits
  have count := frameStack_bound D costs round T rows tape
  rw [List.length_map] at paid
  refine ⟨work, paid.trans (BinaryRowFrameCodec.runBudget_count_mono _ _ count), ?_⟩
  change (BinaryRowFrameCodec.run (reached.2.map frameWord)).bind
    (fun (frames, work) => some (frames.foldl resumeFrame reached.1, work)) = some (reference, work)
  rw [saved]
  change some ((reached.2.map frameWord).foldl resumeFrame reached.1, work) = _
  simp only [List.foldl_map, resumeFrame_exact, reference]

private theorem finishFrameRows_fee {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D) × ℕ) : choice.1.2 ≤ (finishFrameRows choice).1.2 := by
  cases found : choice.1.1 <;>
    simp only [finishFrameRows, found, CachedScalarRead.sum_value, List.sum_cons, List.sum_nil, Nat.add_zero] <;>
    omega

/-- Use addressed frame storage in the reached cover plan and retain the
logical sample result. Charge the frame transport to measured work. -/
def fromPlanWithAddressedStack {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read ((Output n × ℕ) × Bits) × ℕ :=
  match plan with
  | .covers rows =>
    match chooseRowsWithAddressedFrames D costs round T rows tape with
    | some (choice, work) =>
      let result := finishFrameRows choice
      (result.1, result.2+work)
    | none => fromPlanWithFrameStack D costs round T plan tape
  | _ => fromPlanWithFrameStack D costs round T plan tape

theorem fromPlanWithAddressedStack_refines {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (accounted : ∀ rows, plan = .covers rows → ∀ y ∈ rows, ∀ bits out,
      (round T ⟨D.adjacency, y, costs⟩ bits).1 = some out →
        out.paid ≤ (round T ⟨D.adjacency, y, costs⟩ bits).2) :
    let prior := fromPlanWithFrameStack D costs round T plan tape
    ∃ work ≤ BinaryRowFrameCodec.runBudget n (ChargedPhysicalVertexSolver.rowsCount plan) prior.1.2.size,
      fromPlanWithAddressedStack D costs round T plan tape = (prior.1, prior.2+work) := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    exact ⟨0, Nat.zero_le _, by simp [fromPlanWithAddressedStack]⟩
  | covers rows =>
    obtain ⟨work, paid, completed⟩ :=
      chooseRowsWithAddressedFrames_spec D costs round T rows tape (accounted rows rfl)
    let selected := chooseRowsWithFrameStack D costs round T rows tape
    have width := Nat.size_le_size (finishFrameRows_fee selected)
    refine ⟨work, paid.trans (BinaryRowFrameCodec.runBudget_width_mono n rows.length width), ?_⟩
    simp only [fromPlanWithAddressedStack, completed, fromPlanWithFrameStack]

private theorem descendRows_append {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (head tail : List (PendingRow n)) :
    (descendRows D costs round T rows tape (head++tail)).2 =
      (descendRows D costs round T rows tape head).2++tail := by
  induction rows generalizing tape head with
  | nil => rfl
  | cons row rows ih =>
    let first := round T ⟨D.adjacency,row,costs⟩ tape
    simp only [descendRows]
    cases found : first.1 with
    | none => rfl
    | some answer => exact ih answer.suffix ((answer,first.2)::head)

private structure StoredLiveRows {n : ℕ} (D : BinaryFractionalGuesses.Input n) where
  choice : Read (RowResult D) × ℕ
  arena : AddressedLiveSampleStore.Arena
  work : ℕ

private def storeLiveRows {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → ℕ → AddressedLiveSampleStore.Arena → Bits → Option (StoredLiveRows D)
  | [],_,arena,tape => some ⟨((some ((none,1),tape),1),1),arena,0⟩
  | row::rows,index,arena,tape =>
    let first := round T ⟨D.adjacency,row,costs⟩ tape
    match first.1 with
    | none =>
      let fee := BinaryNaturalOperations.add first.2 4
      some ⟨((none,fee.1),fee.2+4),arena,0⟩
    | some answer =>
      let key := DirectNaturalView.encode index
      let payload := BinaryRowFrameCodec.write (frameWord (answer,first.2))
      let saved := AddressedLiveSampleStore.saveWord arena key.1 payload answer.suffix
      saved.1.bind fun next =>
        (storeLiveRows D costs round T rows (index+1) next answer.suffix).bind fun later =>
          let loaded := AddressedLiveSampleLoad.loadWord later.arena key.1 answer.suffix
          loaded.1.bind fun (bytes,returned) =>
            let decoded := BinaryRowFrameCodec.read n bytes
            decoded.1.map fun frame =>
              ⟨resumeFrame later.choice frame,returned,key.2+saved.2+later.work+loaded.2+decoded.2+8⟩

def liveRowSpan {R : Type*} [Semiring R] (n D B : R) : R :=
  10*D+2*AddressedRowFrameWords.width n B+10

private def rowExecutionBudget {R : Type*} [Semiring R] (controls H steps : R) : R :=
  let rate := controls+16+128
  rate*steps*((H+1)+H+2*steps+1)^2+rate*((H+1)+steps+1)*(H+steps+1)

private def rowWriteBudget {R : Type*} [Semiring R] (n D B H W : R) : R :=
  let steps := 49*D+36
  let width := AddressedRowFrameWords.width n B
  BinaryRowFrameCodec.budget n B+64*H^3+8*D+17+rowExecutionBudget 103 H steps+
    (steps+1)*(103+16+4)+width+BinaryRawRational.budget W+4

private def rowReadBudget {R : Type*} [Semiring R] (n D B H : R) : R :=
  let width := AddressedRowFrameWords.width n B
  let steps := 7*D+4*width+6
  64*H^3+8*D+13+rowExecutionBudget 19 H steps+
    2*(steps+1)+4*width+8+BinaryRowFrameCodec.budget n B

def liveRowBudget {R : Type*} [Semiring R] (n D B H W : R) : R :=
  16*(D+1)^2+rowWriteBudget n D B H W+rowReadBudget n D B H+8

set_option maxHeartbeats 2800000 in
private theorem storeLiveRows_spec {n B D H W : ℕ} (input : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (fits : ∀ saved ∈ (descendRows input costs round T rows tape []).2,
      saved.1.paid.size ≤ B ∧ saved.2.size ≤ B)
    (represented : arena.Represents logical) (range : index+rows.length ≤ value logical.next)
    (indices : index+rows.length ≤ D) (extent : logical.next.length ≤ D)
    (heapRoom : arena.memory.heap.length+rows.length*liveRowSpan n D B ≤ H)
    (wordRoom : arena.payloadTotal+rows.length*AddressedRowFrameWords.width n B ≤ W) :
    ∃ (result : StoredLiveRows input) (returned : BinaryPayloadTrie.Store),
      storeLiveRows input costs round T rows index arena tape = some result ∧
      result.choice = chooseRowsWithSelectionWork input costs round T rows tape ∧
      result.arena.Represents returned ∧ returned.next = logical.next ∧
      Extends arena.memory.heap result.arena.memory.heap ∧
      result.arena.memory.heap.length ≤ arena.memory.heap.length+rows.length*liveRowSpan n D B ∧
      result.arena.payloadTotal ≤ arena.payloadTotal+rows.length*AddressedRowFrameWords.width n B ∧
      result.work ≤ rows.length*liveRowBudget n D B H W ∧
      ∀ query, value query < index ∨ index+rows.length ≤ value query →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1 := by
  induction rows generalizing index arena logical tape with
  | nil => exact ⟨_,logical,rfl,rfl,represented,rfl,Extends.refl _,by simp,by simp,by simp,fun _ _ => rfl⟩
  | cons row rows ih =>
    let first := round T ⟨input.adjacency,row,costs⟩ tape
    cases reached : first.1 with
    | none =>
      let fee := BinaryNaturalOperations.add first.2 4
      refine ⟨⟨((none,fee.1),fee.2+4),arena,0⟩,logical,?_,?_,represented,rfl,Extends.refl _,
        Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.zero_le _,fun _ _ => rfl⟩
      · simp only [storeLiveRows,show (round T ⟨input.adjacency,row,costs⟩ tape).1 = none from reached,fee]
        rfl
      · simp only [chooseRowsWithSelectionWork,show (round T ⟨input.adjacency,row,costs⟩ tape).1 = none from reached,
          fee]
        rfl
    | some answer =>
      let pending : PendingRow n := (answer,first.2)
      let frame := frameWord pending
      let key := DirectNaturalView.encode index
      let encoded := BinaryRowFrameCodec.write frame
      let P := AddressedRowFrameWords.width n B
      let span := liveRowSpan n D B
      have spanEq : span = 10*D+2*P+10 := rfl
      have stack : (descendRows input costs round T (row::rows) tape []).2 =
          (descendRows input costs round T rows answer.suffix []).2++[pending] := by
        change (match first.1 with
          | none => _
          | some answer => descendRows input costs round T rows answer.suffix [(answer,first.2)]).2 = _
        rw [reached]
        exact descendRows_append input costs round T rows answer.suffix [] [pending]
      rw [stack] at fits
      have tailFits : ∀ saved ∈ (descendRows input costs round T rows answer.suffix []).2,
          saved.1.paid.size ≤ B ∧ saved.2.size ≤ B :=
        fun _ member => fits _ (List.mem_append_left _ member)
      obtain ⟨firstFee,secondFee⟩ := fits pending (List.mem_append_right _ (List.mem_singleton_self pending))
      obtain ⟨serialized,encodedPaid⟩ := BinaryRowFrameCodec.write_spec frame firstFee secondFee
      have wordWidth : encoded.1.length ≤ P := by
        change (BinaryRowFrameCodec.write frame).1.length ≤ _
        rw [serialized]
        exact AddressedRowFrameWords.encode_width frame firstFee secondFee
      have keyValue : value key.1 = index := by
        simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,value_bits]
      simp only [List.length_cons] at range indices
      have keySize : index.size ≤ D := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      have keyWidth : key.1.length ≤ D := by
        simpa only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using keySize
      have keyPaid : key.2 ≤ 16*(D+1)^2 := by
        change (DirectNaturalView.encode index).2 ≤ _
        rw [DirectNaturalView.encode_eq]
        exact (BinaryNaturalView.encode_paid index).trans (by gcongr)
      have keyRange : value key.1 < value logical.next := by rw [keyValue]; omega
      obtain ⟨next,updated,stored,tracks,agrees,writeExtension,writeSize,writeWords,savePaid⟩ :=
        AddressedLiveSampleStore.saveWord_spec represented key.1 encoded answer.suffix keyRange extent keyWidth wordWidth
      rw [BinaryPayloadTrie.write_value,ite_eq_left keyRange,Option.some.injEq] at agrees
      subst updated
      let updated : BinaryPayloadTrie.Store := ⟨logical.next,logical.tree.insert (trim key.1).1 encoded.1⟩
      change arena.memory.heap.length+(rows.length+1)*span ≤ H at heapRoom
      change arena.payloadTotal+(rows.length+1)*P ≤ W at wordRoom
      change next.memory.heap.length ≤ arena.memory.heap.length+2*D+2*P+3+6*D+6 at writeSize
      change next.payloadTotal ≤ arena.payloadTotal+P at writeWords
      rw [Nat.succ_mul] at heapRoom wordRoom
      have nextRange : index+1+rows.length ≤ value updated.next := by change _ ≤ value logical.next; omega
      have nextHeap : next.memory.heap.length+rows.length*span ≤ H := by omega
      have nextWords : next.payloadTotal+rows.length*P ≤ W := by omega
      obtain ⟨later,after,descended,choice,representedAfter,retained,laterExtension,heapSize,wordsSize,laterPaid,untouched⟩ :=
        ih (index+1) next updated answer.suffix tailFits tracks nextRange (by omega) extent nextHeap nextWords
      have slot : (BinaryPayloadTrie.read after key.1).1 = some encoded.1 := by
        rw [untouched key.1 (Or.inl (by rw [keyValue]; omega)),BinaryPayloadTrie.read_key]
        change (logical.tree.insert (trim key.1).1 encoded.1).lookup (trim key.1).1 = _
        rw [BinaryPayloadTrie.Tree.lookup_insert,ite_eq_left rfl]
      obtain ⟨final,loaded,representedFinal,readExtension,readSize,readWords,loadPaid⟩ :=
        AddressedLiveSampleLoad.loadWord_spec representedAfter key.1 encoded.1 answer.suffix keyWidth slot wordWidth
      have bytes : encoded.1 = AddressedRowFrameWords.encode frame := serialized
      have decode := BinaryRowFrameCodec.read_spec frame firstFee secondFee
      rw [← bytes] at decode
      change later.arena.memory.heap.length ≤ next.memory.heap.length+rows.length*span at heapSize
      change later.arena.payloadTotal ≤ next.payloadTotal+rows.length*P at wordsSize
      change final.memory.heap.length ≤ later.arena.memory.heap.length+2*D+1 at readSize
      have beforeWrite : arena.memory.heap.length+2*D+2*P+3 ≤ H := by omega
      have beforeRead : later.arena.memory.heap.length+2*D+1 ≤ H := by omega
      have countedWords : arena.payloadTotal+P ≤ W := by omega
      have saveLimit := savePaid.trans (show _ ≤ rowWriteBudget n D B H W from by
        unfold rowWriteBudget rowExecutionBudget BinaryRawRational.budget
          ImmutableReferenceTerminal.completeBound ImmutableReferenceSimulation.runBound
          ImmutableReferenceSimulation.stepBound ImmutableReferenceSimulation.controlCost GuardedReferenceExecution.guardCost
        dsimp only
        gcongr
        rfl)
      have loadLimit := (Nat.add_le_add loadPaid decode.2).trans (show _ ≤ rowReadBudget n D B H from by
        change rowReadBudget n D B (later.arena.memory.heap.length+2*D+1) ≤ _
        unfold rowReadBudget rowExecutionBudget
        dsimp only
        gcongr)
      let work := key.2+(AddressedLiveSampleStore.saveWord arena key.1 encoded answer.suffix).2+later.work+
        (AddressedLiveSampleLoad.loadWord later.arena key.1 answer.suffix).2+(BinaryRowFrameCodec.read n encoded.1).2+8
      refine ⟨⟨resumeRow later.choice pending,final,work⟩,after,?_,?_,representedFinal,retained,
        writeExtension.trans (laterExtension.trans readExtension),?_,?_,?_,?_⟩
      · simp only [storeLiveRows,show (round T ⟨input.adjacency,row,costs⟩ tape).1 = some answer from reached]
        change (AddressedLiveSampleStore.saveWord arena key.1 encoded answer.suffix).1.bind _ = _
        rw [stored,Option.bind_some,descended,Option.bind_some,loaded,Option.bind_some,decode.1,Option.map_some]
        exact congrArg (fun selected => some (⟨selected,final,work⟩ : StoredLiveRows input))
          (resumeFrame_exact later.choice pending)
      · rw [show later.choice = _ from choice]
        simp only [chooseRowsWithSelectionWork,show (round T ⟨input.adjacency,row,costs⟩ tape).1 = some answer from reached,
          resumeRow,pending]
        rfl
      · change final.memory.heap.length ≤ arena.memory.heap.length+(rows.length+1)*span
        rw [Nat.succ_mul]
        omega
      · change final.payloadTotal ≤ arena.payloadTotal+(rows.length+1)*P
        rw [Nat.succ_mul,readWords]
        omega
      · dsimp only [work]
        rw [List.length_cons,Nat.succ_mul]
        change _ ≤ rows.length*liveRowBudget n D B H W+
          (16*(D+1)^2+rowWriteBudget n D B H W+rowReadBudget n D B H+8)
        omega
      · intro query outside
        simp only [List.length_cons] at outside
        have earlier : value query < index+1 ∨ index+1+rows.length ≤ value query := by omega
        have different : value query ≠ value key.1 := by rw [keyValue]; omega
        have distinct : (trim query).1 ≠ (trim key.1).1 := by
          intro equal
          exact different (by simpa only [(trim_spec query).2.1,(trim_spec key.1).2.1] using congrArg value equal)
        rw [untouched query earlier,BinaryPayloadTrie.read_key,BinaryPayloadTrie.read_key]
        change (logical.tree.insert (trim key.1).1 encoded.1).lookup (trim query).1 = _
        rw [BinaryPayloadTrie.Tree.lookup_insert,ite_eq_right distinct]

private def countLiveRows {α : Type*} : List α → ℕ × ℕ
  | [] => (0,1)
  | _::rest =>
    let previous := countLiveRows rest
    let count := BinaryNaturalOperations.add previous.1 1
    (count.1,previous.2+count.2+4)

private theorem countLiveRows_spec {α : Type*} (rows : List α) {C : ℕ} (fits : rows.length ≤ C) :
    (countLiveRows rows).1 = rows.length ∧
      (countLiveRows rows).2 ≤ rows.length*(BinaryRawRational.budget (C+1)+8)+1 := by
  induction rows with
  | nil => simp [countLiveRows]
  | cons row rows ih =>
    simp only [List.length_cons] at fits
    obtain ⟨counted,paid⟩ := ih (by omega)
    have head := BinaryNaturalOperations.add_paid
      ((BinaryNaturalOperations.size_le_self (countLiveRows rows).1).trans (by rw [counted]; omega))
      (show (1 : ℕ).size ≤ C+1 by simp)
    simp only [countLiveRows,BinaryNaturalOperations.add_value,counted,List.length_cons,Nat.succ_mul,true_and]
    rw [counted] at head
    omega

def rowsCountWithWork {n : ℕ} : PhysicalCoverReader.Plan n → ℕ × ℕ
  | .covers rows => countLiveRows rows
  | _ => (0,1)

theorem rowsCountWithWork_spec {n C : ℕ} (plan : PhysicalCoverReader.Plan n)
    (fits : ChargedPhysicalVertexSolver.rowsCount plan ≤ C) :
    (rowsCountWithWork plan).1 = ChargedPhysicalVertexSolver.rowsCount plan ∧
      (rowsCountWithWork plan).2 ≤ ChargedPhysicalVertexSolver.rowsCount plan*(BinaryRawRational.budget (C+1)+8)+1 := by
  cases plan with
  | invalid | infeasible _ | zero _ => exact ⟨rfl,by simp [rowsCountWithWork,ChargedPhysicalVertexSolver.rowsCount]⟩
  | covers rows => exact countLiveRows_spec rows fits

theorem liveRowBudget_mono {n n' D D' B B' H H' W W' : ℕ}
    (dimension : n ≤ n') (extent : D ≤ D') (width : B ≤ B')
    (heap : H ≤ H') (words : W ≤ W') :
    liveRowBudget n D B H W ≤ liveRowBudget n' D' B' H' W' := by
  unfold liveRowBudget rowWriteBudget rowReadBudget rowExecutionBudget
    BinaryRowFrameCodec.budget AddressedRowFrameWords.width BinaryRawRational.budget
  dsimp only
  gcongr

open Polynomial in
theorem liveRowBudget_eval (n D B H W : Polynomial ℕ) (x : ℕ) :
    (liveRowBudget n D B H W).eval x =
      liveRowBudget (n.eval x) (D.eval x) (B.eval x) (H.eval x) (W.eval x) := by
  simp [liveRowBudget,rowWriteBudget,rowReadBudget,rowExecutionBudget,
    BinaryRowFrameCodec.budget,AddressedRowFrameWords.width,BinaryRawRational.budget]

structure ArenaPlanResult (n : ℕ) where
  result : Read ((Output n × ℕ) × Bits) × ℕ
  arena : AddressedLiveSampleStore.Arena
  transport : ℕ

/-- Run a plan using a reserved address interval in the caller's arena. -/
def fromPlanInArena {n : ℕ} (input : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) : Option (ArenaPlanResult n) :=
  match plan with
  | .covers rows => (storeLiveRows input costs round T rows index arena tape).map fun saved =>
      ⟨finishFrameRows saved.choice,saved.arena,saved.work⟩
  | _ => some ⟨fromPlanWithFrameStack input costs round T plan tape,arena,0⟩

theorem fromPlanInArena_spec {n B D H W : ℕ} (input : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n)
    (index : ℕ) (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (accounted : ∀ rows, plan = .covers rows → ∀ y ∈ rows, ∀ bits out,
      (round T ⟨input.adjacency,y,costs⟩ bits).1 = some out → out.paid ≤ (round T ⟨input.adjacency,y,costs⟩ bits).2)
    (width : (fromPlanWithFrameStack input costs round T plan tape).1.2.size ≤ B)
    (represented : arena.Represents logical) (extent : logical.next.length ≤ D)
    (range : index+ChargedPhysicalVertexSolver.rowsCount plan ≤ value logical.next)
    (indices : index+ChargedPhysicalVertexSolver.rowsCount plan ≤ D)
    (heapRoom : arena.memory.heap.length+ChargedPhysicalVertexSolver.rowsCount plan*liveRowSpan n D B ≤ H)
    (wordRoom : arena.payloadTotal+ChargedPhysicalVertexSolver.rowsCount plan*AddressedRowFrameWords.width n B ≤ W) :
    let count := ChargedPhysicalVertexSolver.rowsCount plan
    ∃ (out : ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
      fromPlanInArena input costs round T plan index arena tape = some out ∧
      out.result = fromPlanWithFrameStack input costs round T plan tape ∧
      out.arena.Represents returned ∧ returned.next = logical.next ∧
      Extends arena.memory.heap out.arena.memory.heap ∧
      out.arena.memory.heap.length ≤ arena.memory.heap.length+count*liveRowSpan n D B ∧
      out.arena.payloadTotal ≤ arena.payloadTotal+count*AddressedRowFrameWords.width n B ∧
      out.transport ≤ count*liveRowBudget n D B H W ∧
      ∀ query, value query < index ∨ index+count ≤ value query →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1 := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    exact ⟨_,logical,rfl,rfl,represented,rfl,Extends.refl _,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.zero_le _,fun _ _ => rfl⟩
  | covers rows =>
    let reached := descendRows input costs round T rows tape []
    let reference := chooseRowsWithFrameStack input costs round T rows tape
    have fees := (saved_fee_le reached.1 reached.2).2
    have owned := reached_paid input costs round T rows tape [] (by simp) (accounted rows rfl)
    have billed := finishFrameRows_fee reference
    have fits : ∀ frame ∈ reached.2, frame.1.paid.size ≤ B ∧ frame.2.size ≤ B := by
      intro frame member
      have paid : frame.2 ≤ reference.1.2 := fees frame member
      exact ⟨(Nat.size_le_size ((owned frame member).trans (paid.trans billed))).trans width,
        (Nat.size_le_size (paid.trans billed)).trans width⟩
    obtain ⟨saved,returned,found,choice,tracks,retained,extension,cells,words,paid,untouched⟩ :=
      storeLiveRows_spec input costs round T rows index arena logical tape fits represented range indices extent heapRoom wordRoom
    have observed : saved.choice = reference :=
      choice.trans (chooseRowsWithFrameStack_reference input costs round T rows tape).symm
    refine ⟨⟨finishFrameRows saved.choice,saved.arena,saved.work⟩,returned,?_,?_,tracks,retained,
      extension,cells,words,paid,untouched⟩
    · simp only [fromPlanInArena,found,Option.map_some]
    · change finishFrameRows saved.choice = finishFrameRows reference
      rw [observed]

end DirectedFlowCutGap.PaidVertexSampling
