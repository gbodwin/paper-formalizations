import DirectedFlowCutGap.MeasuredRationalRows

/-! Exact binary Fourier–Motzkin elimination on stored signed rows.
Projection and reconstruction reuse measured binary rational routines. -/
namespace DirectedFlowCutGap.MeasuredBinaryElimination

open MeasuredRationalRows (Row)
open MeasuredSignedRational (SignedFraction)

private def tailRow {n : Nat} (r : Row (n+1)) : Row n :=
  ⟨Vector.ofFn (fun i => r.coeff.get i.succ),r.constant⟩

private theorem tail_value {n : Nat} (r : Row (n+1)) :
    (tailRow r).decode = r.decode.tail := by
  unfold tailRow MeasuredRationalRows.Row.decode RationalFourierMotzkin.Row.tail
  congr 1
  funext i
  change MeasuredSignedRational.decode ((Vector.ofFn fun j : Fin n => r.coeff.get j.succ)[i.val]) = _
  rw [Vector.getElem_ofFn]
  rfl

private theorem endpoint_exact {n : Nat} (r : Row (n+1)) :
    (MeasuredRationalRows.endpoint r).1.decode = r.decode.endpoint := by
  rw [MeasuredRationalRows.endpoint_value]
  rfl

private theorem difference_exact {n : Nat} (r s : Row n) :
    (MeasuredRationalRows.sub r s).1.decode = r.decode.sub s.decode :=
  MeasuredRationalRows.sub_value r s

private structure Partition (n : Nat) where
  zero : List (Row (n+1))
  lower : List (Row (n+1))
  upper : List (Row (n+1))
  work : Nat

private def classify {n : Nat} : List (Row (n+1)) → Partition n
  | [] => ⟨[],[],[],0⟩
  | r::rs =>
    let prior := classify rs
    let pivot := r.coeff.get 0
    let positive := MeasuredSignedRational.less MeasuredSignedRational.zero pivot
    if positive.1 then {prior with lower := r::prior.lower, work := positive.2+prior.work}
    else
      let negative := MeasuredSignedRational.less pivot MeasuredSignedRational.zero
      let work := positive.2+negative.2+prior.work
      if negative.1 then {prior with upper := r::prior.upper,work := work}
      else {prior with zero := r::prior.zero,work := work}

private theorem classify_value {n : Nat} (rows : List (Row (n+1))) :
    let classified := classify rows
    let decoded := rows.map Row.decode
    classified.zero.map Row.decode = RationalFourierMotzkin.equalRows decoded ∧
    classified.lower.map Row.decode = RationalFourierMotzkin.lowerRows decoded ∧
    classified.upper.map Row.decode = RationalFourierMotzkin.upperRows decoded := by
  induction rows with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨ze,lo,hi⟩ := ih
    have pos := MeasuredSignedRational.less_value MeasuredSignedRational.zero (r.coeff.get 0)
    have neg := MeasuredSignedRational.less_value (r.coeff.get 0) MeasuredSignedRational.zero
    change (_ = true ↔ MeasuredSignedRational.decode MeasuredSignedRational.zero < r.decode.coeff 0) at pos
    change (_ = true ↔ r.decode.coeff 0 < MeasuredSignedRational.decode MeasuredSignedRational.zero) at neg
    rw [MeasuredSignedRational.zero_value] at pos neg
    by_cases positive : 0 < r.decode.coeff 0
    · have nonzero : r.decode.coeff 0 ≠ 0 := ne_of_gt positive
      have notNegative := not_lt_of_ge positive.le
      simp [classify,pos.mpr positive,ze,lo,hi,RationalFourierMotzkin.equalRows,
        RationalFourierMotzkin.lowerRows,RationalFourierMotzkin.upperRows,positive,notNegative,nonzero]
    · have notPositive : (MeasuredSignedRational.less MeasuredSignedRational.zero (r.coeff.get 0)).1 = false :=
        Bool.eq_false_of_not_eq_true (positive ∘ pos.mp)
      by_cases negative : r.decode.coeff 0 < 0
      · have nonzero : r.decode.coeff 0 ≠ 0 := ne_of_lt negative
        simp [classify,notPositive,neg.mpr negative,ze,lo,hi,RationalFourierMotzkin.equalRows,
          RationalFourierMotzkin.lowerRows,RationalFourierMotzkin.upperRows,positive,negative,nonzero]
      · have notNegative : (MeasuredSignedRational.less (r.coeff.get 0) MeasuredSignedRational.zero).1 = false :=
          Bool.eq_false_of_not_eq_true (negative ∘ neg.mp)
        have isZero : r.decode.coeff 0 = 0 := le_antisymm (le_of_not_gt positive) (le_of_not_gt negative)
        simp [classify,notPositive,notNegative,ze,lo,hi,RationalFourierMotzkin.equalRows,
          RationalFourierMotzkin.lowerRows,RationalFourierMotzkin.upperRows,isZero]

private structure Projection (n : Nat) where
  rows : List (Row n)
  lower : List (Row n)
  upper : List (Row n)
  work : Nat

private def project {n : Nat} (rows : List (Row (n+1))) : Projection n :=
  let partition := classify rows
  let lowers := partition.lower.map MeasuredRationalRows.endpoint
  let uppers := partition.upper.map MeasuredRationalRows.endpoint
  let pairs := lowers.flatMap fun l => uppers.map fun u => MeasuredRationalRows.sub u.1 l.1
  ⟨partition.zero.map tailRow ++ pairs.map Prod.fst,lowers.map Prod.fst,uppers.map Prod.fst,
    partition.work+(lowers.map Prod.snd).sum+(uppers.map Prod.snd).sum+(pairs.map Prod.snd).sum⟩

private theorem projected_exact {n : Nat} (rows : List (Row (n+1))) :
    let projected := project rows
    let decoded := rows.map Row.decode
    projected.rows.map Row.decode = RationalFourierMotzkin.reduce decoded ∧
    projected.lower.map Row.decode = (RationalFourierMotzkin.lowerRows decoded).map RationalFourierMotzkin.Row.endpoint ∧
    projected.upper.map Row.decode = (RationalFourierMotzkin.upperRows decoded).map RationalFourierMotzkin.Row.endpoint := by
  obtain ⟨ze,lo,hi⟩ := classify_value rows
  simp only [project,RationalFourierMotzkin.reduce_unstored,List.map_append,List.map_flatMap,List.flatMap_map,
    List.map_map,Function.comp_def,tail_value,difference_exact,endpoint_exact]
  rw [← ze,← lo,← hi]
  simp only [List.map_map,List.flatMap_map,Function.comp_def,and_self]

private def extreme (preferGreater : Bool) : List SignedFraction → Option SignedFraction × Nat
  | [] => (none,0)
  | a::rest =>
    let tail := extreme preferGreater rest
    match tail.1 with
    | none => (some a,tail.2)
    | some b =>
      let cmp := if preferGreater then MeasuredSignedRational.less a b else MeasuredSignedRational.less b a
      (some (if cmp.1 then b else a),tail.2+cmp.2)

private theorem extreme_value (values : List SignedFraction) (wantMax : Bool) :
    (extreme wantMax values).1.map MeasuredSignedRational.decode =
      if wantMax then (values.map MeasuredSignedRational.decode).max? else
        (values.map MeasuredSignedRational.decode).min? := by
  induction values with
  | nil => cases wantMax <;> rfl
  | cons a rest ih =>
    let x := MeasuredSignedRational.decode a
    cases wantMax with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ih ⊢
      cases found : (extreme false rest).1 with
      | none =>
        have unchanged : (rest.map MeasuredSignedRational.decode).min? = none := by simpa only [found,Option.map_none] using ih.symm
        simp [extreme,found,List.min?_cons,unchanged]
      | some b =>
        let y := MeasuredSignedRational.decode b
        have smallest : (rest.map MeasuredSignedRational.decode).min? = some y := by simpa only [found,Option.map_some] using ih.symm
        by_cases before : y < x
        · have cmp := (MeasuredSignedRational.less_value b a).mpr before
          simp [extreme,found,cmp,List.min?_cons,smallest]
          exact (min_eq_right before.le).symm
        · have cmp := Bool.eq_false_of_not_eq_true (before ∘ (MeasuredSignedRational.less_value b a).mp)
          simp [extreme,found,cmp,List.min?_cons,smallest]
          exact le_of_not_gt before
    | true =>
      simp only [ite_true] at ih ⊢
      cases found : (extreme true rest).1 with
      | none =>
        have unchanged : (rest.map MeasuredSignedRational.decode).max? = none := by simpa only [found,Option.map_none] using ih.symm
        simp [extreme,found,List.max?_cons,unchanged]
      | some b =>
        let y := MeasuredSignedRational.decode b
        have greatest : (rest.map MeasuredSignedRational.decode).max? = some y := by simpa only [found,Option.map_some] using ih.symm
        by_cases before : x < y
        · have cmp := (MeasuredSignedRational.less_value a b).mpr before
          simp [extreme,found,cmp,List.max?_cons,greatest]
          exact (max_eq_right before.le).symm
        · have cmp := Bool.eq_false_of_not_eq_true (before ∘ (MeasuredSignedRational.less_value a b).mp)
          simp [extreme,found,cmp,List.max?_cons,greatest]
          exact le_of_not_gt before

private def choose (lower upper : List SignedFraction) : SignedFraction × Nat :=
  let maximum := extreme true lower
  match maximum.1 with
  | some q => (q,maximum.2)
  | none =>
    let minimum := extreme false upper
    (minimum.1.getD MeasuredSignedRational.zero,maximum.2+minimum.2)

private theorem choice_value (lower upper : List SignedFraction) :
    MeasuredSignedRational.decode (choose lower upper).1 = RationalFourierMotzkin.choose
      (lower.map MeasuredSignedRational.decode) (upper.map MeasuredSignedRational.decode) := by
  have high := extreme_value lower true
  have low := extreme_value upper false
  simp only [ite_true] at high
  simp only [Bool.false_eq_true,ite_false] at low
  unfold choose RationalFourierMotzkin.choose
  rw [← high,← low]
  dsimp only
  cases (extreme true lower).1 <;> cases (extreme false upper).1 <;>
    simp only [Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MeasuredSignedRational.zero_value]

private def decodePoint {n : Nat} (point : Vector SignedFraction n) : Fin n → ℚ :=
  fun i => MeasuredSignedRational.decode (point.get i)

private def reconstruct {n : Nat} (projected : Projection n) (point : Vector SignedFraction n) :
    Vector SignedFraction (n+1) × Nat :=
  let low := projected.lower.map (fun r => MeasuredRationalRows.eval r point)
  let high := projected.upper.map (fun r => MeasuredRationalRows.eval r point)
  let selected := choose (low.map Prod.fst) (high.map Prod.fst)
  (Vector.ofFn (Fin.cons (α := fun _ => SignedFraction) selected.1 point.get),
    (low.map Prod.snd).sum+(high.map Prod.snd).sum+selected.2)

private theorem reconstructed_exact {n : Nat} (rows : List (Row (n+1))) (point : Vector SignedFraction n) :
    decodePoint (reconstruct (project rows) point).1 =
      RationalFourierMotzkin.extend (rows.map Row.decode) (decodePoint point) := by
  obtain ⟨_,lo,hi⟩ := projected_exact rows
  funext i
  change MeasuredSignedRational.decode ((Vector.ofFn (Fin.cons (α := fun _ => SignedFraction) _ point.get))[i.val]) = _
  rw [Vector.getElem_ofFn]
  induction i using Fin.cases with
  | zero =>
    change MeasuredSignedRational.decode (choose
      (((project rows).lower.map (fun r => MeasuredRationalRows.eval r point)).map Prod.fst)
      (((project rows).upper.map (fun r => MeasuredRationalRows.eval r point)).map Prod.fst)).1 = _
    simp only [choice_value,List.map_map,Function.comp_def,MeasuredRationalRows.eval_value]
    have view (entries : List (Row n)) :
        entries.map (fun r => r.decode.eval (fun i => MeasuredSignedRational.decode (point.get i))) =
        (entries.map Row.decode).map (fun r => r.eval (fun i => MeasuredSignedRational.decode (point.get i))) := by
      simp only [List.map_map,Function.comp_def]
    rw [view (project rows).lower,view (project rows).upper,lo,hi]
    simp only [List.map_map,Function.comp_def,RationalFourierMotzkin.extend,Fin.cons_zero]
    rfl
  | succ i => rfl

private def constants : List (Row 0) → Bool × Nat
  | [] => (true,0)
  | r::rows =>
    let check := MeasuredSignedRational.less r.constant MeasuredSignedRational.zero
    if check.1 then (false,check.2)
    else
      let done := constants rows
      (done.1,check.2+done.2)

private theorem constants_value (rows : List (Row 0)) :
    (constants rows).1 = (rows.map Row.decode).all (fun r => 0 ≤ r.constant) := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    have cmp := MeasuredSignedRational.less_value r.constant MeasuredSignedRational.zero
    rw [MeasuredSignedRational.zero_value] at cmp
    by_cases bad : MeasuredSignedRational.decode r.constant < 0
    · have opp := not_le_of_gt bad
      simp [constants,cmp.mpr bad,MeasuredRationalRows.Row.decode,opp]
    · have nonnegative := le_of_not_gt bad
      have flag := Bool.eq_false_of_not_eq_true (bad ∘ cmp.mp)
      simp [constants,flag,ih,MeasuredRationalRows.Row.decode,nonnegative]

private def solveStored : (n : Nat) → List (Row n) → Option (Vector SignedFraction n) × Nat
  | 0,rows =>
    let reached := constants rows
    (if reached.1 then some #v[] else none,reached.2)
  | n+1,rows =>
    let projected := project rows
    let child := solveStored n projected.rows
    match child.1 with
    | none => (none,projected.work+child.2)
    | some point =>
      let restored := reconstruct projected point
      (some restored.1,projected.work+child.2+restored.2)

/-- Compute the signed binary point and its scalar binary work. A failed
recursion ends before back-substitution. -/
def solve (n : Nat) (rows : List (Row n)) : Option (Fin n → ℚ) × Nat :=
  let reached := solveStored n rows
  (reached.1.map decodePoint,reached.2)

theorem solve_value (n : Nat) (rows : List (Row n)) :
    (solve n rows).1 = RationalFourierMotzkin.solve n (rows.map Row.decode) := by
  induction n with
  | zero =>
    rw [RationalFourierMotzkin.solve_zero]
    simp only [solve,solveStored,constants_value]
    split
    · simp only [Option.map_some,Option.some.injEq]
      funext i
      exact Fin.elim0 i
    · rfl
  | succ n ih =>
    rw [RationalFourierMotzkin.solve_step,← (projected_exact rows).1,← ih]
    unfold solve
    rw [solveStored]
    dsimp only
    cases (solveStored n (project rows).rows).1 with
    | none => rfl
    | some point => simp only [Option.map_some,reconstructed_exact]

/-- Decide infeasibility by projecting to constants. A feasible decision
needs no back-substitution or point decoding. -/
def infeasible : (n : Nat) → List (Row n) → Bool × Nat
  | 0,rows =>
    let reached := constants rows
    (!reached.1,reached.2)
  | n+1,rows =>
    let projected := project rows
    let child := infeasible n projected.rows
    (child.1,projected.work+child.2)

private theorem infeasible_spec (n : Nat) (rows : List (Row n)) :
    (infeasible n rows).1 = (solveStored n rows).1.isNone ∧ (infeasible n rows).2 ≤ (solveStored n rows).2 := by
  induction n with
  | zero =>
    cases checked : (constants rows).1 <;> simp [infeasible,solveStored,checked]
  | succ n ih =>
    obtain ⟨decision,fee⟩ := ih (project rows).rows
    rw [infeasible,solveStored]
    dsimp only
    cases child : (solveStored n (project rows).rows).1 with
    | none =>
      simpa only [child,Option.isNone_none] using And.intro decision (Nat.add_le_add_left fee (project rows).work)
    | some point =>
      have paid := (Nat.add_le_add_left fee (project rows).work).trans
        (Nat.le_add_right _ (reconstruct (project rows) point).2)
      simpa only [child,Option.isNone_some] using And.intro decision paid

theorem infeasible_value (n : Nat) (rows : List (Row n)) :
    (infeasible n rows).1 = (solve n rows).1.isNone := by
  rw [(infeasible_spec n rows).1]
  change (solveStored n rows).1.isNone = ((solveStored n rows).1.map decodePoint).isNone
  cases (solveStored n rows).1 <;> rfl

theorem infeasible_work_le (n : Nat) (rows : List (Row n)) :
    (infeasible n rows).2 ≤ (solve n rows).2 :=
  (infeasible_spec n rows).2

/-- Project the stored rows and use the supplied checker at dimension zero. -/
def infeasibleWithTerminal (terminal : List (Row 0) → Bool × Nat) :
    (n : Nat) → List (Row n) → Bool × Nat
  | 0,rows =>
    let reached := terminal rows
    (!reached.1,reached.2)
  | n+1,rows =>
    let projected := project rows
    let child := infeasibleWithTerminal terminal n projected.rows
    (child.1,projected.work+child.2)

theorem infeasibleWithTerminal_value (terminal : List (Row 0) → Bool × Nat)
    (agrees : ∀ rows, (terminal rows).1 = (rows.map Row.decode).all (fun r => 0 ≤ r.constant))
    (n : Nat) (rows : List (Row n)) : (infeasibleWithTerminal terminal n rows).1 = (infeasible n rows).1 := by
  induction n with
  | zero =>
    simp only [infeasibleWithTerminal,infeasible,agrees,constants_value]
  | succ n ih => exact ih (project rows).rows

open BinaryRational (StoredBounded)
open MeasuredSignedRational (stepBudget)

private theorem sum_work_le {α : Type*} (xs : List α) (work : α → Nat) (cap : Nat)
    (fits : ∀ x ∈ xs, work x ≤ cap) : (xs.map work).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have head := fits x List.mem_cons_self
    have tail := ih (fun y h => fits y (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm ..)

private theorem fit_mono {q : SignedFraction} {B C : Nat} (fit : StoredBounded q.fields B) (le : B ≤ C) :
    StoredBounded q.fields C := ⟨fit.1.trans le,fit.2.trans le⟩

private theorem row_fit_mono {n B C : Nat} {r : Row n} (fit : r.Fits B) (le : B ≤ C) : r.Fits C :=
  ⟨fit_mono fit.1 le,fun i => fit_mono (fit.2 i) le⟩

private theorem zero_fit {B : Nat} (positive : 1 ≤ B) : StoredBounded MeasuredSignedRational.zero.fields B :=
  fit_mono (show StoredBounded MeasuredSignedRational.zero.fields 1 from ⟨by decide,by decide⟩) positive

private theorem classify_lengths {n : Nat} (rows : List (Row (n+1))) :
    let p := classify rows
    p.zero.length+p.lower.length+p.upper.length = rows.length := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    dsimp only [classify]
    split
    · simp only [List.length_cons]
      omega
    · split <;> simp only [List.length_cons] <;> omega

private theorem classify_members {n : Nat} (rows : List (Row (n+1))) :
    let p := classify rows
    p.zero ⊆ rows ∧ p.lower ⊆ rows ∧ p.upper ⊆ rows := by
  induction rows with
  | nil => exact ⟨List.Subset.refl _,List.Subset.refl _,List.Subset.refl _⟩
  | cons r rest ih =>
    obtain ⟨ze,lo,hi⟩ := ih
    dsimp only [classify]
    split
    · exact ⟨fun _ h => List.mem_cons_of_mem _ (ze h),List.cons_subset_cons r lo,
        fun _ h => List.mem_cons_of_mem _ (hi h)⟩
    · split
      · exact ⟨fun _ h => List.mem_cons_of_mem _ (ze h),fun _ h => List.mem_cons_of_mem _ (lo h),
          List.cons_subset_cons r hi⟩
      · exact ⟨List.cons_subset_cons r ze,fun _ h => List.mem_cons_of_mem _ (lo h),
          fun _ h => List.mem_cons_of_mem _ (hi h)⟩

private theorem classify_paid {n B : Nat} (positive : 1 ≤ B) (rows : List (Row (n+1)))
    (fits : ∀ r ∈ rows, r.Fits B) : (classify rows).work ≤ rows.length*(2*stepBudget B) := by
  induction rows with
  | nil => simp [classify]
  | cons r rest ih =>
    have pivot := (fits r List.mem_cons_self).2 0
    have left := MeasuredSignedRational.less_paid (zero_fit positive) pivot
    have right := MeasuredSignedRational.less_paid pivot (zero_fit positive)
    have child := ih (fun row member => fits row (List.mem_cons_of_mem _ member))
    dsimp only [classify]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    split
    · dsimp only; omega
    · split <;> dsimp only <;> omega

private theorem tail_fit {n B : Nat} {r : Row (n+1)} (fit : r.Fits B) : (tailRow r).Fits B := by
  refine ⟨fit.1,fun i => ?_⟩
  change StoredBounded ((Vector.ofFn (fun j : Fin n => r.coeff.get j.succ))[i.val]).fields B
  rw [Vector.getElem_ofFn]
  exact fit.2 i.succ

private theorem pair_count {α β γ : Type*} (xs : List α) (ys : List β) (pair : α → β → γ) :
    (xs.flatMap fun x => ys.map (pair x)).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.add_mul,Nat.one_mul]
    exact Nat.add_comm ..

private def endpointWidth (B : Nat) : Nat := 3*B+2
private def projectionWidth (B : Nat) : Nat := endpointWidth (endpointWidth B)

private def projectionBudget (n m B : Nat) : Nat :=
  m*(2*stepBudget B) + m*((n+1)*stepBudget B) + m*((n+1)*stepBudget B) +
    (m*m)*((n+1)*stepBudget (endpointWidth B))

private theorem endpointWidth_ge (B : Nat) : B ≤ endpointWidth B := by
  unfold endpointWidth
  omega

private structure ProjectionBound {n : Nat} (projected : Projection n) (m B : Nat) : Prop where
  rowCount : projected.rows.length ≤ m+m*m
  lowerCount : projected.lower.length ≤ m
  upperCount : projected.upper.length ≤ m
  rowsFit : ∀ r ∈ projected.rows, r.Fits (projectionWidth B)
  lowerFit : ∀ r ∈ projected.lower, r.Fits (endpointWidth B)
  upperFit : ∀ r ∈ projected.upper, r.Fits (endpointWidth B)
  work : projected.work ≤ projectionBudget n m B

private theorem project_bounds {n B : Nat} (positive : 1 ≤ B) (rows : List (Row (n+1)))
    (fits : ∀ r ∈ rows, r.Fits B) : ProjectionBound (project rows) rows.length B := by
  let p := classify rows
  let lowers := p.lower.map MeasuredRationalRows.endpoint
  let uppers := p.upper.map MeasuredRationalRows.endpoint
  let pairs := lowers.flatMap fun l => uppers.map fun u => MeasuredRationalRows.sub u.1 l.1
  have lengths : p.zero.length+p.lower.length+p.upper.length = rows.length := classify_lengths rows
  have included := classify_members rows
  have lowEach (q) (h : q ∈ lowers) : q.1.Fits (endpointWidth B) ∧ q.2 ≤ (n+1)*stepBudget B := by
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    exact MeasuredRationalRows.endpoint_bounds (fits r (included.2.1 mem))
  have highEach (q) (h : q ∈ uppers) : q.1.Fits (endpointWidth B) ∧ q.2 ≤ (n+1)*stepBudget B := by
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    exact MeasuredRationalRows.endpoint_bounds (fits r (included.2.2 mem))
  have pairEach (q) (h : q ∈ pairs) : q.1.Fits (projectionWidth B) ∧
      q.2 ≤ (n+1)*stepBudget (endpointWidth B) := by
    obtain ⟨l,hl,inside⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp inside
    exact MeasuredRationalRows.sub_bounds (highEach u hu).1 (lowEach l hl).1
  have lowerSize : lowers.length ≤ rows.length := by
    simp only [lowers,List.length_map]
    omega
  have upperSize : uppers.length ≤ rows.length := by
    simp only [uppers,List.length_map]
    omega
  have pairsSize : pairs.length ≤ rows.length*rows.length := by
    rw [show pairs.length=lowers.length*uppers.length from pair_count ..]
    exact Nat.mul_le_mul lowerSize upperSize
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change (p.zero.map tailRow ++ pairs.map Prod.fst).length ≤ _
    simp only [List.length_append,List.length_map]
    omega
  · simp only [project,List.length_map]
    change p.lower.length ≤ _
    omega
  · simp only [project,List.length_map]
    change p.upper.length ≤ _
    omega
  · intro r existsRow
    change r ∈ p.zero.map tailRow ++ pairs.map Prod.fst at existsRow
    rcases List.mem_append.mp existsRow with equal | pair
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp equal
      exact row_fit_mono (tail_fit (fits q (included.1 h))) ((endpointWidth_ge _).trans (endpointWidth_ge _))
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp pair
      exact (pairEach q h).1
  · intro r mem
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    exact (lowEach q h).1
  · intro r mem
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    exact (highEach q h).1
  · have lowerFee := (sum_work_le lowers Prod.snd _ (fun q h => (lowEach q h).2)).trans
      (Nat.mul_le_mul_right ((n+1)*stepBudget B) lowerSize)
    have upperFee := (sum_work_le uppers Prod.snd _ (fun q h => (highEach q h).2)).trans
      (Nat.mul_le_mul_right ((n+1)*stepBudget B) upperSize)
    have pairFee := (sum_work_le pairs Prod.snd _ (fun q h => (pairEach q h).2)).trans
      (Nat.mul_le_mul_right ((n+1)*stepBudget (endpointWidth B)) pairsSize)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (classify_paid positive rows fits) lowerFee) upperFee) pairFee

private theorem extreme_bounds {B : Nat} (values : List SignedFraction) (wantMax : Bool)
    (fits : ∀ q ∈ values, StoredBounded q.fields B) :
    (∀ q, (extreme wantMax values).1 = some q → StoredBounded q.fields B) ∧
      (extreme wantMax values).2 ≤ values.length*stepBudget B := by
  induction values with
  | nil =>
    refine ⟨?_,Nat.zero_le _⟩
    intro q h
    cases h
  | cons a rest ih =>
    have first := fits a List.mem_cons_self
    obtain ⟨restFit,restPaid⟩ := ih (fun q h => fits q (List.mem_cons_of_mem _ h))
    have length : rest.length*stepBudget B ≤ (a::rest).length*stepBudget B := Nat.mul_le_mul_right _ (by simp)
    dsimp only [extreme]
    cases found : (extreme wantMax rest).1 with
    | none =>
      refine ⟨?_,restPaid.trans length⟩
      intro q h
      change some a = some q at h
      exact Option.some.inj h ▸ first
    | some b =>
      have last := restFit b found
      let comparison := if wantMax then MeasuredSignedRational.less a b else MeasuredSignedRational.less b a
      have paid : comparison.2 ≤ stepBudget B := by
        cases direction : wantMax
        · simpa only [comparison,direction,Bool.false_eq_true,ite_false] using MeasuredSignedRational.less_paid last first
        · simpa only [comparison,direction,ite_true] using MeasuredSignedRational.less_paid first last
      refine ⟨?_,(Nat.add_le_add restPaid paid).trans_eq (by simp [Nat.add_mul])⟩
      intro q h
      change some (if comparison.1 then b else a) = some q at h
      obtain rfl := Option.some.inj h
      split <;> assumption

private theorem choose_bounds {B : Nat} (positive : 1 ≤ B) (lower upper : List SignedFraction)
    (lowFits : ∀ q ∈ lower, StoredBounded q.fields B) (highFits : ∀ q ∈ upper, StoredBounded q.fields B) :
    StoredBounded (choose lower upper).1.fields B ∧ (choose lower upper).2 ≤ (lower.length+upper.length)*stepBudget B := by
  obtain ⟨lo,lowFee⟩ := extreme_bounds lower true lowFits
  obtain ⟨hi,highFee⟩ := extreme_bounds upper false highFits
  unfold choose
  dsimp only
  cases high : (extreme true lower).1 with
  | some a => exact ⟨lo a high,lowFee.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))⟩
  | none =>
    refine ⟨?_,(Nat.add_le_add lowFee highFee).trans_eq (Nat.add_mul ..).symm⟩
    cases low : (extreme false upper).1 with
    | some b => exact hi b low
    | none => exact zero_fit positive

private def evaluationInputWidth (B child : Nat) : Nat := max (endpointWidth B) child

private def reconstructionWidth (n B child : Nat) : Nat :=
  max 1 (max child (MeasuredRationalRows.evalWidth n (evaluationInputWidth B child)))

private def reconstructionBudget (n m B child : Nat) : Nat :=
  m*MeasuredRationalRows.evalBudget n (evaluationInputWidth B child) +
    m*MeasuredRationalRows.evalBudget n (evaluationInputWidth B child) +
    (m+m)*stepBudget (reconstructionWidth n B child)

private theorem reconstruct_bounds {n m B child : Nat} {p : Projection n}
    (bound : ProjectionBound p m B) (point : Vector SignedFraction n)
    (pointFits : ∀ i, StoredBounded (point.get i).fields child) :
    (∀ i, StoredBounded ((reconstruct p point).1.get i).fields (reconstructionWidth n B child)) ∧
      (reconstruct p point).2 ≤ reconstructionBudget n m B child := by
  let width := evaluationInputWidth B child
  let W := reconstructionWidth n B child
  let low := p.lower.map (fun r => MeasuredRationalRows.eval r point)
  let high := p.upper.map (fun r => MeasuredRationalRows.eval r point)
  let selected := choose (low.map Prod.fst) (high.map Prod.fst)
  have outPos : 1 ≤ W := Nat.le_max_left _ _
  have fitPoint (i : Fin n) : StoredBounded (point.get i).fields width :=
    fit_mono (pointFits i) (Nat.le_max_right _ _)
  have evaluation {r : Row n} (rFit : r.Fits (endpointWidth B)) :
      StoredBounded (MeasuredRationalRows.eval r point).1.fields W ∧
      (MeasuredRationalRows.eval r point).2 ≤ MeasuredRationalRows.evalBudget n width := by
    have fee := MeasuredRationalRows.eval_bounds (row_fit_mono rFit (Nat.le_max_left _ _)) fitPoint
    have widen : MeasuredRationalRows.evalWidth n width ≤ W :=
      (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
    exact ⟨fit_mono fee.1 widen,fee.2⟩
  have chosen : StoredBounded selected.1.fields W ∧ selected.2 ≤ (m+m)*stepBudget W := by
    have lowFit (q) (h : q ∈ low.map Prod.fst) : StoredBounded q.fields W := by
      obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp h
      obtain ⟨row,member,rfl⟩ := List.mem_map.mp listed
      exact (evaluation (bound.lowerFit row member)).1
    have highFit (q) (h : q ∈ high.map Prod.fst) : StoredBounded q.fields W := by
      obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp h
      obtain ⟨row,member,rfl⟩ := List.mem_map.mp listed
      exact (evaluation (bound.upperFit row member)).1
    obtain ⟨fits,paid⟩ := choose_bounds outPos (low.map Prod.fst) (high.map Prod.fst) lowFit highFit
    simp only [low,high,List.length_map] at paid
    exact ⟨fits,paid.trans (Nat.mul_le_mul_right _ (Nat.add_le_add bound.lowerCount bound.upperCount))⟩
  refine ⟨fun i => ?_,?_⟩
  · change StoredBounded ((Vector.ofFn (Fin.cons (α := fun _ => SignedFraction) selected.1 point.get))[i.val]).fields W
    rw [Vector.getElem_ofFn]
    induction i using Fin.cases with
    | zero => exact chosen.1
    | succ i => exact fit_mono (pointFits i) ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · have lowFee := sum_work_le p.lower (fun r => (MeasuredRationalRows.eval r point).2) _
        (fun r h => (evaluation (bound.lowerFit r h)).2)
    have highFee := sum_work_le p.upper (fun r => (MeasuredRationalRows.eval r point).2) _
        (fun r h => (evaluation (bound.upperFit r h)).2)
    have lower := lowFee.trans (Nat.mul_le_mul_right _ bound.lowerCount)
    have upper := highFee.trans (Nat.mul_le_mul_right _ bound.upperCount)
    change (low.map Prod.snd).sum+(high.map Prod.snd).sum+selected.2 ≤
      m*MeasuredRationalRows.evalBudget n width+m*MeasuredRationalRows.evalBudget n width+(m+m)*stepBudget W
    simp only [low,high,List.map_map,Function.comp_def]
    exact Nat.add_le_add (Nat.add_le_add lower upper) chosen.2

private theorem constants_paid {B : Nat} (positive : 1 ≤ B) (rows : List (Row 0))
    (fits : ∀ r ∈ rows, r.Fits B) : (constants rows).2 ≤ rows.length*stepBudget B := by
  induction rows with
  | nil => simp [constants]
  | cons r rest ih =>
    have charge := MeasuredSignedRational.less_paid (fits r List.mem_cons_self).1 (zero_fit positive)
    have tail := ih (fun row h => fits row (List.mem_cons_of_mem _ h))
    dsimp only [constants]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

/-- Width of a stored output point in terms of the input field width and
the number of coordinates. The row count affects work but not this width. -/
def pointWidth : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,B => reconstructionWidth n B (pointWidth n (projectionWidth B))

/-- Scalar binary work for the full feasibility solver, including projection,
evaluating and comparing endpoints, and restoring a feasible point. -/
def workBudget : Nat → Nat → Nat → Nat
  | 0,m,B => m*stepBudget B
  | n+1,m,B => projectionBudget n m B + workBudget n (m+m*m) (projectionWidth B) +
      reconstructionBudget n m B (pointWidth n (projectionWidth B))

private theorem workBudget_mono (n : Nat) {m k : Nat} (less : m ≤ k) (B : Nat) :
    workBudget n m B ≤ workBudget n k B := by
  induction n generalizing m k B with
  | zero => exact Nat.mul_le_mul_right _ less
  | succ n ih =>
    have square := Nat.mul_le_mul less less
    have projected := ih (Nat.add_le_add less square) (projectionWidth B)
    unfold workBudget projectionBudget reconstructionBudget
    gcongr

/-- The decision envelope charges projection and the terminal comparison. -/
def decisionBudget : Nat → Nat → Nat → Nat
  | 0,m,B => m*stepBudget B
  | n+1,m,B => projectionBudget n m B + decisionBudget n (m+m*m) (projectionWidth B)

private theorem decisionBudget_mono_rows (n : Nat) {m k : Nat} (less : m ≤ k) (B : Nat) :
    decisionBudget n m B ≤ decisionBudget n k B := by
  induction n generalizing m k B with
  | zero => exact Nat.mul_le_mul_right _ less
  | succ n ih =>
    have square := Nat.mul_le_mul less less
    have projected := ih (Nat.add_le_add less square) (projectionWidth B)
    unfold decisionBudget projectionBudget
    gcongr

theorem decisionBudget_le_workBudget (n m B : Nat) :
    decisionBudget n m B ≤ workBudget n m B := by
  induction n generalizing m B with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold decisionBudget workBudget
    exact (Nat.add_le_add_left (ih _ _) _).trans (Nat.le_add_right ..)

theorem infeasible_paid (n : Nat) {B : Nat} (positive : 1 ≤ B) (rows : List (Row n))
    (fits : ∀ r ∈ rows, r.Fits B) : (infeasible n rows).2 ≤ decisionBudget n rows.length B := by
  induction n generalizing B with
  | zero => exact constants_paid positive rows fits
  | succ n ih =>
    let projected := project rows
    have shape := project_bounds positive rows fits
    have widthPos : 1 ≤ projectionWidth B := positive.trans ((endpointWidth_ge _).trans (endpointWidth_ge _))
    have child := (ih widthPos projected.rows shape.rowsFit).trans
      (decisionBudget_mono_rows n shape.rowCount (projectionWidth B))
    exact Nat.add_le_add shape.work child

/-- A projection envelope with an explicit per-row terminal charge. -/
def decisionBudgetWithTerminal (terminalCost : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,m,B => m*terminalCost B
  | n+1,m,B => projectionBudget n m B + decisionBudgetWithTerminal terminalCost n (m+m*m) (projectionWidth B)

private theorem decisionBudgetWithTerminal_mono (terminalCost : Nat → Nat) (n : Nat) {m k : Nat}
    (less : m ≤ k) (B : Nat) : decisionBudgetWithTerminal terminalCost n m B ≤ decisionBudgetWithTerminal terminalCost n k B := by
  induction n generalizing m k B with
  | zero => exact Nat.mul_le_mul_right _ less
  | succ n ih =>
    have square := Nat.mul_le_mul less less
    have projected := ih (Nat.add_le_add less square) (projectionWidth B)
    unfold decisionBudgetWithTerminal projectionBudget
    gcongr

theorem infeasibleWithTerminal_paid (terminal : List (Row 0) → Bool × Nat) (terminalCost : Nat → Nat)
    (terminalPaid : ∀ B, 1 ≤ B → ∀ rows : List (Row 0), (∀ r ∈ rows, r.Fits B) →
      (terminal rows).2 ≤ rows.length*terminalCost B)
    (n : Nat) {B : Nat} (positive : 1 ≤ B) (rows : List (Row n))
    (fits : ∀ r ∈ rows, r.Fits B) : (infeasibleWithTerminal terminal n rows).2 ≤ decisionBudgetWithTerminal terminalCost n rows.length B := by
  induction n generalizing B with
  | zero => exact terminalPaid B positive rows fits
  | succ n ih =>
    let projected := project rows
    have shape := project_bounds positive rows fits
    have widthPos : 1 ≤ projectionWidth B := positive.trans ((endpointWidth_ge _).trans (endpointWidth_ge _))
    have child := (ih widthPos projected.rows shape.rowsFit).trans
      (decisionBudgetWithTerminal_mono terminalCost n shape.rowCount (projectionWidth B))
    exact Nat.add_le_add shape.work child

private theorem solveStored_bounds (n : Nat) {B : Nat} (positive : 1 ≤ B) (rows : List (Row n))
    (fits : ∀ r ∈ rows, r.Fits B) :
    (∀ point, (solveStored n rows).1 = some point → ∀ i, StoredBounded (point.get i).fields (pointWidth n B)) ∧
      (solveStored n rows).2 ≤ workBudget n rows.length B := by
  induction n generalizing B with
  | zero => exact ⟨fun _ _ i => Fin.elim0 i,constants_paid positive rows fits⟩
  | succ n ih =>
    let p := project rows
    have shape := project_bounds positive rows fits
    have widthPos : 1 ≤ projectionWidth B := positive.trans ((endpointWidth_ge _).trans (endpointWidth_ge _))
    obtain ⟨childFit,childFee⟩ := ih widthPos p.rows shape.rowsFit
    have work := childFee.trans (workBudget_mono n shape.rowCount (projectionWidth B))
    rw [solveStored]
    dsimp only
    cases found : (solveStored n p.rows).1 with
    | none =>
      dsimp only
      constructor
      · intro _ impossible
        cases impossible
      · exact (Nat.add_le_add shape.work work).trans (Nat.le_add_right ..)
    | some point =>
      obtain ⟨restoreFit,restoreFee⟩ := reconstruct_bounds shape point (childFit point found)
      dsimp only
      exact ⟨fun _ h => Option.some.inj h ▸ restoreFit,
        Nat.add_le_add (Nat.add_le_add shape.work work) restoreFee⟩

theorem solve_paid (n : Nat) {B : Nat} (positive : 1 ≤ B) (rows : List (Row n))
    (fits : ∀ r ∈ rows, r.Fits B) : (solve n rows).2 ≤ workBudget n rows.length B :=
  (solveStored_bounds n positive rows fits).2

/-- Run the verified binary solver on prepared rational rows, including
their one-time conversion to signed binary fields. -/
def solveRational (n : Nat) (rows : List (RationalFourierMotzkin.Row n)) : Option (Fin n → ℚ) × Nat :=
  let encoded := rows.map MeasuredRationalRows.encode
  let reached := solve n (encoded.map Prod.fst)
  (reached.1,(encoded.map Prod.snd).sum+reached.2)

theorem solveRational_value (n : Nat) (rows : List (RationalFourierMotzkin.Row n)) :
    (solveRational n rows).1 = RationalFourierMotzkin.solve n rows := by
  simp only [solveRational,solve_value,List.map_map,Function.comp_def,MeasuredRationalRows.encode_value]
  change RationalFourierMotzkin.solve n (rows.map id) = _
  rw [List.map_id_fun,id_eq]

def rationalWorkBudget (n m magnitude : Nat) : Nat :=
  m*MeasuredRationalRows.encodeBudget n magnitude.size + workBudget n m magnitude.size

theorem rationalWorkBudget_mono {m M : Nat} (rows : m ≤ M) (n a : Nat) :
    rationalWorkBudget n m a ≤ rationalWorkBudget n M a :=
  Nat.add_le_add (Nat.mul_le_mul_right _ rows) (workBudget_mono n rows a.size)

private theorem endpointWidth_mono {B C : Nat} (width : B ≤ C) : endpointWidth B ≤ endpointWidth C := by
  unfold endpointWidth
  omega

private theorem evaluationInputWidth_mono {B C child other : Nat} (width : B ≤ C) (points : child ≤ other) :
    evaluationInputWidth B child ≤ evaluationInputWidth C other :=
  max_le_max (endpointWidth_mono width) points

private theorem reconstructionWidth_mono (n : Nat) {B C child other : Nat}
    (width : B ≤ C) (points : child ≤ other) : reconstructionWidth n B child ≤ reconstructionWidth n C other :=
  max_le_max (le_refl 1) (max_le_max points (MeasuredRationalRows.evalWidth_mono n (evaluationInputWidth_mono width points)))

private theorem pointWidth_mono (n : Nat) {B C : Nat} (width : B ≤ C) : pointWidth n B ≤ pointWidth n C := by
  induction n generalizing B C with
  | zero => exact le_refl _
  | succ n ih => exact reconstructionWidth_mono n width (ih (endpointWidth_mono (endpointWidth_mono width)))

private theorem workBudget_width_mono (n m : Nat) {B C : Nat} (width : B ≤ C) :
    workBudget n m B ≤ workBudget n m C := by
  induction n generalizing m B C with
  | zero => exact Nat.mul_le_mul_left _ (MeasuredSignedRational.stepBudget_mono width)
  | succ n ih =>
    have endpoint := endpointWidth_mono width
    have project := endpointWidth_mono endpoint
    have children := pointWidth_mono n project
    have direct := MeasuredSignedRational.stepBudget_mono width
    have endpoints := MeasuredSignedRational.stepBudget_mono endpoint
    have comparisons := MeasuredSignedRational.stepBudget_mono (reconstructionWidth_mono n width children)
    have evaluation := MeasuredRationalRows.evalBudget_mono n (evaluationInputWidth_mono width children)
    have recursion := ih (m+m*m) project
    unfold workBudget projectionBudget reconstructionBudget projectionWidth
    gcongr

private theorem workBudget_dimension_mono {n N : Nat} (dimension : n ≤ N) (m B : Nat) :
    workBudget n m B ≤ workBudget N m B := by
  apply monotone_nat_of_le_succ _ dimension
  intro k
  have larger := (workBudget_mono k (Nat.le_add_right m (m*m)) B).trans
    (workBudget_width_mono k (m+m*m) ((endpointWidth_ge _).trans (endpointWidth_ge _)))
  exact larger.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

theorem workBudget_monotone {n N m M B C : Nat} (dimension : n ≤ N) (rows : m ≤ M) (width : B ≤ C) :
    workBudget n m B ≤ workBudget N M C :=
  (workBudget_mono n rows B).trans ((workBudget_dimension_mono dimension M B).trans (workBudget_width_mono N M width))

theorem rationalWorkBudget_monotone {n N m M a A : Nat} (dimension : n ≤ N) (rows : m ≤ M) (magnitude : a ≤ A) :
    rationalWorkBudget n m a ≤ rationalWorkBudget N M A := by
  have width := Nat.size_le_size magnitude
  have encode : MeasuredRationalRows.encodeBudget n a.size ≤ MeasuredRationalRows.encodeBudget N A.size := by
    unfold MeasuredRationalRows.encodeBudget
    gcongr
  have binary := ((workBudget_width_mono n m width).trans (workBudget_mono n rows A.size)).trans
    (workBudget_dimension_mono dimension M A.size)
  exact Nat.add_le_add (Nat.mul_le_mul rows encode) binary

theorem solveRational_paid (n : Nat) {a : Nat} (positive : 1 ≤ a) (rows : List (RationalFourierMotzkin.Row n))
    (fits : ∀ r ∈ rows, r.Bounded a) : (solveRational n rows).2 ≤ rationalWorkBudget n rows.length a := by
  let encoded := rows.map MeasuredRationalRows.encode
  have inputs (r : Row n) (listed : r ∈ encoded.map Prod.fst) : r.Fits a.size := by
    obtain ⟨entry,member,rfl⟩ := List.mem_map.mp listed
    obtain ⟨row,original,rfl⟩ := List.mem_map.mp member
    exact (MeasuredRationalRows.encode_bounds (fits row original)).1
  have width : 1 ≤ a.size := Nat.size_le_size positive
  have fee := solve_paid n width (encoded.map Prod.fst) inputs
  simp only [encoded,List.length_map,List.map_map,Function.comp_def] at fee
  have encodedFee := sum_work_le rows (fun r => (MeasuredRationalRows.encode r).2) _
    (fun r h => (MeasuredRationalRows.encode_bounds (fits r h)).2)
  dsimp only [solveRational,rationalWorkBudget]
  simp only [List.map_map,Function.comp_def]
  exact Nat.add_le_add encodedFee fee

end DirectedFlowCutGap.MeasuredBinaryElimination
