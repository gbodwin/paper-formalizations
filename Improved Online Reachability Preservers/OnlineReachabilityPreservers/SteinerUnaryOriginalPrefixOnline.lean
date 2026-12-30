import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixOutputUnique
import OnlineReachabilityPreservers.SteinerBitBudget

/-! Online correctness, total transition cost, and expected competitive cost for native prefixes. -/

namespace OnlineReachabilityPreservers

private abbrev PrefixOnlineRows (n : ℕ) := List (Fin n × Fin n)

/-- The uniformly sampled budget word gives exactly the bounded-bit Section 5 graph. Extra supplied bits do not change it. -/
theorem steinerOriginalPrefixSourceGraph_budget {n : ℕ} (height : ℕ) (graph revealed : PrefixOnlineRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool) :
    steinerOriginalPrefixSourceGraph height graph revealed (List.ofFn bits++external)=
      completeSteinerRunWithBitBudget graph.toFinset height bits revealed := by
  let tape := List.ofFn bits++external
  have size : (List.ofFn bits).length=steinerBitBudget graph.toFinset height := List.length_ofFn
  have enough : steinerBitBudget graph.toFinset height≤tape.length := by
    simp only [tape,List.length_append,List.length_ofFn]
    exact Nat.le_add_right _ _
  have used : tape.take (steinerBitBudget graph.toFinset height)=List.ofFn bits := List.take_left' size
  change steinerOriginalPrefixSourceGraph height graph revealed tape=_
  rw [steinerOriginalPrefixSourceGraph,ite_eq_right (Nat.not_lt_of_ge enough),used,completeSteinerRunWithBitBudget_decode]
  generalize decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
    (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=outcome
  cases outcome <;> rfl

private theorem prefixOnline_budgetFields {n : ℕ} (height : ℕ) (graph : PrefixOnlineRows n)
    (tape : List Bool) (enough : steinerBitBudget graph.toFinset height≤tape.length) :
    ∃ bits : Fin (steinerBitBudget graph.toFinset height) → Bool,
      tape=List.ofFn bits++tape.drop (steinerBitBudget graph.toFinset height) := by
  let width := steinerBitBudget graph.toFinset height
  let word := tape.take width
  have full : word.length=width := List.length_take_of_le enough
  let bit : Fin width → Bool := fun i => word.get (Fin.cast full.symm i)
  have head : List.ofFn bit=word := by
    rw [← List.ofFn_get word]
    exact (List.ofFn_congr full _).symm
  exact ⟨bit,(List.take_append_drop width tape).symm.trans (congrArg (·++tape.drop width) head.symm)⟩

private theorem prefixOnline_fallback_correct {n : ℕ} (graph revealed : PrefixOnlineRows n) :
    steinerOriginalPrefixFallbackGraph graph revealed⊆graph.toFinset ∧
      Preserves graph.toFinset (steinerOriginalPrefixFallbackGraph graph revealed) revealed := by
  unfold steinerOriginalPrefixFallbackGraph
  split
  · rename_i empty
    refine ⟨Finset.empty_subset _,fun d present => ?_⟩
    have eq : d.1=d.2 := by
      by_contra unequal
      have found := mem_distinctNonselfTrace.mpr ⟨present,unequal⟩
      rw [empty] at found
      exact List.not_mem_nil found
    rw [eq]
    exact ⟨fun _ => Relation.ReflTransGen.refl,fun _ => Relation.ReflTransGen.refl⟩
  · exact ⟨fun _ member => member,fun _ _ => Iff.rfl⟩

private theorem prefixOnline_fallback_prefix {n : ℕ} (graph : PrefixOnlineRows n)
    {before after : PrefixOnlineRows n} (prefixOf : before<+:after) :
    steinerOriginalPrefixFallbackGraph graph before⊆steinerOriginalPrefixFallbackGraph graph after := by
  by_cases empty : distinctNonselfTrace before=[]
  · simp [steinerOriginalPrefixFallbackGraph,empty]
  · have later : distinctNonselfTrace after≠[] := by
      intro absent
      have contained := distinctNonselfTrace_prefix prefixOf
      rw [absent,List.prefix_nil] at contained
      exact empty contained
    simp [steinerOriginalPrefixFallbackGraph,empty,later]

/-- The graph on each native prefix is a subgraph of the original and serves every request revealed so far. -/
theorem steinerOriginalPrefixSourceGraph_correct {n : ℕ} (height : ℕ) (graph revealed : PrefixOnlineRows n)
    (tape : List Bool) (feasible : ∀ d∈revealed,Reach graph.toFinset d.1 d.2) :
    let out := steinerOriginalPrefixSourceGraph height graph revealed tape
    out⊆graph.toFinset ∧ Preserves graph.toFinset out revealed := by
  intro out
  by_cases shortage : tape.length<steinerBitBudget graph.toFinset height
  · have fallback : out=steinerOriginalPrefixFallbackGraph graph revealed := by
      change steinerOriginalPrefixSourceGraph height graph revealed tape=_
      rw [steinerOriginalPrefixSourceGraph,ite_eq_left shortage]
    rw [fallback]
    exact prefixOnline_fallback_correct graph revealed
  · obtain ⟨bits,word⟩ := prefixOnline_budgetFields height graph tape (Nat.le_of_not_gt shortage)
    have exactGraph : out=completeSteinerRunWithBitBudget graph.toFinset height bits revealed := by
      change steinerOriginalPrefixSourceGraph height graph revealed tape=_
      exact (congrArg (steinerOriginalPrefixSourceGraph height graph revealed) word).trans
        (steinerOriginalPrefixSourceGraph_budget height graph revealed bits _)
    rw [exactGraph]
    exact completeSteinerRunWithBitBudget_correct graph.toFinset height bits revealed feasible

/-- Same-seed native replay keeps earlier purchases for every feasible extension. -/
theorem steinerOriginalPrefixSourceGraph_prefix {n : ℕ} (height : ℕ) (graph : PrefixOnlineRows n)
    (tape : List Bool) {before after : PrefixOnlineRows n} (prefixOf : before<+:after)
    (feasible : ∀ d∈after,Reach graph.toFinset d.1 d.2) :
    steinerOriginalPrefixSourceGraph height graph before tape⊆steinerOriginalPrefixSourceGraph height graph after tape := by
  by_cases shortage : tape.length<steinerBitBudget graph.toFinset height
  · simp only [steinerOriginalPrefixSourceGraph,ite_eq_left shortage]
    exact prefixOnline_fallback_prefix graph prefixOf
  · obtain ⟨bits,word⟩ := prefixOnline_budgetFields height graph tape (Nat.le_of_not_gt shortage)
    have actual (revealed : PrefixOnlineRows n) :
        steinerOriginalPrefixSourceGraph height graph revealed tape=
          completeSteinerRunWithBitBudget graph.toFinset height bits revealed :=
      (congrArg (steinerOriginalPrefixSourceGraph height graph revealed) word).trans
        (steinerOriginalPrefixSourceGraph_budget height graph revealed bits _)
    rw [actual before,actual after]
    exact completeSteinerRunWithBitBudget_prefix graph.toFinset height bits prefixOf feasible

/-- The graphs uniquely interpreted from two actual output tapes are nested and the later one preserves its requests. -/
theorem steinerUnaryOriginalPrefixMachine_online {n : ℕ} (height : ℕ) (graph : PrefixOnlineRows n)
    (tape : List Bool) {before after : PrefixOnlineRows n} {first last : Arcs (Fin n)} (prefixOf : before<+:after)
    (feasible : ∀ d∈after,Reach graph.toFinset d.1 d.2)
    (readFirst : SteinerUnaryPrefixGraphRep n ((steinerUnaryOriginalPrefixMachineHalted height graph before tape).stk 1287) first)
    (readLast : SteinerUnaryPrefixGraphRep n ((steinerUnaryOriginalPrefixMachineHalted height graph after tape).stk 1287) last) :
    first⊆last ∧ last⊆graph.toFinset ∧ Preserves graph.toFinset last after := by
  have beforeFeasible : ∀ d∈before,Reach graph.toFinset d.1 d.2 :=
    fun d present => feasible d (prefixOf.subset present)
  rw [readFirst.unique (steinerUnaryOriginalPrefixMachine_output_correct height graph before tape beforeFeasible),
    readLast.unique (steinerUnaryOriginalPrefixMachine_output_correct height graph after tape feasible)]
  exact ⟨steinerOriginalPrefixSourceGraph_prefix height graph tape prefixOf feasible,
    steinerOriginalPrefixSourceGraph_correct height graph after tape feasible⟩

private theorem prefixOnline_inputLength {n : ℕ} (graph : PrefixOnlineRows n) (tape : List Bool)
    {before after : PrefixOnlineRows n} (prefixOf : before<+:after) :
    (encodeSteinerForestOriginalReplayContextSetup graph tape before).length≤
      (encodeSteinerForestOriginalReplayContextSetup graph tape after).length := by
  obtain ⟨more,rfl⟩ := prefixOf
  simp only [encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,List.flatMap_append,
    List.length_append,List.length_cons]
  omega

private theorem prefixOnline_arrivalCount {n : ℕ} (graph revealed : PrefixOnlineRows n) (tape : List Bool) :
    revealed.length≤(encodeSteinerForestOriginalReplayContextSetup graph tape revealed).length := by
  have rows : revealed.length≤(revealed.flatMap steinerForestOriginalRoundArrivalWord).length := by
    induction revealed with
    | nil => simp
    | cons demand more ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append,steinerForestOriginalRoundArrivalWord_length]
      omega
  simp only [encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,
    List.length_append,List.length_cons]
  omega

/-- Replaying the same seed on each revealed prefix uses these actual transition counts. -/
noncomputable def steinerUnaryOriginalPrefixTraceTicks {n : ℕ} (height : ℕ) (graph revealed : PrefixOnlineRows n)
    (tape : List Bool) : ℕ :=
  ∑ i ∈ Finset.range (revealed.length+1), (steinerUnaryOriginalPrefixMachine_run height graph (revealed.take i) tape).steps

/-- The sum includes the empty prefix and one native call after each reveal. -/
theorem steinerUnaryOriginalPrefixTraceTicks_polynomial {n : ℕ} (height : ℕ) (graph revealed : PrefixOnlineRows n)
    (tape : List Bool) :
    let size := (encodeSteinerForestOriginalReplayContextSetup graph tape revealed).length
    steinerUnaryOriginalPrefixTraceTicks height graph revealed tape≤
      ((Polynomial.X+Polynomial.C 1)*steinerUnaryOriginalPrefixMachineClock height).eval size := by
  intro size
  let P := steinerUnaryOriginalPrefixMachineClock height
  have mono : Monotone P.eval := by
    intro a b ab
    change P.eval a≤P.eval b
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _)
  have arrivals : revealed.length≤size := prefixOnline_arrivalCount graph revealed tape
  unfold steinerUnaryOriginalPrefixTraceTicks
  calc
    _ ≤ ∑ _ ∈ Finset.range (revealed.length+1), P.eval size := Finset.sum_le_sum fun i _ =>
      (steinerUnaryOriginalPrefixMachine_run height graph (revealed.take i) tape).steps_le_m.trans
        (mono (prefixOnline_inputLength graph tape (List.take_prefix i revealed)))
    _ = (revealed.length+1)*P.eval size := by simp
    _ ≤ (size+1)*P.eval size := Nat.mul_le_mul_right _ (Nat.succ_le_succ arrivals)
    _ = _ := by simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,P]

/-- Theorem 21's draw law gives the same expected rate for the graphs represented by the native output words. -/
theorem theorem21_online_steiner_native_prefix_expected {ε : ℝ} (epsilon : 0<ε) :
    ∃ height : ℕ, 0<height ∧ ∃ K : ℝ, 0<K ∧
      ∀ (n : ℕ) (graph revealed : PrefixOnlineRows n) (Z : Arcs (Fin n)), Z⊆graph.toFinset →
        (∀ d∈revealed,Reach Z d.1 d.2) →
        ∀ result : (Fin (steinerBitBudget graph.toFinset height) → Bool) → Arcs (Fin n),
          (∀ bits,SteinerUnaryPrefixGraphRep n
            ((steinerUnaryOriginalPrefixMachineHalted height graph revealed (List.ofFn bits)).stk 1287) (result bits)) →
          (∑ bits,((result bits).card : ℝ)) / (Fintype.card (Fin (steinerBitBudget graph.toFinset height) → Bool) : ℝ)≤
            K*(n : ℝ)^(3/5+ε)*Z.card := by
  obtain ⟨height,heightPos,K,Kpos,bound⟩ := theorem21_online_steiner_bounded_bits_finite epsilon
  refine ⟨height,heightPos,K,Kpos,?_⟩
  intro n graph revealed Z subset feasible result interprets
  have possible : ∀ d∈revealed,Reach graph.toFinset d.1 d.2 :=
    fun d present => reach_mono subset (feasible d present)
  have exactGraph (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) :
      result bits=completeSteinerRunWithBitBudget graph.toFinset height bits revealed := by
    have interpreted := (interprets bits).unique
      (steinerUnaryOriginalPrefixMachine_output_correct height graph revealed (List.ofFn bits) possible)
    have graphEq := steinerOriginalPrefixSourceGraph_budget height graph revealed bits []
    simp only [List.append_nil] at graphEq
    exact interpreted.trans graphEq
  simpa only [exactGraph,Fintype.card_fin] using bound (Fin n) revealed subset feasible

/-- Native bounded-bit output graphs exist for each draw and have the paper's expected Theorem 21 rate. -/
theorem theorem21_online_steiner_native_sampled {ε : ℝ} (epsilon : 0<ε) :
    ∃ height : ℕ, 0<height ∧ ∃ K : ℝ, 0<K ∧
      ∀ (n : ℕ) (graph revealed : PrefixOnlineRows n) (Z : Arcs (Fin n)), Z⊆graph.toFinset →
        (∀ d∈revealed,Reach Z d.1 d.2) →
        let output := fun bits : Fin (steinerBitBudget graph.toFinset height) → Bool =>
          steinerOriginalPrefixSourceGraph height graph revealed (List.ofFn bits)
        (∀ bits,SteinerUnaryPrefixGraphRep n
          ((steinerUnaryOriginalPrefixMachineHalted height graph revealed (List.ofFn bits)).stk 1287) (output bits)) ∧
        (∑ bits,((output bits).card : ℝ)) / (Fintype.card (Fin (steinerBitBudget graph.toFinset height) → Bool) : ℝ)≤
          K*(n : ℝ)^(3/5+ε)*Z.card := by
  obtain ⟨height,heightPos,K,Kpos,bound⟩ := theorem21_online_steiner_native_prefix_expected epsilon
  refine ⟨height,heightPos,K,Kpos,?_⟩
  intro n graph revealed Z subset feasible output
  have possible : ∀ d∈revealed,Reach graph.toFinset d.1 d.2 :=
    fun d present => reach_mono subset (feasible d present)
  have out (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) :
      SteinerUnaryPrefixGraphRep n
        ((steinerUnaryOriginalPrefixMachineHalted height graph revealed (List.ofFn bits)).stk 1287) (output bits) :=
    steinerUnaryOriginalPrefixMachine_output_correct height graph revealed (List.ofFn bits) possible
  exact ⟨out,bound n graph revealed Z subset feasible output out⟩

end OnlineReachabilityPreservers
