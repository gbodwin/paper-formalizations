import DirectedFlowCutGap.RationalCorridorOracleFees
import DirectedFlowCutGap.RationalClippedQueryWidths

/-! Validate the proposed cut at each reached price. Refusal retains the
reached oracle fee. Successful histories meet the priced-cut contract. -/
namespace DirectedFlowCutGap.RationalCheckedCorridorOracle

open scoped BigOperators NNReal NNRat
open RationalWeakFamily (History factorRounds factorRate penalizedCosts run runEdgeWithFactor)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge checkDemandCut)
open RationalTunableEdgeFamily (processed)
open RationalQuadraticCorridorGuard (corridorAdjacency clippedGuard)
open ExactFlowCutGap (efg)
open NNRatStoredBounds (Bounded)
open RationalClippedQueryWidths (queryWidth query_bounded queryWidth_mono)

def validate {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    (Edge n → ℚ≥0) → Finset (Edge n) → Bool :=
  let demanded := demands A w
  fun c X => checkDemandCut A demanded X &&
    decide ((∑ e ∈ X,c e) ≤ (factor : ℚ≥0)*∑ e,c e*originalWeight A w e)

theorem validate_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (c : Edge n → ℚ≥0) (X : Finset (Edge n)) :
    validate A w factor c X = true ↔
      Good A w X ∧ (∑ e ∈ X,c e) ≤ (factor : ℚ≥0)*∑ e,c e*originalWeight A w e := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,RationalExactEdgeOracle.checkDemandCut_original_iff]

private def loop {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) (check : (E → ℚ≥0) → Finset E → Bool) :
    ℕ → Option (History E) × ℕ
  | 0 => (some ⟨fun _ => 1,[]⟩,0)
  | t+1 =>
    let previous := loop w factor rate oracle check t
    match previous.1 with
    | none => (none,previous.2)
    | some history =>
      let next := oracle history.costs
      let fee := previous.2+next.2
      if check history.costs next.1 then
        let costs := fun e => history.costs e*(if e ∈ next.1 then 1+rate/(w e*factor) else 1)
        (some ⟨costs,next.1::history.cuts⟩,fee)
      else (none,fee)

private def selectTotal {E : Type} (oracle : (E → ℚ≥0) → Finset E × ℕ)
    (check : (E → ℚ≥0) → Finset E → Bool) (fallback : (E → ℚ≥0) → Finset E)
    (c : E → ℚ≥0) : Finset E :=
  let chosen := (oracle c).1
  if check c chosen then chosen else fallback c

private theorem loop_value {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) (check : (E → ℚ≥0) → Finset E → Bool)
    (fallback : (E → ℚ≥0) → Finset E) (t : ℕ) {history : History E}
    (returned : (loop w factor rate oracle check t).1 = some history) :
    history = run w factor rate (selectTotal oracle check fallback) t := by
  induction t generalizing history with
  | zero =>
    exact (Option.some.inj returned).symm
  | succ t ih =>
    simp only [loop] at returned
    cases previous : (loop w factor rate oracle check t).1 with
    | none => simp [previous] at returned
    | some prior =>
      simp only [previous] at returned
      have same := ih previous
      by_cases allowed : check prior.costs (oracle prior.costs).1 = true
      · rw [ite_eq_left allowed] at returned
        have found := (Option.some.inj returned).symm
        rw [found]
        simp only [run,← same,selectTotal,allowed,ite_true]
      · rw [ite_eq_right allowed] at returned
        cases returned

private theorem loop_paid {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) (check : (E → ℚ≥0) → Finset E → Bool)
    {cap : ℕ} (paid : ∀ c, (oracle c).2 ≤ cap) (t : ℕ) :
    (loop w factor rate oracle check t).2 ≤ t*cap := by
  induction t with
  | zero => simp [loop]
  | succ t ih =>
    rw [Nat.succ_mul]
    simp only [loop]
    cases (loop w factor rate oracle check t).1 with
    | none =>
      exact ih.trans (Nat.le_add_right _ _)
    | some prior =>
      dsimp only
      by_cases allowed : check prior.costs (oracle prior.costs).1 = true
      · rw [ite_eq_left allowed]
        exact Nat.add_le_add ih (paid prior.costs)
      · rw [ite_eq_right allowed]
        exact Nat.add_le_add ih (paid prior.costs)

private theorem loop_paid_reached {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) (check : (E → ℚ≥0) → Finset E → Bool)
    {cap : ℕ} (t : ℕ)
    (paid : ∀ i < t, ∀ out, (loop w factor rate oracle check i).1 = some out → (oracle out.costs).2 ≤ cap) :
    (loop w factor rate oracle check t).2 ≤ t*cap := by
  induction t with
  | zero => simp [loop]
  | succ t ih =>
    have priorPaid := ih (fun i small out run => paid i (small.trans t.lt_succ_self) out run)
    rw [Nat.succ_mul]
    simp only [loop]
    cases previous : (loop w factor rate oracle check t).1 with
    | none =>
      exact priorPaid.trans (Nat.le_add_right _ _)
    | some prior =>
      have next := paid t t.lt_succ_self prior previous
      dsimp only
      by_cases allowed : check prior.costs (oracle prior.costs).1 = true
      · rw [ite_eq_left allowed]
        exact Nat.add_le_add priorPaid next
      · rw [ite_eq_right allowed]
        exact Nat.add_le_add priorPaid next

private def history {n : ℕ} (A : Adjacency n) (w : Weights n) (N : ℕ) (W : ℚ≥0)
    (factor : ℕ) (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) : Option (History (Edge n)) × ℕ :=
  let a := originalWeight A w
  let price := penalizedCosts a (factor : ℚ≥0)
  let check := validate A w factor
  loop (fun e => max ((N : ℚ≥0)⁻¹) (a e)) factor (factorRate N factor)
    (oracle ∘ price) (fun c => check (price c)) (factorRounds N W factor)

private theorem loop_valid {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) (check : (E → ℚ≥0) → Finset E → Bool)
    (P : Finset E → Prop) (sound : ∀ c X, check c X = true → P X) (t : ℕ)
    {out : History E} (ok : (loop w factor rate oracle check t).1 = some out) :
    ∀ X ∈ out.cuts, P X := by
  induction t generalizing out with
  | zero =>
    have same := (Option.some.inj ok).symm
    simp [same]
  | succ t ih =>
    simp only [loop] at ok
    cases prior : (loop w factor rate oracle check t).1 with
    | none => simp [prior] at ok
    | some seen =>
      simp only [prior] at ok
      split at ok
      · rename_i accepted
        have same := (Option.some.inj ok).symm
        rw [same]
        exact List.forall_mem_cons.mpr ⟨sound _ _ accepted,ih prior⟩
      · cases ok

private theorem loop_complete {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) (check : (E → ℚ≥0) → Finset E → Bool)
    (passes : ∀ c, check c (oracle c).1 = true) (t : ℕ) :
    ∃ out, (loop w factor rate oracle check t).1 = some out := by
  induction t with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨out,prior⟩ := ih
    simp only [loop,prior,passes,ite_true]
    exact ⟨_,rfl⟩

/-- Reached price checks suffice. For the count argument we assign the
empty cut to every refused query. Validity is proved only for returned cuts. -/
private theorem history_trace {n : ℕ} (A : Adjacency n) (w : Weights n) (N : ℕ) (W : ℚ≥0)
    (factor : ℕ) (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) {out : History (Edge n)}
    (h : (history A w N W factor oracle).1 = some out) :
    out = runEdgeWithFactor N W factor (originalWeight A w)
      (selectTotal oracle (validate A w factor) (fun _ => ∅)) ∧
    ∀ X ∈ out.cuts, Good A w X := by
  let price := penalizedCosts (originalWeight A w) factor
  let effective := fun e => max ((N : ℚ≥0)⁻¹) (originalWeight A w e)
  let check := fun c => validate A w factor (price c)
  exact ⟨loop_value effective factor (factorRate N factor) (oracle ∘ price) check
    (fun _ => ∅) (factorRounds N W factor) h,
    loop_valid effective factor (factorRate N factor) (oracle ∘ price) check (Good A w)
      (fun c X ok => ((validate_iff A w factor (price c) X).mp ok).1) _ h⟩

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) : Option (List (Finset (Edge n))) × ℕ :=
  let B := corridorAdjacency A w a
  let k := a*multiplier
  let reached := history B (processed k w) (n*k) (originalTotal B w) (5*a) oracle
  (reached.1.map (fun h => h.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a)),reached.2)

/-- Share the candidate, fee and Boolean decision of a measured proposal. -/
private def loopWithValidation {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (next : (E → ℚ≥0) → (Finset E × ℕ) × Bool) : ℕ → Option (History E) × ℕ
  | 0 => (some ⟨fun _ => 1,[]⟩,0)
  | t+1 =>
    let previous := loopWithValidation w factor rate next t
    match previous.1 with
    | none => (none,previous.2)
    | some prior =>
      let checked := next prior.costs
      let fee := previous.2+checked.1.2
      if checked.2 then
        let costs := fun e => prior.costs e*(if e ∈ checked.1.1 then 1+rate/(w e*factor) else 1)
        (some ⟨costs,checked.1.1::prior.cuts⟩,fee)
      else (none,fee)

private theorem loopWithValidation_eq {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (next : (E → ℚ≥0) → (Finset E × ℕ) × Bool) (oracle : (E → ℚ≥0) → Finset E × ℕ)
    (check : (E → ℚ≥0) → Finset E → Bool)
    (data : ∀ c, (next c).1 = oracle c)
    (same : ∀ c, (next c).2 = check c (oracle c).1) (t : ℕ) :
    loopWithValidation w factor rate next t = loop w factor rate oracle check t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [loopWithValidation,loop,ih,same,data]

def cutsWithValidation {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (next : (Edge n → ℚ≥0) → (Finset (Edge n) × ℕ) × Bool) :
    Option (List (Finset (Edge n))) × ℕ :=
  let B := corridorAdjacency A w a
  let k := a*multiplier
  let weight := originalWeight B (processed k w)
  let b := 5*a
  let N := n*k
  let price := penalizedCosts weight b
  let reached := loopWithValidation (fun e => max ((N : ℚ≥0)⁻¹) (weight e)) b (factorRate N b)
    (next ∘ price) (factorRounds N (originalTotal B w) b)
  (reached.1.map (fun h => h.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a)),reached.2)

theorem cutsWithValidation_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (next : (Edge n → ℚ≥0) → (Finset (Edge n) × ℕ) × Bool)
    (same : ∀ c, (next c).2 = validate (corridorAdjacency A w a)
      (processed (a*multiplier) w) (5*a) c (next c).1.1) :
    cutsWithValidation A w a multiplier next = cuts A w a multiplier (fun c => (next c).1) := by
  let B := corridorAdjacency A w a
  let k := a*multiplier
  let q := processed k w
  let weight := originalWeight B q
  let b := 5*a
  let N := n*k
  let price := penalizedCosts weight b
  have exact := loopWithValidation_eq (fun e => max ((N : ℚ≥0)⁻¹) (weight e)) b (factorRate N b)
    (next ∘ price) ((fun c => (next c).1) ∘ price) (fun c => validate B q b (price c))
    (fun _ => rfl) (fun c => same (price c)) (factorRounds N (originalTotal B w) b)
  exact congrArg (fun reached : Option (History (Edge n)) × ℕ =>
    (reached.1.map (fun h => h.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a)),reached.2)) exact

theorem cuts_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) {cap : ℕ} (paid : ∀ c, (oracle c).2 ≤ cap) :
    (cuts A w a multiplier oracle).2 ≤ factorRounds (n*(a*multiplier))
      (originalTotal (corridorAdjacency A w a) w) (5*a)*cap :=
  loop_paid _ _ _ _ _ (fun _ => paid _) _

theorem cuts_paid_for_width {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) {cap stored : ℕ}
    (fits : ∀ e, Bounded (originalWeight (corridorAdjacency A w a) (processed (a*multiplier) w) e) stored)
    (paid : ∀ c, (∀ e, Bounded (c e) (queryWidth (n*n) (n*(a*multiplier)) (5*a) stored
      (factorRounds (n*(a*multiplier)) (originalTotal (corridorAdjacency A w a) w) (5*a)))) →
        (oracle c).2 ≤ cap) :
    (cuts A w a multiplier oracle).2 ≤ factorRounds (n*(a*multiplier))
      (originalTotal (corridorAdjacency A w a) w) (5*a)*cap := by
  let B := corridorAdjacency A w a
  let q := processed (a*multiplier) w
  let N := n*(a*multiplier)
  let b := 5*a
  let weight := originalWeight B q
  let price := penalizedCosts weight b
  let effective := fun e => max ((N : ℚ≥0)⁻¹) (weight e)
  let check := validate B q b
  let total := selectTotal oracle check (fun _ => ∅)
  let T := factorRounds N (originalTotal B w) b
  change (loop effective b (factorRate N b) (oracle ∘ price) (fun c => check (price c)) T).2 ≤ T*cap
  apply loop_paid_reached
  intro i less out reached
  have same : out = run effective b (factorRate N b) (total ∘ price) i :=
    loop_value _ _ _ _ _ (fun _ => ∅) i reached
  change (oracle (price out.costs)).2 ≤ cap
  apply paid
  intro e
  have digits := query_bounded N b stored i weight fits total e
  rw [show Fintype.card (Edge n) = n*n by simp [Edge]] at digits
  rw [same]
  exact NNRatStoredBounds.mono digits (queryWidth_mono less.le)

/-- Soundness uses just parameter ranges and successful execution. -/
theorem cuts_sound_of_success {n a multiplier : ℕ} (vertices : 0 < n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (aPos : 0 < a) (bounded : a ≤ n)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) {L : List (Finset (Edge n))}
    (returned : (cuts A w a multiplier oracle).1 = some L) :
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  let B := corridorAdjacency A w a
  let k := a*multiplier
  let q := processed k w
  let b := 5*a
  let total := selectTotal oracle (validate B q b) (fun _ => ∅)
  have precision : 0 < k := Nat.mul_pos aPos positive
  have priced (c : Edge n → ℚ≥0) :
      (∑ e ∈ total c,c e) ≤ (b : ℚ≥0)*∑ e,c e*originalWeight B q e := by
    by_cases accepted : validate B q b c (oracle c).1 = true
    · simp only [total,selectTotal,accepted,ite_true]
      exact ((validate_iff B q b c _).mp accepted).2
    · simp only [total,selectTotal,ite_eq_right accepted,Finset.sum_empty]
      exact zero_le
  obtain ⟨out,ran,value⟩ := Option.map_eq_some_iff.mp returned
  obtain ⟨same,valid⟩ := history_trace B q (n*k) (originalTotal B w) b oracle ran
  obtain ⟨length,marginal⟩ := RationalTunableEdgeFamily.factorTunedFamilyUsing_marginal
    vertices precision (by dsimp only [b]; omega : 0 < b) B w total priced
  change out = RationalTunableEdgeFamily.factorTunedFamilyUsing k B w b total at same
  rw [← same] at length marginal
  rw [← value]
  exact RationalQuadraticCorridorFamily.cuts_spec_of_trace (multiplier := multiplier)
    A w aPos bounded out.cuts length (fun X mem =>
      RationalTunableEdgeFamily.good_original vertices precision B w (valid X mem)) marginal

/-- Completeness uses the separate all-price contract. -/
theorem cuts_complete {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ)
    (passes : ∀ c, validate (corridorAdjacency A w a) (processed (a*multiplier) w)
      (5*a) c (oracle c).1 = true) :
    ∃ L, (cuts A w a multiplier oracle).1 = some L := by
  let B := corridorAdjacency A w a
  let k := a*multiplier
  let q := processed k w
  let weight := originalWeight B q
  let b := 5*a
  let price := penalizedCosts weight b
  let effective := fun e => max (((n*k : ℕ) : ℚ≥0)⁻¹) (weight e)
  obtain ⟨out,ran⟩ := loop_complete effective b (factorRate (n*k) b) (oracle ∘ price)
    (fun c => validate B q b (price c)) (fun c => passes (price c))
    (factorRounds (n*k) (originalTotal B w) b)
  exact ⟨_,congrArg (Option.map (fun h : History (Edge n) =>
    h.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a))) ran⟩

theorem cuts_sound {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (upper : efg n (totalEdgeWeight (graph A) (weights w)) ≤ a) (bounded : a ≤ n)
    (accepted : clippedGuard A w a multiplier = true)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) {L : List (Finset (Edge n))}
    (returned : (cuts A w a multiplier oracle).1 = some L) :
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  -- Preserve the certified entry point for existing callers.
  let _ := accepted
  have aPos : 0 < a := by
    have enough : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
      rw [← RationalTunableEdgeFamily.originalTotal_value]
      exact_mod_cast unit
    exact (ExactFlowCutGap.efg_pos_of_big_budget vertices enough).trans_le upper
  exact cuts_sound_of_success (by omega) positive A w aPos bounded oracle returned

end DirectedFlowCutGap.RationalCheckedCorridorOracle
