import DirectedFlowCutGap.RationalExactEdgeOracle
import DirectedFlowCutGap.ShortUniformMarginal

/-! Exhaustively minimize the worst original-weight marginal ratio on the
short family search space. The executable never evaluates the universal factor. -/
namespace DirectedFlowCutGap.RationalShortUniformSearch

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands demands_iff weights)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge arcSet arcSet_value candidates mem_candidates)
open ShortUniformMarginal (positiveNonloopArcs edge_uniform_at_original_positive_nonloop_count)

def eligible {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  (arcSet A).filter fun e => e.1 ≠ e.2 ∧ 0 < originalWeight A w e

theorem eligible_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    eligible A w = positiveNonloopArcs (graph A) (weights w) := by
  classical
  ext e
  rw [eligible,positiveNonloopArcs,arcSet_value]
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro actual
  have original := originalWeight_eq A w e
  rw [actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual)] at original
  rw [← original,NNRat.cast_pos]

private def inventory {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  candidates A (demands A w) (Finset.univ \ eligible A w)

private theorem mem_inventory {n : Nat} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) :
    X ∈ inventory A w ↔ Good A w X ∧ X ⊆ eligible A w := by
  rw [inventory,mem_candidates,Good]
  simp only [and_assoc]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rfl

private def ofLength {C : Type} (choices : List C) : Nat → List (List C)
  | 0 => [[]]
  | k+1 => choices.flatMap fun x => (ofLength choices k).map (List.cons x)

private theorem mem_ofLength {C : Type} (choices : List C) (k : Nat) (L : List C) :
    L ∈ ofLength choices k ↔ L.length = k ∧ ∀ x ∈ L, x ∈ choices := by
  induction k generalizing L with
  | zero => cases L <;> simp [ofLength]
  | succ k ih =>
    cases L with
    | nil => simp [ofLength]
    | cons y ys =>
      simp only [ofLength,List.mem_flatMap,List.mem_map,List.cons.injEq,
        ih,List.length_cons,Nat.add_right_cancel_iff,List.forall_mem_cons]
      constructor
      · rintro ⟨x,hx,L,⟨len,subset⟩,rfl,rfl⟩
        exact ⟨len,hx,subset⟩
      · rintro ⟨len,here,rest⟩
        exact ⟨y,here,ys,⟨len,rest⟩,rfl,rfl⟩

private theorem length_ofLength {C : Type} (choices : List C) (k : Nat) :
    (ofLength choices k).length = choices.length^k := by
  induction k with
  | zero => simp [ofLength]
  | succ k ih => simp [ofLength,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

private def inventoryFamilies {C : Type} (choices : List C) (cap : Nat) : List (List C) :=
  (List.range cap).flatMap fun i => ofLength choices (i+1)

private theorem mem_inventoryFamilies {C : Type} (choices : List C) (cap : Nat) (L : List C) :
    L ∈ inventoryFamilies choices cap ↔ 0 < L.length ∧ L.length ≤ cap ∧ ∀ x ∈ L, x ∈ choices := by
  simp only [inventoryFamilies,List.mem_flatMap,List.mem_range,mem_ofLength]
  constructor
  · rintro ⟨i,fit,len,all⟩
    exact ⟨by omega,by omega,all⟩
  · rintro ⟨nonempty,bound,all⟩
    exact ⟨L.length-1,by omega,by omega,all⟩

private def familiesWithin {n : Nat} (A : Adjacency n) (w : Weights n)
    (cap : Nat) : List (List (Finset (Edge n))) :=
  inventoryFamilies (inventory A w) cap

private def families {n : Nat} (A : Adjacency n) (w : Weights n) : List (List (Finset (Edge n))) :=
  familiesWithin A w ((eligible A w).card+1)

private theorem mem_familiesWithin {n : Nat} (A : Adjacency n) (w : Weights n)
    (cap : Nat) (L : List (Finset (Edge n))) :
    L ∈ familiesWithin A w cap ↔ 0 < L.length ∧ L.length ≤ cap ∧
      ∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w := by
  simp only [familiesWithin,mem_inventoryFamilies,mem_inventory]

private theorem mem_families {n : Nat} (A : Adjacency n) (w : Weights n) (L : List (Finset (Edge n))) :
    L ∈ families A w ↔ 0 < L.length ∧ L.length ≤ (eligible A w).card+1 ∧
      ∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w :=
  mem_familiesWithin A w _ L

def familyCount {n : Nat} (A : Adjacency n) (w : Weights n) : Nat := (families A w).length

def inventoryFamilyCount {C : Type} (choices : List C) (cap : Nat) : Nat :=
  (inventoryFamilies choices cap).length

theorem inventoryFamilyCount_le {C : Type} {choices : List C} {q : Nat}
    (bound : choices.length ≤ q) (positive : 0 < q) (cap : Nat) :
    inventoryFamilyCount choices cap ≤ cap*q^cap := by
  have each (i : Nat) (member : i ∈ List.range cap) : (ofLength choices (i+1)).length ≤ q^cap := by
    rw [length_ofLength]
    exact (Nat.pow_le_pow_left bound _).trans
      (Nat.pow_le_pow_right positive (Nat.succ_le_iff.mpr (List.mem_range.mp member)))
  have added := List.sum_le_length_nsmul
    (l := (List.range cap).map (fun i => (ofLength choices (i+1)).length))
    (n := q^cap) (by
      intro j member
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
      exact each i hi)
  simpa only [inventoryFamilyCount,inventoryFamilies,List.length_flatMap,List.length_map,
    List.length_range,Nat.nsmul_eq_mul] using added

theorem familyCount_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    familyCount A w ≤ ((eligible A w).card+1)*(2^(n*n))^((eligible A w).card+1) :=
  inventoryFamilyCount_le (RationalExactEdgeOracle.candidates_length_le ..) (by positivity) _

private def frequency {n : Nat} (L : List (Finset (Edge n))) (e : Edge n) : ℚ≥0 :=
  (L.countP (fun X => decide (e ∈ X)) : ℚ≥0)/(L.length : ℚ≥0)

def loss {n : Nat} (A : Adjacency n) (w : Weights n) (L : List (Finset (Edge n))) : ℚ≥0 :=
  (eligible A w).sup fun e => frequency L e / originalWeight A w e

def searchInventoryWithin {n : Nat} (A : Adjacency n) (w : Weights n)
    (choices : List (Finset (Edge n))) (cap : Nat) : Option (List (Finset (Edge n))) :=
  (inventoryFamilies choices cap).minOn? (loss A w)

def searchWithin {n : Nat} (A : Adjacency n) (w : Weights n) (cap : Nat) : Option (List (Finset (Edge n))) :=
  (familiesWithin A w cap).minOn? (loss A w)

def search {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  searchWithin A w ((eligible A w).card+1)

theorem search_minimum {n : Nat} (A : Adjacency n) (w : Weights n) {L R : List (Finset (Edge n))}
    (found : search A w = some L) (positive : 0 < R.length) (short : R.length ≤ (eligible A w).card+1)
    (good : ∀ X ∈ R, Good A w X ∧ X ⊆ eligible A w) : loss A w L ≤ loss A w R := by
  have present := (mem_families A w R).mpr ⟨positive,short,good⟩
  rw [← List.minOn_eq_of_minOn?_eq_some (show (families A w).minOn? (loss A w) = some L from found)]
  exact List.apply_minOn_le_of_mem present

private theorem weight_at_eligible {n : Nat} (A : Adjacency n) (w : Weights n) {e : Edge n}
    (member : e ∈ eligible A w) :
    0 < originalWeight A w e ∧ (originalWeight A w e : ℝ) = (weights w e : ℝ) := by
  obtain ⟨actual,_,positive⟩ := Finset.mem_filter.mp member
  have adjacent := (mem_graphEdges _ _).mp (arcSet_value A ▸ actual)
  have exactWeight := (originalWeight_eq A w e).trans (actualEdgeWeight_of_adj _ _ adjacent)
  exact ⟨positive,congrArg (fun r : ℝ≥0 => (r : ℝ)) exactWeight⟩

theorem loss_eq_of_counts {n : Nat} (A : Adjacency n) (w : Weights n)
    {L R : List (Finset (Edge n))} (length : L.length = R.length)
    (same : ∀ e ∈ eligible A w, L.countP (fun X => decide (e ∈ X)) = R.countP (fun X => decide (e ∈ X))) :
    loss A w L = loss A w R := by
  unfold loss
  apply Finset.sup_congr rfl
  intro e member
  simp only [frequency,length,same e member]

theorem loss_le_of_marginals {n a : Nat} (A : Adjacency n) (w : Weights n) (R : List (Finset (Edge n)))
    (marginal : ∀ e ∈ eligible A w,
      (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ) ≤ 2*(a : ℝ)*(weights w e : ℝ)) :
    loss A w R ≤ 2*(a : ℚ≥0) := by
  apply Finset.sup_le
  intro e member
  obtain ⟨paid,exactWeight⟩ := weight_at_eligible A w member
  apply (div_le_iff₀ paid).mpr
  apply (NNRat.cast_le (K := ℝ)).mp
  simpa only [frequency,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_ofNat,exactWeight]
    using marginal e member

theorem marginal_of_loss_le {n a : Nat} (A : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (valid : ∀ X ∈ L, X ⊆ eligible A w) (bounded : loss A w L ≤ 2*(a : ℚ≥0)) (e : Edge n) :
    (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 2*(a : ℝ)*(originalWeight A w e : ℝ) := by
  by_cases member : e ∈ eligible A w
  · have paid := (weight_at_eligible A w member).1
    have weight := (div_le_iff₀ paid).mp ((Finset.le_sup (f := fun e => frequency L e / originalWeight A w e)
      member).trans bounded)
    simpa only [frequency,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_ofNat] using
      (NNRat.cast_le (K := ℝ)).mpr weight
  · have zero : L.countP (fun X => decide (e ∈ X)) = 0 := List.countP_eq_zero.mpr
      (fun X occurs picked => member (valid X occurs (of_decide_eq_true picked)))
    rw [zero,Nat.cast_zero,zero_div]
    positivity

private theorem minimum_of_witness {n a : Nat} (A : Adjacency n) (w : Weights n)
    (space : List (List (Finset (Edge n)))) {R : List (Finset (Edge n))}
    (witness : R ∈ space) (valid : ∀ L ∈ space, ∀ X ∈ L, X ⊆ eligible A w)
    (marginal : ∀ e ∈ eligible A w,
      (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ) ≤ 2*(a : ℝ)*(weights w e : ℝ)) :
    ∃ L, space.minOn? (loss A w) = some L ∧ L ∈ space ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(a : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,found⟩ := Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem (f := loss A w) witness)
  have selected : L ∈ space := List.minOn?_mem found
  have score : loss A w L ≤ loss A w R := by
    rw [← List.minOn_eq_of_minOn?_eq_some found]
    exact List.apply_minOn_le_of_mem witness
  exact ⟨L,found,selected,marginal_of_loss_le A w (valid L selected) (score.trans (loss_le_of_marginals A w R marginal))⟩

theorem searchInventoryWithin_of_witness {n cap a : Nat} (A : Adjacency n) (w : Weights n)
    (choices R : List (Finset (Edge n))) (nonempty : 0 < R.length) (short : R.length ≤ cap)
    (good : ∀ X ∈ choices, Good A w X ∧ X ⊆ eligible A w) (present : ∀ X ∈ R, X ∈ choices)
    (marginal : ∀ e ∈ eligible A w,
      (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ) ≤ 2*(a : ℝ)*(weights w e : ℝ)) :
    ∃ L, searchInventoryWithin A w choices cap = some L ∧ 0 < L.length ∧ L.length ≤ cap ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(a : ℝ)*(originalWeight A w e : ℝ) := by
  have witness := (mem_inventoryFamilies choices cap R).mpr ⟨nonempty,short,present⟩
  have valid : ∀ L ∈ inventoryFamilies choices cap, ∀ X ∈ L, X ⊆ eligible A w := by
    intro L member X inL
    exact (good X (((mem_inventoryFamilies choices cap L).mp member).2.2 X inL)).2
  obtain ⟨L,found,selected,law⟩ := minimum_of_witness A w _ witness valid marginal
  obtain ⟨positive,bound,all⟩ := (mem_inventoryFamilies choices cap L).mp selected
  exact ⟨L,found,positive,bound,fun X member => good X (all X member),law⟩

/-- A fixed-length inventory can be optimized independently before
alignment with other blocks. -/
def searchInventoryAtLength {n : Nat} (A : Adjacency n) (w : Weights n)
    (choices : List (Finset (Edge n))) (T : Nat) : Option (List (Finset (Edge n))) :=
  (ofLength choices T).minOn? (loss A w)

def orderedInventoryCount {C : Type} (choices : List C) (T : Nat) : Nat := (ofLength choices T).length

theorem orderedInventoryCount_eq {C : Type} (choices : List C) (T : Nat) :
    orderedInventoryCount choices T = choices.length^T := length_ofLength choices T

theorem searchInventoryAtLength_of_witness {n T a : Nat} (A : Adjacency n) (w : Weights n)
    (choices R : List (Finset (Edge n))) (length : R.length = T)
    (eligibleChoices : ∀ X ∈ choices, X ⊆ eligible A w) (present : ∀ X ∈ R, X ∈ choices)
    (marginal : ∀ e ∈ eligible A w,
      (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ) ≤ 2*(a : ℝ)*(weights w e : ℝ)) :
    ∃ L, searchInventoryAtLength A w choices T = some L ∧ L.length = T ∧
      (∀ X ∈ L, X ∈ choices) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(a : ℝ)*(originalWeight A w e : ℝ) := by
  have witness := (mem_ofLength choices T R).mpr ⟨length,present⟩
  have valid : ∀ L ∈ ofLength choices T, ∀ X ∈ L, X ⊆ eligible A w := by
    intro L member X inL
    exact eligibleChoices X (((mem_ofLength choices T L).mp member).2 X inL)
  obtain ⟨L,found,selected,law⟩ := minimum_of_witness A w _ witness valid marginal
  obtain ⟨same,all⟩ := (mem_ofLength choices T L).mp selected
  exact ⟨L,found,same,all,fun e => by simpa only [same] using law e⟩

theorem searchWithin_of_witness {n cap a : Nat} (A : Adjacency n) (w : Weights n)
    (R : List (Finset (Edge n))) (nonempty : 0 < R.length) (short : R.length ≤ cap)
    (good : ∀ X ∈ R, Good A w X ∧ X ⊆ eligible A w)
    (marginal : ∀ e ∈ eligible A w,
      (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ) ≤ 2*(a : ℝ)*(weights w e : ℝ)) :
    ∃ L, searchWithin A w cap = some L ∧ 0 < L.length ∧ L.length ≤ cap ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(a : ℝ)*(originalWeight A w e : ℝ) :=
  searchInventoryWithin_of_witness A w (inventory A w) R nonempty short
    (fun X member => (mem_inventory A w X).mp member)
    (fun X member => (mem_inventory A w X).mpr (good X member)) marginal

private theorem witness_exists {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L ∈ families A w, loss A w L ≤ 2*(α : ℚ≥0) := by
  let α := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
  let S := eligible A w
  obtain ⟨R,positive,short,good,marginal⟩ := edge_uniform_at_original_positive_nonloop_count (graph A) (weights w)
  let L := R.map (· ∩ S)
  have Rweight (X : Finset (Edge n)) (member : X ∈ R) (e : Edge n) (picked : e ∈ X) :
      0 < weights w e := by
    have count : 0 < R.countP (fun X => decide (e ∈ X)) :=
      List.countP_pos_iff.mpr ⟨X,member,decide_eq_true picked⟩
    have freq := (div_pos (Nat.cast_pos.mpr count) (Nat.cast_pos.mpr positive)).trans_le (marginal e)
    by_contra! zero
    rw [le_antisymm zero bot_le,NNReal.coe_zero,mul_zero] at freq
    exact (lt_irrefl _ freq)
  have valid (X : Finset (Edge n)) (member : X ∈ L) : Good A w X ∧ X ⊆ S := by
    obtain ⟨Y,origin,rfl⟩ := List.mem_map.mp member
    obtain ⟨actual,hits⟩ := good Y origin
    refine ⟨⟨(Finset.inter_subset_left).trans actual,?_⟩,Finset.inter_subset_right⟩
    intro s t requested path
    obtain ⟨e,walk,removed⟩ := hits s t ((demands_iff A w (s,t)).mp requested) path
    have kept : e ∈ S := by
      rw [show S = positiveNonloopArcs (graph A) (weights w) from eligible_value A w]
      exact Finset.mem_filter.mpr ⟨actual removed,path.edge_ne walk,Rweight Y origin e removed⟩
    exact ⟨e,walk,Finset.mem_inter.mpr ⟨removed,kept⟩⟩
  have len : L.length = R.length := List.length_map ..
  have within : L.length ≤ S.card+1 := by simpa only [len,S,eligible_value] using short
  refine ⟨L,(mem_families A w L).mpr ⟨len.symm ▸ positive,within,valid⟩,?_⟩
  apply Finset.sup_le
  intro e actual
  obtain ⟨paid,exactWeight⟩ := weight_at_eligible A w actual
  apply (div_le_iff₀ paid).mpr
  apply (NNRat.cast_le (K := ℝ)).mp
  have counts : L.countP (fun X => decide (e ∈ X)) ≤ R.countP (fun X => decide (e ∈ X)) := by
    simp only [L,List.countP_map,Function.comp_def]
    exact List.countP_mono_left (fun X _ yes => decide_eq_true (Finset.mem_inter.mp (of_decide_eq_true yes)).1)
  have limit := (div_le_div_of_nonneg_right (Nat.cast_le.mpr counts) (Nat.cast_nonneg R.length)).trans (marginal e)
  simpa only [frequency,len,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_ofNat,exactWeight,α]
    using limit

theorem search_exists {n : Nat} (A : Adjacency n) (w : Weights n) :
    ∃ L, search A w = some L := by
  obtain ⟨L,member,_⟩ := witness_exists A w
  exact Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem member)

theorem search_spec {n : Nat} (A : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (found : search A w = some L) :
    let α := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    0 < L.length ∧ L.length ≤ (eligible A w).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨positive,short,good⟩ := (mem_families A w L).mp (List.minOn?_mem found)
  obtain ⟨R,member,within⟩ := witness_exists A w
  obtain ⟨nonempty,bound,valid⟩ := (mem_families A w R).mp member
  have lossBound : loss A w L ≤ 2*(α : ℚ≥0) := (search_minimum A w found nonempty bound valid).trans within
  refine ⟨positive,short,good,fun e => ?_⟩
  by_cases actual : e ∈ eligible A w
  · have paid := (weight_at_eligible A w actual).1
    have score := (div_le_iff₀ paid).mp ((Finset.le_sup (f := fun e => frequency L e / originalWeight A w e)
      actual).trans lossBound)
    have realScore := (NNRat.cast_le (K := ℝ)).mpr score
    simpa only [frequency,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_ofNat,α] using realScore
  · have zero : L.countP (fun X => decide (e ∈ X)) = 0 := List.countP_eq_zero.mpr
      (fun X member picked => actual ((good X member).2 (of_decide_eq_true picked)))
    rw [zero,Nat.cast_zero,zero_div]
    positivity

end DirectedFlowCutGap.RationalShortUniformSearch
