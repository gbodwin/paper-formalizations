import DirectedFlowCutGap.UniformCycleEdgeFactor

/-! A directed cycle with arc length 1/d admits rotated cuts made by
taking every d-th arc, with a final gap at most d at the wraparound. -/
namespace DirectedFlowCutGap.PeriodicCycleEdgeFactor

open scoped NNReal ENNReal BigOperators
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle vertex_eq ofNat_succ)

private abbrev Edge (n : ℕ) := Fin n × Fin n

noncomputable def weights (n d : ℕ) (_ : Edge n) : ℝ≥0 := (d : ℝ≥0)⁻¹

def spacedCut {n : ℕ} [NeZero n] (d : ℕ) (origin : Fin n) : Finset (Edge n) :=
  (Finset.univ.filter fun s : Fin n => (s-origin).val % d = 0).map (indexedArc n)

theorem spaced_actual {n : ℕ} [NeZero n] (d : ℕ) (origin : Fin n) :
    spacedCut d origin ⊆ graphEdges (cycle n) := by
  rw [spacedCut,graphEdges_cycle]
  exact Finset.map_subset_map.mpr (Finset.filter_subset ..)

private theorem mem_spaced_arc {n : ℕ} [NeZero n] (d : ℕ) (origin s : Fin n) :
    arc s ∈ spacedCut d origin ↔ (s-origin).val % d = 0 := by
  change indexedArc n s ∈ _ ↔ _
  rw [spacedCut,Finset.mem_map' (indexedArc n)]
  simp

private theorem find_multiple {n d : ℕ} (positive : 0 < d) {x : ℕ} (range : x < n) :
    ∃ j < d, ((x+j)%n)%d = 0 := by
  let r := x%d
  have r_lt : r < d := Nat.mod_lt _ positive
  by_cases zero : r = 0
  · exact ⟨0,positive,by simpa [Nat.mod_eq_of_lt range,r] using zero⟩
  · let j := d-r
    have short : j < d := by dsimp only [j]; omega
    by_cases inside : x+j < n
    · refine ⟨j,short,?_⟩
      rw [Nat.mod_eq_of_lt inside,Nat.add_mod,Nat.mod_eq_of_lt short]
      change (r+(d-r))%d = 0
      rw [Nat.add_sub_of_le r_lt.le,Nat.mod_self]
    · refine ⟨n-x,by omega,?_⟩
      rw [Nat.add_sub_of_le range.le,Nat.mod_self,Nat.zero_mod]

private theorem shifted_val {n : ℕ} [NeZero n] (s origin : Fin n) (i : ℕ) :
    ((s+Fin.ofNat n i)-origin).val = ((s-origin).val+i)%n := by
  rw [add_comm s _,add_sub_assoc,add_comm]
  simp only [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]

private theorem weight_path {n d : ℕ} [NeZero n] {s t : Fin n} (p : SimplePath (cycle n) s t) :
    p.edgeWeight (weights n d) = (p.edgeLength : ℝ≥0)*(d : ℝ≥0)⁻¹ := by
  simp only [SimplePath.edgeWeight,weights,Finset.sum_const,p.card_edges,nsmul_eq_mul]

private theorem length_bound {n d : ℕ} [NeZero n] (positive : 0 < d) {s t : Fin n}
    (demand : (s,t) ∈ edgeThresholdDemands (cycle n) (weights n d)) (p : SimplePath (cycle n) s t) :
    d ≤ p.edgeLength := by
  have long := (coe_le_edgeDistance_iff (cycle n) (weights n d) s t 1).mp demand p
  rw [weight_path,← div_eq_mul_inv] at long
  have at_least := (le_div_iff₀ (by exact_mod_cast positive : (0 : ℝ≥0) < d)).mp long
  rw [one_mul] at at_least
  exact_mod_cast at_least

private theorem path_edge_arc {n : ℕ} [NeZero n] {s t : Fin n} (p : SimplePath (cycle n) s t)
    (i : Fin p.edgeLength) : p.edgeAt i = arc (s+Fin.ofNat n i.val) := by
  have first := vertex_eq p i.val i.isLt.le
  have step := p.adjacent i
  change p.vertex i.succ = p.vertex i.castSucc+1 at step
  change (p.vertex i.castSucc,p.vertex i.succ) = _
  rw [step]
  exact congrArg arc first

theorem spaced_valid {n d : ℕ} [NeZero n] (positive : 0 < d) (origin : Fin n) :
    IsIntegralEdgeCut (cycle n) (spacedCut d origin) (edgeThresholdDemands (cycle n) (weights n d)) := by
  intro s t demand p
  obtain ⟨j,small,selected⟩ := find_multiple positive (s-origin).isLt
  let index : Fin p.edgeLength := ⟨j,small.trans_le (length_bound positive demand p)⟩
  refine ⟨p.edgeAt index,(p.mem_edges _).mpr ⟨index,rfl⟩,?_⟩
  rw [path_edge_arc,mem_spaced_arc,shifted_val]
  exact selected

private def phases (n d : ℕ) : Finset (Fin n) := Finset.univ.filter fun s => s.val % d = 0

theorem spaced_count {n : ℕ} [NeZero n] (d : ℕ) (s : Fin n) :
    (Finset.univ.filter fun i : Fin n => arc s ∈ spacedCut d i).card = (phases n d).card := by
  apply Finset.card_bij (fun origin _ => s-origin)
  · intro origin inside
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,mem_spaced_arc,phases] using inside
  · intro a _ b _ same
    simpa only [sub_sub_cancel] using congrArg (s-·) same
  · intro r inside
    refine ⟨s-r,?_,sub_sub_cancel s r⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,mem_spaced_arc,phases,sub_sub_cancel] using inside

def phaseCount (n d : ℕ) : ℕ := (n-1)/d+1

theorem phases_card {n d : ℕ} [NeZero n] (positive : 0 < d) : (phases n d).card = phaseCount n d := by
  rw [← Fintype.card_fin (phaseCount n d),← Finset.card_univ]
  let index (s : Fin n) : Fin (phaseCount n d) :=
    ⟨s.val / d,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt s.isLt))⟩
  apply Finset.card_bij (fun s _ => index s)
  · intro _ _
    exact Finset.mem_univ _
  · intro s hs t ht same
    have hs' : s.val%d=0 := (Finset.mem_filter.mp hs).2
    have ht' : t.val%d=0 := (Finset.mem_filter.mp ht).2
    have quotient : s.val/d = t.val/d := congrArg Fin.val same
    apply Fin.ext
    calc
      s.val = s.val%d + d*(s.val/d) := (Nat.mod_add_div ..).symm
      _ = t.val%d + d*(t.val/d) := by rw [hs',ht',quotient]
      _ = t.val := Nat.mod_add_div ..
  · intro i _
    have upper : i.val * d ≤ n-1 := (Nat.le_div_iff_mul_le positive).mp (Nat.le_of_lt_succ i.isLt)
    have npositive : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let s : Fin n := ⟨i.val*d, by omega⟩
    refine ⟨s,?_,?_⟩
    · simp [phases,s]
    · apply Fin.ext
      simp [index,s,Nat.mul_div_cancel _ positive]

private theorem weighted_cost {n d : ℕ} [NeZero n] (prices : Edge n → ℝ≥0) :
    weightedEdgeCost (cycle n) prices (weights n d) = (∑ s : Fin n, prices (arc s)) / d := by
  simp only [weightedEdgeCost,graphEdges_cycle,Finset.sum_map,weights,div_eq_mul_inv,Finset.sum_mul,indexedArc]
  rfl

theorem total_spaced_cost {n d : ℕ} [NeZero n] (positive : 0 < d) (prices : Edge n → ℝ≥0) :
    (∑ i : Fin n, edgeCutCost (cycle n) prices (spacedCut d i)) =
      (phaseCount n d : ℝ≥0) * (∑ s : Fin n, prices (arc s)) := by
  have cost (i : Fin n) : edgeCutCost (cycle n) prices (spacedCut d i) =
      ∑ s : Fin n, if arc s ∈ spacedCut d i then prices (arc s) else 0 := by
    rw [edgeCutCost_eq_sum_of_subset _ _ (spaced_actual d i),spacedCut,Finset.sum_map,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    change (if (s-i).val % d = 0 then prices (arc s) else 0) =
      (if arc s ∈ spacedCut d i then prices (arc s) else 0)
    simp only [mem_spaced_arc]
  simp only [cost]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter,Finset.sum_const,spaced_count,phases_card positive,nsmul_eq_mul]

theorem factor_of_phaseCount {n d k : ℕ} [NeZero n] (positive : 0 < d)
    (enough : phaseCount n d * d ≤ k * n) : HasEdgeRoundingFactor (cycle n) (weights n d) (k : ℝ) := by
  classical
  refine ⟨by positivity,fun prices => ?_⟩
  let total := ∑ s : Fin n, prices (arc s)
  let budget := (k : ℝ≥0)*weightedEdgeCost (cycle n) prices (weights n d)
  have cap : (phaseCount n d : ℝ≥0)*total ≤ (n : ℝ≥0)*budget := by
    have dPos : (0 : ℝ≥0) < d := by exact_mod_cast positive
    have compare : (phaseCount n d : ℝ≥0)*(d : ℝ≥0) ≤ (k : ℝ≥0)*(n : ℝ≥0) := by exact_mod_cast enough
    rw [show budget = (k : ℝ≥0)*(total/d) by dsimp only [budget]; rw [weighted_cost]]
    calc
      _ = ((phaseCount n d : ℝ≥0)*(d : ℝ≥0)*total)/d := by field_simp [dPos.ne']
      _ ≤ ((k : ℝ≥0)*(n : ℝ≥0)*total)/d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right compare bot_le) dPos.le
      _ = _ := by field_simp [dPos.ne']
  have affordable : ∃ i : Fin n, edgeCutCost (cycle n) prices (spacedCut d i) ≤ budget := by
    by_contra! all
    have npos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let _ : Nonempty (Fin n) := ⟨⟨0,npos⟩⟩
    have strict := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      (f := fun _ : Fin n => budget) (g := fun i => edgeCutCost (cycle n) prices (spacedCut d i))
      Finset.univ_nonempty (fun i _ => all i)
    rw [total_spaced_cost positive,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
    exact (not_lt_of_ge cap) strict
  obtain ⟨i,cheap⟩ := affordable
  exact ⟨spacedCut d i,spaced_actual d i,spaced_valid positive i,by exact_mod_cast cheap⟩

def demandPath {n d : ℕ} [NeZero n] (short : d < n) (s : Fin n) :
    SimplePath (cycle n) s (s+Fin.ofNat n d) where
  edgeLength := d
  vertex i := s+Fin.ofNat n i.val
  source_eq := by simp
  target_eq := by simp
  injective := by
    intro i j equal
    have residue := congrArg Fin.val (add_left_cancel equal)
    exact Fin.ext (by simpa only [Fin.val_ofNat,
      Nat.mod_eq_of_lt ((Nat.le_of_lt_succ i.isLt).trans_lt short),
      Nat.mod_eq_of_lt ((Nat.le_of_lt_succ j.isLt).trans_lt short)] using residue)
  adjacent := by
    intro i
    change s+Fin.ofNat n (i.val+1) = (s+Fin.ofNat n i.val)+1
    rw [add_assoc,ofNat_succ]

private theorem demand_path_mem {n d : ℕ} [NeZero n] (positive : 0 < d) (short : d < n) (s : Fin n) :
    (s,s+Fin.ofNat n d) ∈ edgeThresholdDemands (cycle n) (weights n d) := by
  apply (coe_le_edgeDistance_iff _ _ _ _ 1).mpr
  intro p
  have endpoint := vertex_eq p p.edgeLength le_rfl
  change p.vertex (Fin.last p.edgeLength) = _ at endpoint
  rw [p.target_eq] at endpoint
  have residue := congrArg Fin.val (add_left_cancel endpoint)
  have len : p.edgeLength < n := p.edgeLength_lt_card.trans_eq (Fintype.card_fin n)
  have same : p.edgeLength=d := by
    simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt len,Nat.mod_eq_of_lt short] using residue.symm
  rw [weight_path,same,mul_inv_cancel₀ (by exact_mod_cast positive.ne')]

theorem cut_size_lower {n d : ℕ} [NeZero n] (positive : 0 < d) (short : d < n) {X : Finset (Edge n)}
    (actual : X ⊆ graphEdges (cycle n)) (valid : IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n) (weights n d))) :
    n ≤ d*X.card := by
  let hits (s : Fin n) (i : Fin d) : ℕ := if arc (s+Fin.ofNat n i.val) ∈ X then 1 else 0
  have one (s : Fin n) : 1 ≤ ∑ i : Fin d, hits s i := by
    let p := demandPath short s
    obtain ⟨e,onPath,chosen⟩ := valid s _ (demand_path_mem positive short s) p
    obtain ⟨i,hi⟩ := (p.mem_edges e).mp onPath
    let j : Fin d := i
    have arc_in : arc (s+Fin.ofNat n j.val) ∈ X := (hi.symm.trans (path_edge_arc p i)) ▸ chosen
    have reaches : hits s j = 1 := ite_eq_left arc_in
    exact (le_of_eq reaches.symm).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  let count := Finset.univ.filter fun s : Fin n => arc s ∈ X
  have all_arcs : count.map (indexedArc n) = X := by
    ext e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨s,member,rfl⟩
      exact (Finset.mem_filter.mp member).2
    · intro member
      obtain ⟨s,_,same⟩ := Finset.mem_map.mp (graphEdges_cycle n ▸ actual member)
      change arc s = e at same
      exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm ▸ member⟩,same⟩
  have counted (i : Fin d) : (∑ s : Fin n, hits s i) = X.card := by
    calc
      _ = ∑ s : Fin n, if arc s ∈ X then (1 : ℕ) else 0 :=
        Equiv.sum_comp (Equiv.addRight (Fin.ofNat n i.val)) (fun s => if arc s ∈ X then 1 else 0)
      _ = _ := by
        rw [Finset.sum_boole]
        exact (Finset.card_map _).symm.trans (congrArg Finset.card all_arcs)
  calc
    n = ∑ _ : Fin n, (1 : ℕ) := by simp
    _ ≤ ∑ s : Fin n, ∑ i : Fin d, hits s i := Finset.sum_le_sum fun s _ => one s
    _ = ∑ i : Fin d, ∑ s : Fin n, hits s i := Finset.sum_comm
    _ = _ := by simp [counted]

theorem factor_one_requires_divisibility {n d : ℕ} [NeZero n] (positive : 0 < d) (short : d < n)
    (factor : HasEdgeRoundingFactor (cycle n) (weights n d) 1) : d ∣ n := by
  let prices : Edge n → ℝ≥0 := fun _ => 1
  obtain ⟨X,actual,valid,price⟩ := factor.round prices
  have lower := cut_size_lower positive short actual valid
  rw [edgeCutCost_eq_sum_of_subset _ _ actual,weighted_cost] at price
  simp only [prices,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,NNReal.coe_div,
    NNReal.coe_natCast,one_mul] at price
  have upper : d*X.card ≤ n := by
    have dPos : (0 : ℝ) < d := by exact_mod_cast positive
    have inequality := (le_div_iff₀ dPos).mp price
    exact_mod_cast (by rw [mul_comm]; exact inequality : (d : ℝ)*(X.card : ℝ) ≤ (n : ℝ))
  exact ⟨X.card,le_antisymm lower upper⟩

private theorem factor_zero_of_no_long_paths {n d : ℕ} [NeZero n] (positive : 0 < d) (tooLong : n ≤ d) :
    HasEdgeRoundingFactor (cycle n) (weights n d) 0 := by
  refine ⟨le_rfl,fun prices => ⟨∅,Finset.empty_subset _,?_,by simp [edgeCutCost]⟩⟩
  intro s t demand
  let length := (t-s).val
  have small : length < n := (t-s).isLt
  have target : s+Fin.ofNat n length = t := by
    have residue : Fin.ofNat n length = t-s := Fin.ext (by simp only [Fin.val_ofNat,Nat.mod_eq_of_lt small,length])
    rw [residue,add_comm,sub_add_cancel]
  have shifted : (s,s+Fin.ofNat n length) ∈ edgeThresholdDemands (cycle n) (weights n d) := by
    rwa [target]
  have long := length_bound positive shifted (demandPath small s)
  exact (not_lt_of_ge (tooLong.trans long) small).elim

private theorem factor_zero_impossible {n d : ℕ} [NeZero n] (positive : 0 < d) (short : d < n) :
    ¬ HasEdgeRoundingFactor (cycle n) (weights n d) 0 := by
  intro factor
  let prices : Edge n → ℝ≥0 := fun _ => 1
  obtain ⟨X,actual,valid,price⟩ := factor.round prices
  rw [edgeCutCost_eq_sum_of_subset _ _ actual] at price
  simp only [prices,Finset.sum_const,nsmul_eq_mul,mul_one,NNReal.coe_natCast,zero_mul] at price
  have empty : X.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast price)
  have lower := cut_size_lower positive short actual valid
  rw [empty,mul_zero] at lower
  exact (NeZero.ne n) (Nat.eq_zero_of_le_zero lower)

theorem phase_product_le {n d : ℕ} : phaseCount n d*d ≤ n-1+d := by
  unfold phaseCount
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self (n-1) d) d

private theorem phase_product_le_of_dvd {n d : ℕ} [NeZero n] (divides : d ∣ n) : phaseCount n d*d ≤ n := by
  obtain ⟨q,equal⟩ := divides
  have small : ((n-1)/d)*d < n := (Nat.div_mul_le_self (n-1) d).trans_lt (Nat.pred_lt (NeZero.ne n))
  have less : (n-1)/d < q := Nat.lt_of_mul_lt_mul_right (by rwa [Nat.mul_comm q d,← equal])
  calc
    _ ≤ q*d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt less)
    _ = n := (Nat.mul_comm ..).trans equal.symm

/-- The exact least integer ratio for a reciprocal-weight directed cycle. -/
def exactFactor (n d : ℕ) : ℕ := if n ≤ d then 0 else if d ∣ n then 1 else 2

theorem exactFactor_valid {n d : ℕ} [NeZero n] (positive : 0 < d) :
    HasEdgeRoundingFactor (cycle n) (weights n d) (exactFactor n d : ℝ) := by
  unfold exactFactor
  split
  · simpa only [Nat.cast_zero] using factor_zero_of_no_long_paths (n:=n) positive (by assumption)
  · rename_i active
    split
    · exact factor_of_phaseCount positive (by rw [one_mul]; apply phase_product_le_of_dvd; assumption)
    · exact factor_of_phaseCount positive (phase_product_le.trans (by omega))

theorem exactFactor_minimal {n d k : ℕ} [NeZero n] (positive : 0 < d)
    (factor : HasEdgeRoundingFactor (cycle n) (weights n d) (k : ℝ)) : exactFactor n d ≤ k := by
  unfold exactFactor
  by_cases none : n ≤ d
  · simp [none]
  rw [ite_eq_right none]
  have short := lt_of_not_ge none
  have nonzero : k ≠ 0 := fun zero => factor_zero_impossible positive short (by simpa only [zero,Nat.cast_zero] using factor)
  split
  · omega
  · rename_i doesNotDivide
    by_contra! oneOrZero
    have one : k = 1 := by omega
    exact doesNotDivide (factor_one_requires_divisibility positive short (by simpa only [one,Nat.cast_one] using factor))

theorem spaced_family_at_original_factor {n d : ℕ} [NeZero n] (positive : 0 < d) (active : d < n) :
    let G := cycle n
    let w := weights n d
    let α := ExactFlowCutGap.efg n (totalEdgeWeight G w)
    (∀ i, spacedCut d i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (spacedCut d i) (edgeThresholdDemands G w)) ∧
      ∀ e ∈ graphEdges G,
        (((Finset.univ.filter fun i : Fin n => e ∈ spacedCut d i).card : ℕ) : ℝ≥0) / (n : ℝ≥0) ≤ (α : ℝ≥0)*w e := by
  dsimp only
  let factor := ExactFlowCutGap.efg n (totalEdgeWeight (cycle n) (weights n d))
  have feasible : HasEdgeRoundingFactor (cycle n) (weights n d) (factor : ℝ) :=
    ExactFlowCutGap.efg_bound n _ (cycle n) (weights n d) rfl
  have least := exactFactor_minimal positive feasible
  have enough : phaseCount n d*d ≤ factor*n := by
    have bound : phaseCount n d*d ≤ exactFactor n d*n := by
      unfold exactFactor
      rw [ite_eq_right (by omega : ¬ n ≤ d)]
      split
      · simpa only [one_mul] using phase_product_le_of_dvd (by assumption : d ∣ n)
      · exact phase_product_le.trans (by omega)
    exact bound.trans (Nat.mul_le_mul_right n least)
  refine ⟨fun i => ⟨spaced_actual d i,spaced_valid positive i⟩,?_⟩
  intro e actual
  obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp (graphEdges_cycle n ▸ actual)
  change (((Finset.univ.filter fun i : Fin n => arc s ∈ spacedCut d i).card : ℕ) : ℝ≥0) /
    (n : ℝ≥0) ≤ (factor : ℝ≥0) * weights n d (arc s)
  rw [spaced_count,phases_card positive,weights,← div_eq_mul_inv]
  have nPos : (0 : ℝ≥0) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have dPos : (0 : ℝ≥0) < d := by exact_mod_cast positive
  apply (div_le_div_iff₀ nPos dPos).mpr
  exact_mod_cast enough

end DirectedFlowCutGap.PeriodicCycleEdgeFactor
