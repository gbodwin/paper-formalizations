import DirectedFlowCutGap.HalfConflictFactor

/-! A triangle of mandatory pair conflicts excludes factor one whenever
the sum of its three original arc weights is strictly below two. -/
namespace DirectedFlowCutGap.WeightedTriangleConflict

open scoped BigOperators NNReal ENNReal
open HalfConflictFactor (Arc)
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unit costs on the three conflict vertices distinguish all valid cuts
from the original weighted cost. -/
theorem no_factor_one (G : Digraph V) (w : Arc V → ℝ≥0) (a b c : Arc V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (actual : ({a,b,c} : Finset (Arc V)) ⊆ graphEdges G)
    (budget : w a + w b + w c < 2)
    (mandatory : ∀ X ⊆ graphEdges G, IsIntegralEdgeCut G X (edgeThresholdDemands G w) →
      (a ∈ X ∨ b ∈ X) ∧ (b ∈ X ∨ c ∈ X) ∧ (c ∈ X ∨ a ∈ X)) :
    ¬ HasEdgeRoundingFactor G w 1 := by
  classical
  let Q : Finset (Arc V) := {a,b,c}
  let price : Arc V → ℝ≥0 := fun e => if e ∈ Q then 1 else 0
  intro factor
  obtain ⟨X, actualX, separated, promised⟩ := factor.round price
  obtain ⟨first, second, third⟩ := mandatory X actualX separated
  let hit := X.filter (fun e => e ∈ Q)
  have atLeast (u v : Arc V) (different : u ≠ v) (one : u ∈ hit) (two : v ∈ hit) : 2 ≤ hit.card := by
    have included : ({u,v} : Finset (Arc V)) ⊆ hit := by simp [Finset.insert_subset_iff, one, two]
    simpa [different] using Finset.card_le_card included
  have enough : 2 ≤ hit.card := by
    by_cases present : a ∈ X
    · have ain : a ∈ hit := by simp [hit,Q,present]
      rcases second with bin | cin
      · exact atLeast a b ab ain (by simp [hit,Q,bin])
      · exact atLeast a c ac ain (by simp [hit,Q,cin])
    · have bin := first.resolve_left present
      have cin := third.resolve_right present
      exact atLeast b c bc (by simp [hit,Q,bin]) (by simp [hit,Q,cin])
  have exactCost : edgeCutCost G price X = (hit.card : ℝ≥0) := by
    rw [edgeCutCost_eq_sum_of_subset _ _ actualX]
    simp only [price, hit]
    rw [← Finset.sum_filter]
    simp
  have exactWeighted : weightedEdgeCost G price w = w a + w b + w c := by
    unfold weightedEdgeCost
    have restricted : ∑ e ∈ Q, price e * w e = ∑ e ∈ graphEdges G, price e * w e :=
      Finset.sum_subset actual (fun e _ outside => by simp [price,outside])
    rw [← restricted]
    have terms : ∑ e ∈ Q, price e * w e = ∑ e ∈ Q, w e := by
      apply Finset.sum_congr rfl
      intro e inside
      simp [price,inside]
    rw [terms]
    simp [Q, Finset.sum_insert, ab, ac, bc, add_assoc]
  rw [one_mul, NNReal.coe_le_coe, exactCost, exactWeighted] at promised
  have lower : (2 : ℝ≥0) ≤ (hit.card : ℝ≥0) := by exact_mod_cast enough
  exact (not_lt_of_ge (lower.trans promised)) budget

/-- If all actual weights are at least one half, distinct endpoints
without a direct arc already meet the original distance threshold. -/
theorem demand_of_distinct_no_direct (G : Digraph V) (w : Arc V → ℝ≥0)
    (half : ∀ e ∈ graphEdges G, 1 / 2 ≤ w e) {s t : V}
    (different : s ≠ t) (noDirect : ¬ G.Adj s t) : (s,t) ∈ edgeThresholdDemands G w := by
  change (1 : ℝ≥0∞) ≤ edgeDistance G w s t
  rw [← ENNReal.coe_one, coe_le_edgeDistance_iff]
  intro path
  have length : 2 ≤ path.edgeLength := by
    by_contra! smaller
    by_cases zero : path.edgeLength = 0
    · apply different
      have same : (0 : Fin (path.edgeLength + 1)) = Fin.last path.edgeLength := Fin.ext (by simpa using zero.symm)
      exact path.source_eq.symm.trans ((congrArg path.vertex same).trans path.target_eq)
    · have one : path.edgeLength = 1 := by omega
      let i : Fin path.edgeLength := ⟨0,by omega⟩
      have source : i.castSucc = 0 := Fin.ext rfl
      have target : i.succ = Fin.last path.edgeLength := Fin.ext (by simpa [i] using one.symm)
      have arc := path.adjacent i
      rw [source, target, path.source_eq, path.target_eq] at arc
      exact noDirect arc
  have count : (2 : ℝ≥0) ≤ (path.edgeLength : ℝ≥0) := by exact_mod_cast length
  calc
    1 ≤ (path.edgeLength : ℝ≥0) / 2 :=
      (le_div_iff₀ (by norm_num)).mpr (by simpa using count)
    _ = ∑ e ∈ path.edges, (1 / 2 : ℝ≥0) := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ path.edgeWeight w :=
      Finset.sum_le_sum (fun e member => half e (path.edges_subset_graphEdges member))

/-- A genuine two-step walk without an original direct arc forces every
original threshold cut to pick one of its two actual arcs. -/
theorem hits_two_step_of_half_le (G : Digraph V) (w : Arc V → ℝ≥0)
    (half : ∀ e ∈ graphEdges G, 1 / 2 ≤ w e) {s u t : V}
    (different : s ≠ t) (noDirect : ¬ G.Adj s t)
    (first : G.Adj s u) (second : G.Adj u t) (X : Finset (Arc V))
    (valid : IsIntegralEdgeCut G X (edgeThresholdDemands G w)) : (s,u) ∈ X ∨ (u,t) ∈ X := by
  have far := demand_of_distinct_no_direct G w half different noDirect
  by_contra! misses
  exact (edgeCutsPair_iff_no_deleted_walk _ _ _ _).mp (valid s t far)
    ⟨.cons ⟨first, misses.1⟩ (.cons ⟨second, misses.2⟩ (.refl t))⟩

/-- Cutting every actual arc costs at most twice the weighted price when
each actual weight is at least one half. -/
theorem factor_two_of_half_le (G : Digraph V) (w : Arc V → ℝ≥0)
    (lower : ∀ e ∈ graphEdges G, 1 / 2 ≤ w e) : HasEdgeRoundingFactor G w 2 := by
  refine ⟨by norm_num, fun c => ⟨graphEdges G, Finset.Subset.rfl, ?_, ?_⟩⟩
  · intro s t far path
    have different : s ≠ t := by
      intro eq
      subst t
      change (1 : ℝ≥0∞) ≤ edgeDistance G w s s at far
      rw [edgeDistance_self] at far
      norm_num at far
    have positive : 0 < path.edgeLength := by
      by_contra! lengths
      have zero : path.edgeLength = 0 := by omega
      have same : (0 : Fin (path.edgeLength + 1)) = Fin.last path.edgeLength :=
        Fin.ext (by simpa using zero.symm)
      exact different (path.source_eq.symm.trans ((congrArg path.vertex same).trans path.target_eq))
    let i : Fin path.edgeLength := ⟨0,positive⟩
    exact ⟨_, path.edgeAt_mem_edges i, path.edges_subset_graphEdges (path.edgeAt_mem_edges i)⟩
  · rw [edgeCutCost_eq_sum_of_subset _ _ Finset.Subset.rfl, ← NNReal.coe_ofNat, ← NNReal.coe_mul,
      NNReal.coe_le_coe]
    unfold weightedEdgeCost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e actual
    have len : 1 ≤ (2 : ℝ≥0) * w e := by
      have enough := mul_le_mul_of_nonneg_left (lower e actual) (by norm_num : (0 : ℝ≥0) ≤ 2)
      norm_num at enough ⊢
      exact enough
    calc
      c e = c e * 1 := by simp
      _ ≤ c e * (2 * w e) := mul_le_mul_of_nonneg_left len (by positivity)
      _ = 2 * (c e * w e) := by ring

/-- A directed triangle whose three consecutive two-arc walks realize
original demands rules out factor one under a strict weight sum cutoff. -/
theorem directed_cycle_bounds (G : Digraph V) (w : Arc V → ℝ≥0) {u v z : V}
    (uv : u ≠ v) (vz : v ≠ z) (zu : z ≠ u)
    (first : G.Adj u v) (second : G.Adj v z) (third : G.Adj z u)
    (noFirst : ¬ G.Adj u z) (noSecond : ¬ G.Adj v u) (noThird : ¬ G.Adj z v)
    (half : ∀ e ∈ graphEdges G, 1 / 2 ≤ w e)
    (budget : w (u,v) + w (v,z) + w (z,u) < 2) :
    ¬ HasEdgeRoundingFactor G w 1 ∧ HasEdgeRoundingFactor G w 2 := by
  refine ⟨?_, factor_two_of_half_le G w half⟩
  have firstEdge := (mem_graphEdges G (u,v)).mpr first
  have secondEdge := (mem_graphEdges G (v,z)).mpr second
  have thirdEdge := (mem_graphEdges G (z,u)).mpr third
  apply no_factor_one G w (u,v) (v,z) (z,u)
  · exact fun eq => uv (congrArg Prod.fst eq)
  · exact fun eq => zu (congrArg Prod.fst eq).symm
  · exact fun eq => vz (congrArg Prod.fst eq)
  · simp [Finset.insert_subset_iff, firstEdge, secondEdge, thirdEdge]
  · exact budget
  · intro X _ cut
    exact ⟨hits_two_step_of_half_le G w half zu.symm noFirst first second X cut,
      hits_two_step_of_half_le G w half uv.symm noSecond second third X cut,
      hits_two_step_of_half_le G w half vz.symm noThird third first X cut⟩

/-- Leaving only one subunit arc preserves separation of all original
threshold demands. -/
theorem valid_erase_of_subunit (G : Digraph V) (w : Arc V → ℝ≥0) (e : Arc V)
    (subunit : w e < 1) : IsIntegralEdgeCut G ((graphEdges G).erase e) (edgeThresholdDemands G w) := by
  classical
  intro s t far path
  by_contra! noHit
  have only : path.edges ⊆ {e} := by
    intro f member
    apply Finset.mem_singleton.mpr
    by_contra distinct
    exact noHit f member (Finset.mem_erase.mpr ⟨distinct, path.edges_subset_graphEdges member⟩)
  have cap : path.edgeWeight w ≤ w e := by
    unfold SimplePath.edgeWeight
    exact (Finset.sum_le_sum_of_subset only).trans_eq (Finset.sum_singleton _ _)
  exact (not_lt_of_ge ((coe_le_edgeDistance_iff G w s t 1).mp far path |>.trans cap)) subunit

/-- For three actual subunit arcs with total weight at least two, keep
the most expensive single arc. Its deletion complement is a valid
factor-one cut for every nonnegative price. -/
theorem factor_one_three_arcs (G : Digraph V) (w : Arc V → ℝ≥0)
    (three : (graphEdges G).card = 3)
    (subunit : ∀ e ∈ graphEdges G, w e < 1)
    (mass : 2 ≤ totalEdgeWeight G w) : HasEdgeRoundingFactor G w 1 := by
  classical
  let E := graphEdges G
  have nonempty : E.Nonempty := Finset.card_pos.mp (by change 0 < (graphEdges G).card; omega)
  refine ⟨zero_le_one, fun c => ?_⟩
  obtain ⟨e,present,maximal⟩ := Finset.exists_max_image E c nonempty
  let X := E.erase e
  have included : X ⊆ E := Finset.erase_subset _ _
  refine ⟨X,included,valid_erase_of_subunit G w e (subunit e present),?_⟩
  have massReal : (2 : ℝ) ≤ ∑ f ∈ E, (w f : ℝ) := by
    unfold totalEdgeWeight at mass
    exact_mod_cast mass
  have missing : ∑ f ∈ E, (1 - (w f : ℝ)) ≤ 1 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, E, three, Nat.cast_ofNat]
    linarith
  have missSum : ∑ f ∈ E, (c f : ℝ) * (1 - (w f : ℝ)) ≤ (c e : ℝ) := calc
    _ ≤ ∑ f ∈ E, (c e : ℝ) * (1 - (w f : ℝ)) := by
      apply Finset.sum_le_sum
      intro f member
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (maximal f member))
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (subunit f member).le))
    _ = (c e : ℝ) * ∑ f ∈ E, (1 - (w f : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (c e : ℝ) * 1 := mul_le_mul_of_nonneg_left missing (NNReal.coe_nonneg _)
    _ = _ := mul_one _
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at missSum
  have partition : (∑ f ∈ X, (c f : ℝ)) + (c e : ℝ) = ∑ f ∈ E, (c f : ℝ) :=
    Finset.sum_erase_add E (fun f => (c f : ℝ)) present
  rw [one_mul, edgeCutCost_eq_sum_of_subset _ _ included, weightedEdgeCost]
  push_cast
  linarith

/-- For an original graph consisting of a directed triangle with each
weight in `[1/2, 1)`, the factor-one threshold is exactly total weight two. -/
theorem cycle_factor_one_iff (G : Digraph V) (w : Arc V → ℝ≥0) {u v z : V}
    (uv : u ≠ v) (vz : v ≠ z) (zu : z ≠ u)
    (arcs : graphEdges G = {(u,v),(v,z),(z,u)})
    (half : ∀ e ∈ graphEdges G, 1 / 2 ≤ w e)
    (subunit : ∀ e ∈ graphEdges G, w e < 1) :
    HasEdgeRoundingFactor G w 1 ↔ 2 ≤ totalEdgeWeight G w := by
  have ab : (u,v) ≠ (v,z) := fun eq => uv (congrArg Prod.fst eq)
  have ac : (u,v) ≠ (z,u) := fun eq => zu (congrArg Prod.fst eq).symm
  have bc : (v,z) ≠ (z,u) := fun eq => vz (congrArg Prod.fst eq)
  have count : (graphEdges G).card = 3 := by rw [arcs]; simp [ab,ac,bc]
  have sum : totalEdgeWeight G w = w (u,v) + w (v,z) + w (z,u) := by
    unfold totalEdgeWeight
    rw [arcs]
    simp [Finset.sum_insert,ab,ac,bc,add_assoc]
  constructor
  · intro factor
    by_contra! small
    have first : G.Adj u v := (mem_graphEdges G (u,v)).mp (by simp [arcs])
    have second : G.Adj v z := (mem_graphEdges G (v,z)).mp (by simp [arcs])
    have third : G.Adj z u := (mem_graphEdges G (z,u)).mp (by simp [arcs])
    have absentFirst : ¬ G.Adj u z := by
      intro edge
      have present := (mem_graphEdges G (u,z)).mpr edge
      simp [arcs, Prod.mk.injEq, uv, vz.symm, zu.symm] at present
    have absentSecond : ¬ G.Adj v u := by
      intro edge
      have present := (mem_graphEdges G (v,u)).mpr edge
      simp [arcs, Prod.mk.injEq, uv.symm, vz, zu.symm] at present
    have absentThird : ¬ G.Adj z v := by
      intro edge
      have present := (mem_graphEdges G (z,v)).mpr edge
      simp [arcs, Prod.mk.injEq, uv.symm, vz.symm, zu] at present
    rw [sum] at small
    exact (directed_cycle_bounds G w uv vz zu first second third absentFirst absentSecond absentThird half small).1 factor
  · exact factor_one_three_arcs G w count subunit

end DirectedFlowCutGap.WeightedTriangleConflict
