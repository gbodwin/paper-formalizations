import OnlineReachabilityPreservers.SteinerThinCostTail
import OnlineReachabilityPreservers.SimplePaths

/-! A rounded cut only needs the vertices on vertex-simple routes in the original graph. -/

namespace OnlineReachabilityPreservers

open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The vertices occurring on at least one vertex-simple route for the demand. -/
noncomputable def simpleRouteVertices (G : Arcs V) (d : V × V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ path, SimpleWalk G d.1 d.2 path ∧ v ∈ path.map Prod.fst ++ [d.2]

omit [LinearOrder V] in
theorem mem_simpleRouteVertices {G : Arcs V} {d : V × V} {v : V} :
    v ∈ simpleRouteVertices G d ↔ ∃ path, SimpleWalk G d.1 d.2 path ∧ v ∈ path.map Prod.fst ++ [d.2] := by
  classical
  simp [simpleRouteVertices]

theorem simpleRouteVertices_subset_interval (G : Arcs V) (d : V × V) :
    simpleRouteVertices G d ⊆ reachInterval G d := by
  intro v hv
  obtain ⟨path, simple, hv⟩ := mem_simpleRouteVertices.mp hv
  rcases List.mem_append.mp hv with inEdges | ending
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp inEdges
    exact mem_reachInterval.mpr ⟨simple.1.from_start he,(simple.1.to_end he).head (simple.1.mem he)⟩
  · have same := List.mem_singleton.mp ending
    subst v
    exact mem_reachInterval.mpr ⟨simple.1.reachable,.refl⟩

/-- In an acyclic graph, the two definitions of the support agree. -/
theorem simpleRouteVertices_eq_interval_of_dag {G : Arcs V} (acyclic : IsDAG G) (d : V × V) :
    simpleRouteVertices G d = reachInterval G d := by
  apply le_antisymm (simpleRouteVertices_subset_interval G d)
  intro v seen
  obtain ⟨first,last⟩ := mem_reachInterval.mp seen
  obtain ⟨p,hp⟩ := routePath_succeeds.mpr first
  obtain ⟨q,hq⟩ := routePath_succeeds.mpr last
  have head := (routePath_some hp).1
  have tail := (routePath_some hq).1
  refine mem_simpleRouteVertices.mpr ⟨p++q,(head.append tail).simple_of_dag acyclic,?_⟩
  rw [List.map_append,List.append_assoc,← tail.vertex_list]
  exact List.mem_append_right _ List.mem_cons_self

theorem simpleRouteVertices_endpoints {G : Arcs V} {d : V × V} (feasible : Reach G d.1 d.2) :
    d.1 ∈ simpleRouteVertices G d ∧ d.2 ∈ simpleRouteVertices G d := by
  obtain ⟨path,eq⟩ := routePath_succeeds.mpr feasible
  have walk := routePath_some eq
  constructor
  · refine mem_simpleRouteVertices.mpr ⟨path,walk,?_⟩
    rw [← walk.1.vertex_list]
    exact List.mem_cons_self
  · exact mem_simpleRouteVertices.mpr ⟨path,walk,List.mem_append.mpr (Or.inr (List.mem_singleton_self _))⟩

/-- Restrict a graph to a set of retained vertices. -/
def thinArcsOn (G : Arcs V) (support : Finset V) : Arcs V :=
  G.filter fun e => e.1 ∈ support ∧ e.2 ∈ support

/-- Each feasible subgraph still serves the demand after restricting to the
simple-route vertices of the original graph. -/
theorem reach_simpleRouteVertices {G H : Arcs V} (sub : H⊆G) {d : V × V} (feasible : Reach H d.1 d.2) :
    Reach (thinArcsOn H (simpleRouteVertices G d)) d.1 d.2 := by
  obtain ⟨path,eq⟩ := routePath_succeeds.mpr feasible
  have walk := routePath_some eq
  have original := walk.mono sub
  apply (walk.1.in_edges.mono ?_).reachable
  intro e he
  have present := List.mem_toFinset.mp he
  apply mem_filter.mpr
  refine ⟨walk.1.mem present,mem_simpleRouteVertices.mpr ⟨path,original,?_⟩,
    mem_simpleRouteVertices.mpr ⟨path,original,?_⟩⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨e,present,rfl⟩)
  · rw [← walk.1.vertex_list]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,present,rfl⟩)

/-- Every source-side cut on the simple-route vertices contains a covered
interval cut. The source side of the latter is the set reachable after
deleting the first cut's arcs, restricted to the reachability interval. -/
theorem simpleRouteCut_covered {G : Arcs V} {d : V × V} {load : CutLoads V} (feasible : Reach G d.1 d.2)
    (covered : CutCovered G d load) {W : Finset V} (hs : d.1∈W) (ht : d.2∉W) :
    G.card ≤ cutMass (outgoingCut (thinArcsOn G (simpleRouteVertices G d)) W) load := by
  classical
  let C := outgoingCut (thinArcsOn G (simpleRouteVertices G d)) W
  let H := G \ C
  have sub : H⊆G := sdiff_subset
  have noPath : ¬Reach H d.1 d.2 := by
    intro h
    obtain ⟨e,out⟩ := cut_crossing (reach_simpleRouteVertices sub h) hs ht
    have localArc := mem_filter.mp (mem_filter.mp out).1
    have sourceTarget := (mem_filter.mp out).2
    have deleted : e∈C := mem_filter.mpr ⟨mem_filter.mpr ⟨sub localArc.1,localArc.2⟩,sourceTarget⟩
    exact (mem_sdiff.mp localArc.1).2 deleted
  let R := reaches (reverseArcs H) d.1 ∩ reachInterval G d
  have reach (v : V) : v∈reaches (reverseArcs H) d.1 ↔ Reach H d.1 v := by
    rw [mem_reaches,reach_reverseArcs]
  have source : d.1 ∈ R := mem_inter.mpr ⟨(reach _).mpr .refl,mem_reachInterval.mpr ⟨.refl,feasible⟩⟩
  have target : d.2 ∉ R := fun atTarget => noPath ((reach _).mp (mem_inter.mp atTarget).1)
  have cuts : outgoingCut (intervalArcs G d) R ⊆ C := by
    intro e he
    obtain ⟨edge,left,right⟩ := mem_filter.mp he
    by_contra! kept
    have present : e∈H := mem_sdiff.mpr ⟨(intervalArcs_subset _ _) edge,kept⟩
    have r := ((reach _).mp (mem_inter.mp left).1).tail present
    exact right (mem_inter.mpr ⟨(reach _).mpr r,(mem_filter.mp edge).2.2⟩)
  exact (covered R inter_subset_right source target).trans
    (Finset.sum_le_sum_of_subset_of_nonneg cuts (fun _ _ _ => Nat.zero_le _))

noncomputable def thinMissDemand (G : Arcs V) (d : V × V) (factor : ℕ) (load : CutLoads V) :
    Finset (ThinSample G) := by
  classical
  exact univ.filter fun sample => ¬Reach (roundedThinArcs G factor load sample) d.1 d.2

/-- The simple support has at most (2^τ) possible cut sides, even if the
walk-based interval is larger. The runtime still uses the interval algorithm. -/
theorem roundedThin_simple_support_probability (G : Arcs V) (d : V × V) (factor τ : ℕ) (load : CutLoads V)
    (hm : 0<G.card) (feasible : Reach G d.1 d.2)
    (thin : (simpleRouteVertices G d).card≤τ) (covered : CutCovered G d load) :
    thinProbability G (thinMissDemand G d factor load) ≤ (2:ℝ)^τ*Real.exp (-(factor:ℝ)) := by
  classical
  let support := simpleRouteVertices G d
  let S := support.powerset.filter fun W => d.1∈W ∧ d.2∉W
  let cut (W : Finset V) := outgoingCut (thinArcsOn G support) W
  let miss (W : Finset V) := constrainedSamples fun e : G =>
    if e.val∈cut W then (lowThreshold G.card (factor*2^(load e.val)))ᶜ else univ
  have sub : thinMissDemand G d factor load ⊆ S.biUnion miss := by
    intro sample member
    have fail : ¬Reach (roundedThinArcs G factor load sample) d.1 d.2 := (mem_filter.mp member).2
    let H := roundedThinArcs G factor load sample
    let W := reaches (reverseArcs H) d.1 ∩ support
    have reach (v : V) : v∈reaches (reverseArcs H) d.1 ↔ Reach H d.1 v := by
      rw [mem_reaches,reach_reverseArcs]
    have source : d.1∈W := mem_inter.mpr ⟨(reach _).mpr .refl,(simpleRouteVertices_endpoints feasible).1⟩
    have target : d.2∉W := fun h => fail ((reach _).mp (mem_inter.mp h).1)
    refine mem_biUnion.mpr ⟨W,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,source,target⟩,?_⟩
    simp only [miss,constrainedSamples,mem_filter,mem_univ,true_and]
    intro e
    by_cases crosses : e.val∈cut W
    · simp only [ite_eq_left crosses,mem_compl,lowThreshold,mem_filter,mem_univ,true_and]
      intro selected
      have present : e.val∈H := mem_roundedThinArcs.mpr ⟨e.property,selected⟩
      obtain ⟨localArc,left,right⟩ := mem_filter.mp crosses
      have onward := ((reach _).mp (mem_inter.mp left).1).tail present
      exact right (mem_inter.mpr ⟨(reach _).mpr onward,(mem_filter.mp localArc).2.2⟩)
    · simp [crosses]
  have count : S.card≤2^τ := (card_filter_le _ _).trans (by
    rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) thin)
  have union : (thinMissDemand G d factor load).card ≤ ∑ W ∈ S, (miss W).card :=
    (card_le_card sub).trans card_biUnion_le
  unfold thinProbability
  let q := (G.card:ℝ)^G.card
  change ((thinMissDemand G d factor load).card:ℝ)/q ≤ _
  calc
    _ ≤ (∑ W ∈ S, ((miss W).card:ℝ))/q :=
      div_le_div_of_nonneg_right (by exact_mod_cast union) (by dsimp [q]; positivity)
    _ = ∑ W ∈ S, ((miss W).card:ℝ)/q := sum_div ..
    _ ≤ ∑ _W ∈ S, Real.exp (-(factor:ℝ)) := by
      apply sum_le_sum
      intro W hW
      have sides := (mem_filter.mp hW).2
      exact roundedThin_cut_probability G _ ((outgoingCut_subset _ _).trans (filter_subset _ _))
        factor load hm (simpleRouteCut_covered feasible covered sides.1 sides.2)
    _ = (S.card:ℝ)*Real.exp (-(factor:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.exp_pos _).le

private noncomputable def thinSimpleTraceMisses (G : Arcs V) (factor : ℕ) (D : List (V × V)) :
    Finset (ThinSample G) :=
  univ.filter fun s => ThinRoundFailure G factor s D

/-- Only the first reveal of each distinct pair can give a new
failure. The sample is fixed and the rounded graph grows thereafter. -/
private theorem thinSimpleTraceMisses_probability (G : Arcs V) (factor τ : ℕ) (D : List (V × V))
    (hm : 0<G.card) (thin : ∀ d∈D, (simpleRouteVertices G d).card≤τ)
    (feasible : ∀ d∈D, Reach G d.1 d.2) :
    thinProbability G (thinSimpleTraceMisses G factor D) ≤
      D.toFinset.card*(2:ℝ)^τ*Real.exp (-(factor:ℝ)) := by
  classical
  let first (d : V × V) := D.take (D.idxOf d+1)
  let miss (d : V × V) := thinMissDemand G d factor (thinCoverRun G (first d))
  have earliest (i : Fin D.length) : D.idxOf (D.get i) ≤ i.1 := by
    by_contra! before
    have h := List.not_of_lt_findIdx (p := fun d => d == D.get i) (xs := D) before
    simp [List.get_eq_getElem] at h
  have subset : thinSimpleTraceMisses G factor D ⊆ D.toFinset.biUnion miss := by
    intro s hs
    obtain ⟨i,hi⟩ := (mem_filter.mp hs).2
    let d := D.get i
    let revealed := D.take (i.1+1)
    have part : first d <+: revealed := List.take_prefix_take_left (Nat.succ_le_succ (earliest i))
    have loads := thinCoverRun_prefix G part (fun _ on => feasible _ (List.mem_of_mem_take on))
    have graphs := roundedThinArcs_mono G factor s loads
    refine mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr (D.get_mem i),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact fun h => hi (mem_reaches.mpr (reach_mono graphs h))
  have union : (thinSimpleTraceMisses G factor D).card ≤ ∑ d ∈ D.toFinset, (miss d).card :=
    (card_le_card subset).trans card_biUnion_le
  let q := (G.card:ℝ)^G.card
  change ((thinSimpleTraceMisses G factor D).card:ℝ)/q ≤ _
  calc
    _ ≤ (∑ d ∈ D.toFinset, ((miss d).card:ℝ))/q :=
      div_le_div_of_nonneg_right (by exact_mod_cast union) (by dsimp only [q]; positivity)
    _ = ∑ d ∈ D.toFinset, thinProbability G (miss d) := sum_div ..
    _ ≤ ∑ _d ∈ D.toFinset, (2:ℝ)^τ*Real.exp (-(factor:ℝ)) := by
      apply sum_le_sum
      intro d present
      have on := List.mem_toFinset.mp present
      have index := List.idxOf_lt_length_of_mem on
      have mem : d∈first d := List.mem_take_iff_getElem.mpr
        ⟨D.idxOf d,lt_min (Nat.lt_succ_self _) index,List.getElem_idxOf index⟩
      have cover := (thinCoverRun_bound G G Subset.rfl (first d)
        (fun _ hd => feasible _ (List.mem_of_mem_take hd))).1 _ mem
      exact roundedThin_simple_support_probability G d factor τ _ hm (feasible d on) (thin d on) cover
    _ = _ := by simp; ring

/-- The original rounded preserver's expected size bound under the simple-route
promise, with the full-graph fallback charged on its actual failure event. -/
theorem thinRoundRun_expected_bound_simple (G Z : Arcs V) (sub : Z⊆G) (factor τ : ℕ)
    (D : List (V × V)) (hm : 0<G.card) (thin : ∀ d∈D, (simpleRouteVertices G d).card≤τ)
    (feasible : ∀ d∈D, Reach Z d.1 d.2) :
    thinMean G (fun s => thinRoundRun G factor s D) ≤
      (factor:ℝ)*(1+Z.card*(G.card.log2+1))+
        G.card*D.toFinset.card*(2:ℝ)^τ*Real.exp (-(factor:ℝ)) := by
  classical
  let load := thinCoverRun G D
  let H := roundedThinArcs G factor load
  let misses := thinSimpleTraceMisses G factor D
  let loss (s : ThinSample G) := if s∈misses then (G.card:ℝ) else 0
  have point (s : ThinSample G) : ((thinRoundRun G factor s D).card:ℝ) ≤ (H s).card+loss s := by
    cases D with
    | nil => simp [thinRoundRun,loss]; positivity
    | cons d ds =>
      by_cases fail : ThinRoundFailure G factor s (d::ds)
      · have member : s∈misses := mem_filter.mpr ⟨mem_univ _,fail⟩
        simp [thinRoundRun,fail,loss,member]
      · have member : s∉misses := fun hs => fail ((mem_filter.mp hs).2)
        simp [thinRoundRun,fail,loss,member,H,load]
  have sumLoss : (∑ s : ThinSample G, loss s) = (G.card:ℝ)*(misses.card:ℝ) := by
    dsimp only [loss]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [mul_comm]
  have split : thinMean G (fun s => thinRoundRun G factor s D) ≤
      thinMean G H+(G.card:ℝ)*thinProbability G misses := by
    unfold thinMean thinProbability
    apply (div_le_div_of_nonneg_right (sum_le_sum (fun s _ => point s)) (by positivity)).trans
    rw [sum_add_distrib,sumLoss,add_div,mul_div_assoc]
  have cover := (thinCoverRun_bound G Z sub D feasible).2
  have rounded : thinMean G H ≤ (factor:ℝ)*(1+Z.card*(G.card.log2+1)) := by
    apply (roundedThin_expected_bound G factor load hm).trans
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
    have realCover : (cutMass G load:ℝ) ≤ (G.card:ℝ)*(1+Z.card*(G.card.log2+1)) := by
      exact_mod_cast cover
    calc
      _ ≤ (factor:ℝ)*((G.card:ℝ)*(1+Z.card*(G.card.log2+1))) :=
        mul_le_mul_of_nonneg_left realCover (by positivity)
      _ = _ := by ring
  have probability := thinSimpleTraceMisses_probability G factor τ D hm thin
    (fun d present => reach_mono sub (feasible d present))
  apply split.trans
  convert add_le_add rounded (mul_le_mul_of_nonneg_left probability (by positivity : (0:ℝ)≤G.card)) using 1
  ring

private theorem simpleRoundingFactor_failure {n τ : ℕ} (hn : 0 < n) :
    (2:ℝ)^τ*Real.exp (-(thinRoundingFactor n τ:ℝ)) ≤ 1/(n:ℝ)^4 := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have l2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have cut : (τ:ℝ)*Real.log 2 ≤ τ := by
    simpa using mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ τ by positivity)
  have log := log_le_log2_succ hn
  have f : (τ:ℝ)*Real.log 2-(thinRoundingFactor n τ:ℝ) ≤ -4*Real.log (n:ℝ) := by
    push_cast [thinRoundingFactor]
    linarith only [cut,log]
  calc
    _ = Real.exp ((τ:ℝ)*Real.log 2-(thinRoundingFactor n τ:ℝ)) := by
      have h : (2:ℝ)^τ = Real.exp ((τ:ℝ)*Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
      rw [h,← Real.exp_add,sub_eq_add_neg]
    _ ≤ Real.exp (-4*Real.log (n:ℝ)) := Real.exp_le_exp.mpr f
    _ = _ := by
      rw [neg_mul,Real.exp_neg,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
        Real.exp_nat_mul,Real.exp_log n0,one_div]

/-- Theorem 19's expected cost on non-self requests with at most τ simple-route vertices each. -/
theorem thinRoundRun_competitive_simple (G Z : Arcs V) (sub : Z ⊆ G) (τ : ℕ)
    (D : List (V × V))
    (thin : ∀ d ∈ D, (simpleRouteVertices G d).card ≤ τ)
    (nonself : ∀ d ∈ D, d.1 ≠ d.2)
    (feasible : ∀ d ∈ D, Reach Z d.1 d.2) :
    let factor := thinRoundingFactor (Fintype.card V) τ
    thinMean G (fun s => thinRoundRun G factor s D) ≤
      ((factor:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card := by
  cases D with
  | nil =>
    simp [thinMean,thinRoundRun]
    positivity
  | cons d ds =>
    let D := d :: ds
    let n := Fintype.card V
    let factor := thinRoundingFactor n τ
    have npos : 0 < n := Fintype.card_pos_iff.mpr ⟨d.1⟩
    have n0 : (0:ℝ) < n := Nat.cast_pos.mpr npos
    have count := lemma20_opt_squared D.toFinset Z
      (fun a ha => nonself _ (List.mem_toFinset.mp ha))
      (fun a ha => feasible _ (List.mem_toFinset.mp ha))
    have zpos : 0 < Z.card := by
      have present : d∈D.toFinset := List.mem_toFinset.mpr List.mem_cons_self
      have positive : 0<D.toFinset.card := card_pos.mpr ⟨d,present⟩
      by_contra! hc
      have e : Z.card=0 := by omega
      have zero : D.toFinset.card≤0 := by simpa only [e,zero_pow (by decide : 2 ≠ 0)] using count
      exact (not_lt_of_ge zero) positive
    have mpos : 0 < G.card := zpos.trans_le (card_le_card sub)
    have z1 : (1:ℝ) ≤ Z.card := by exact_mod_cast zpos
    have gcap : (G.card:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show G.card ≤ n^2 by simpa [n,Fintype.card_prod,pow_two] using card_le_univ G)
    have listCap : (D.toFinset.card:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show D.toFinset.card ≤ n^2 by
        simpa [n,Fintype.card_prod,pow_two] using card_le_univ D.toFinset)
    have small := simpleRoundingFactor_failure (τ := τ) npos
    have fallback : (G.card:ℝ)*D.toFinset.card*(2:ℝ)^τ*Real.exp (-(factor:ℝ)) ≤ 1 := by
      calc
        _ = ((G.card:ℝ)*D.toFinset.card)*((2:ℝ)^τ*Real.exp (-(factor:ℝ))) := by ring
        _ ≤ ((n:ℝ)^2*(n:ℝ)^2)*(1/(n:ℝ)^4) :=
          mul_le_mul (mul_le_mul gcap listCap (by positivity) (by positivity)) small
            (by positivity) (by positivity)
        _ = 1 := by field_simp
    have fraction : (factor:ℝ)*(1+Z.card*(G.card.log2+1)) ≤
        (factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card := by
      calc
        _ ≤ (factor:ℝ)*((Z.card:ℝ)+Z.card*(G.card.log2+1)) :=
          mul_le_mul_of_nonneg_left (add_le_add z1 le_rfl) (by positivity)
        _ = _ := by ring
    have raw := thinRoundRun_expected_bound_simple G Z sub factor τ D mpos thin feasible
    change thinMean G (fun s => thinRoundRun G factor s D) ≤ _
    apply raw.trans
    linarith only [fallback,fraction,z1]


private def thinCycleExample : Arcs (Fin 4) := {(0,1),(1,2),(2,1),(1,3)}

private theorem thinCycleFirstEdge {G : Arcs (Fin 4)} {s t : Fin 4} {path : List (Fin 4 × Fin 4)}
    (walk : Walk G s t path) (different : s≠t) :
    ∃ v tail, path=(s,v)::tail ∧ Edge G s v ∧ Walk G v t tail := by
  cases walk with
  | nil => exact (different rfl).elim
  | cons edge remaining => exact ⟨_,_,rfl,edge,remaining⟩

private theorem thinCycleOutZero (v : Fin 4) : Edge thinCycleExample 0 v → v=1 :=
  (by decide : ∀ v : Fin 4, Edge thinCycleExample 0 v → v=1) v

private theorem thinCycleOutOne (v : Fin 4) : Edge thinCycleExample 1 v → v=2 ∨ v=3 :=
  (by decide : ∀ v : Fin 4, Edge thinCycleExample 1 v → v=2 ∨ v=3) v

private theorem thinCycleOutTwo (v : Fin 4) : Edge thinCycleExample 2 v → v=1 :=
  (by decide : ∀ v : Fin 4, Edge thinCycleExample 2 v → v=1) v

private theorem thinCycleNoMore {t : Fin 4} {path : List (Fin 4 × Fin 4)} (walk : Walk thinCycleExample 3 t path) :
    path=[] := by
  cases walk with
  | nil => rfl
  | cons edge _ =>
    exact ((by decide : ∀ v : Fin 4, ¬Edge thinCycleExample 3 v) _ edge).elim

private theorem thinCycleOnlySimple {p : List (Fin 4 × Fin 4)} (route : SimpleWalk thinCycleExample 0 3 p) :
    p=[(0,1),(1,3)] := by
  obtain ⟨walk,nodup⟩ := route
  obtain ⟨v,q,rfl,first,rest⟩ := thinCycleFirstEdge walk (by decide)
  have fromZero := thinCycleOutZero v first
  subst v
  obtain ⟨v,q,rfl,next,rest⟩ := thinCycleFirstEdge rest (by decide)
  rcases thinCycleOutOne v next with rfl | rfl
  · obtain ⟨v,q,rfl,next,rest⟩ := thinCycleFirstEdge rest (by decide)
    have fromTwo := thinCycleOutTwo v next
    subst v
    change (0::1::2::(q.map Prod.fst++[3])).Nodup at nodup
    rw [← rest.vertex_list] at nodup
    simp at nodup
  · rw [thinCycleNoMore rest]

/-- The cyclic branch 1 → 2 → 1 is in the reachability interval
and only the three other vertices lie on simple routes from 0 to 3. -/
theorem simpleRouteVertices_cycle_example :
    (simpleRouteVertices thinCycleExample ((0,3) : Fin 4 × Fin 4)).card=3 ∧
      (reachInterval thinCycleExample ((0,3) : Fin 4 × Fin 4)).card=4 := by
  classical
  have eq : simpleRouteVertices thinCycleExample ((0,3) : Fin 4 × Fin 4) = {0,1,3} := by
    ext v
    rw [mem_simpleRouteVertices]
    constructor
    · rintro ⟨p,walk,mem⟩
      rw [thinCycleOnlySimple walk] at mem
      simpa using mem
    · intro mem
      refine ⟨[(0,1),(1,3)],⟨.cons (by decide) (.cons (by decide) (.nil _)),by decide⟩,?_⟩
      simpa using mem
  refine ⟨eq ▸ (by decide : ({0,1,3} : Finset (Fin 4)).card=3),?_⟩
  decide

/-- The finite threshold vectors whose actual output exceeds the given size. -/
noncomputable def thinRoundAbove (G : Arcs V) (factor : ℕ) (D : List (V × V)) (B : ℝ) :
    Finset (ThinSample G) := by
  classical
  exact univ.filter fun sample => B < (thinRoundRun G factor sample D).card

/-- An oversized output requires a fallback or an oversized rounded graph.
The bound uses the first reveal of each distinct request for the fallback. -/
theorem thinRoundRun_cost_tail_simple (G Z : Arcs V) (sub : Z⊆G) (factor τ : ℕ)
    (D : List (V × V)) (hm : 0<G.card) (thin : ∀ d∈D, (simpleRouteVertices G d).card≤τ)
    (feasible : ∀ d∈D, Reach Z d.1 d.2) (B : ℝ) :
    thinProbability G (thinRoundAbove G factor D B) ≤
      D.toFinset.card*(2:ℝ)^τ*Real.exp (-(factor:ℝ))+
        Real.exp ((Real.exp 1-1)*((factor:ℝ)*(1+Z.card*(G.card.log2+1)))-B) := by
  classical
  let load := thinCoverRun G D
  let misses := thinSimpleTraceMisses G factor D
  let rounded := roundedThinAbove G factor load B
  let actual := thinRoundAbove G factor D B
  have subset : actual⊆misses∪rounded := by
    intro s hs
    by_cases fail : ThinRoundFailure G factor s D
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fail⟩)
    · have above : B < (thinRoundRun G factor s D).card := (mem_filter.mp hs).2
      apply mem_union_right _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      cases D with
      | nil =>
        have neg : B<0 := by simpa [thinRoundRun] using above
        exact neg.trans_le (by positivity)
      | cons d ds => simpa [thinRoundRun,fail] using above
  have union : thinProbability G actual ≤ thinProbability G misses+thinProbability G rounded := by
    have count := (card_le_card subset).trans (card_union_le misses rounded)
    unfold thinProbability
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
  have m0 : (0:ℝ)<G.card := Nat.cast_pos.mpr hm
  have cost : (factor:ℝ)*(cutMass G load:ℝ)/(G.card:ℝ) ≤
      (factor:ℝ)*(1+Z.card*(G.card.log2+1)) := by
    apply (div_le_iff₀ m0).mpr
    have cover : (cutMass G load:ℝ) ≤ (G.card:ℝ)*(1+Z.card*(G.card.log2+1)) := by
      exact_mod_cast (thinCoverRun_bound G Z sub D feasible).2
    calc
      _ ≤ (factor:ℝ)*((G.card:ℝ)*(1+Z.card*(G.card.log2+1))) :=
        mul_le_mul_of_nonneg_left cover (by positivity)
      _ = _ := by ring
  have scale : 0≤Real.exp 1-1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have high := (roundedThin_cost_tail G factor load B hm).trans <|
    Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left cost scale) B)
  have fails := thinSimpleTraceMisses_probability G factor τ D hm thin
    (fun d present => reach_mono sub (feasible d present))
  exact union.trans (add_le_add fails high)

/-- The usual oversampling factor leaves at most n⁻² fallback probability.
An extra size allowance a contributes at most exp(-a) to the cost tail. -/
theorem thinRoundRun_cost_tail_simple_factor (G Z : Arcs V) (sub : Z⊆G) (τ : ℕ)
    (D : List (V × V)) (hm : 0<G.card) (thin : ∀ d∈D, (simpleRouteVertices G d).card≤τ)
    (feasible : ∀ d∈D, Reach Z d.1 d.2) (a : ℝ) :
    let n := Fintype.card V
    let factor := thinRoundingFactor n τ
    let B := (Real.exp 1-1)*((factor:ℝ)*(1+Z.card*(G.card.log2+1)))+a
    thinProbability G (thinRoundAbove G factor D B) ≤ 1/(n:ℝ)^2+Real.exp (-a) := by
  intro n factor B
  obtain ⟨edge,_⟩ := card_pos.mp hm
  have npos : 0<n := Fintype.card_pos_iff.mpr ⟨edge.1⟩
  have n0 : (0:ℝ)<n := Nat.cast_pos.mpr npos
  have cap : (D.toFinset.card:ℝ)≤(n:ℝ)^2 := by
    exact_mod_cast (show D.toFinset.card≤n^2 by
      simpa [n,Fintype.card_prod,pow_two] using card_le_univ D.toFinset)
  have fallback : D.toFinset.card*(2:ℝ)^τ*Real.exp (-(factor:ℝ))≤1/(n:ℝ)^2 := by
    have bound := simpleRoundingFactor_failure (τ := τ) npos
    calc
      _ = D.toFinset.card*((2:ℝ)^τ*Real.exp (-(factor:ℝ))) := by ring
      _ ≤ (n:ℝ)^2*(1/(n:ℝ)^4) :=
        mul_le_mul cap bound (by positivity) (by positivity)
      _ = _ := by field_simp
  have excess : (Real.exp 1-1)*((factor:ℝ)*(1+Z.card*(G.card.log2+1)))-B = -a := by
    dsimp only [B]
    ring
  apply (thinRoundRun_cost_tail_simple G Z sub factor τ D hm thin feasible B).trans
  rw [excess]
  exact add_le_add fallback le_rfl

/-- A size within the same soft-O competitive rate holds with probability
at least 1-2/n², on the fixed feasible trace and with the same sample. -/
theorem thinRoundRun_high_probability_simple (G Z : Arcs V) (sub : Z⊆G) (τ : ℕ)
    (D : List (V × V)) (thin : ∀ d∈D, (simpleRouteVertices G d).card≤τ)
    (nonself : ∀ d∈D, d.1≠d.2) (feasible : ∀ d∈D, Reach Z d.1 d.2) :
    let n := Fintype.card V
    let factor := thinRoundingFactor n τ
    let target := Real.exp 1*((factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card)
    thinProbability G (thinRoundAbove G factor D target) ≤ 2/(n:ℝ)^2 := by
  intro n factor target
  classical
  cases D with
  | nil =>
    have nonnegative : 0≤target := by dsimp only [target]; positivity
    have empty : thinRoundAbove G factor [] target=∅ := by
      simp [thinRoundAbove,thinRoundRun,not_lt.mpr nonnegative]
    rw [empty]
    unfold thinProbability
    simp
    positivity
  | cons d ds =>
    let D := d::ds
    have npos : 0<n := Fintype.card_pos_iff.mpr ⟨d.1⟩
    have n0 : (0:ℝ)<n := Nat.cast_pos.mpr npos
    have count := lemma20_opt_squared D.toFinset Z
      (fun pair on => nonself pair (List.mem_toFinset.mp on))
      (fun pair on => feasible pair (List.mem_toFinset.mp on))
    have zpos : 0<Z.card := by
      have present : d∈D.toFinset := List.mem_toFinset.mpr List.mem_cons_self
      have positive : 0<D.toFinset.card := card_pos.mpr ⟨d,present⟩
      by_contra! zero
      have eq : Z.card=0 := by omega
      have impossible : D.toFinset.card≤0 := by
        simpa only [eq,zero_pow (by decide : 2≠0)] using count
      exact (not_lt_of_ge impossible) positive
    have mpos : 0<G.card := zpos.trans_le (card_le_card sub)
    have z1 : (1:ℝ)≤Z.card := by exact_mod_cast zpos
    let a := 2*Real.log (n:ℝ)
    let B := (Real.exp 1-1)*((factor:ℝ)*(1+Z.card*(G.card.log2+1)))+a
    let K := (factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card
    have scope : (1:ℝ)+Z.card*(G.card.log2+1)≤((G.card.log2:ℝ)+2)*Z.card := by
      calc
        _ ≤ (Z.card:ℝ)+Z.card*(G.card.log2+1) := add_le_add z1 le_rfl
        _ = _ := by ring
    have scale : 0≤Real.exp 1-1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have a_le_factor : a≤factor := by
      have log := log_le_log2_succ npos
      have l : (0:ℝ)≤n.log2 := by positivity
      have t : (0:ℝ)≤τ := by positivity
      dsimp only [a,factor,thinRoundingFactor]
      push_cast
      linarith only [log,l,t]
    have a_le_K : a≤K := by
      apply a_le_factor.trans
      have base : (1:ℝ)≤(G.card.log2:ℝ)+2 := by
        have nonnegative : (0:ℝ)≤G.card.log2 := by positivity
        linarith only [nonnegative]
      have mul := mul_le_mul base z1 (by positivity) (by positivity)
      simpa only [one_mul,mul_one,mul_assoc,K] using mul_le_mul_of_nonneg_left mul (by positivity : (0:ℝ)≤factor)
    have budget : B≤target := by
      have core : (factor:ℝ)*(1+Z.card*(G.card.log2+1))≤K := by
        simpa only [mul_assoc,K] using mul_le_mul_of_nonneg_left scope (by positivity : (0:ℝ)≤factor)
      calc
        _ ≤ (Real.exp 1-1)*K+K := add_le_add (mul_le_mul_of_nonneg_left core scale) a_le_K
        _ = _ := by change _ = Real.exp 1*K; ring
    have events : thinRoundAbove G factor D target ⊆ thinRoundAbove G factor D B :=
      fun s hs => mem_filter.mpr ⟨mem_univ _,budget.trans_lt (mem_filter.mp hs).2⟩
    have probability : thinProbability G (thinRoundAbove G factor D target) ≤
        thinProbability G (thinRoundAbove G factor D B) := by
      unfold thinProbability
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card events) (by positivity)
    have tail := thinRoundRun_cost_tail_simple_factor G Z sub τ D mpos thin feasible a
    have expA : Real.exp (-a)=1/(n:ℝ)^2 := by
      dsimp only [a]
      rw [Real.exp_neg,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
        Real.exp_nat_mul,Real.exp_log n0,one_div]
    change thinProbability G (thinRoundAbove G factor D B)≤1/(n:ℝ)^2+Real.exp (-a) at tail
    rw [expA] at tail
    apply (probability.trans tail).trans
    apply le_of_eq
    ring

end OnlineReachabilityPreservers
