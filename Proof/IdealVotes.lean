import OneFault
import LightEFTSpanners.CorrectedVotingPaperGuarantees
import LightEFTSpanners.CorrectedExtremalBoundary

/-! Boundary cases for the ideal logarithmic sampled law, with the same
proposal as OneFault at f=1. This is a mathematical probability theorem.
The finite-bit runtime proof is separate. At k=1 choose eps=t-1 for any t≥1. -/
namespace LightEFTSpanners
open SimpleGraph Finset LightSpanners
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

 theorem threshold_at_least_two {eps : ℝ} {k : ℕ} (heps : 0≤eps) (hk : 0<k) :
    2≤(1+eps)*(2*(k:ℝ)-1)+1 := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hterm : 0<2*(k:ℝ)-1 := by linarith
  nlinarith [mul_nonneg heps hterm.le]

/-- Actual host pruning and sampling are bounded by the genuine extremal
supremum at stretch plus one, with no supplied extremal-lightness oracle. -/
theorem full_host_extremal_weight_bound {G T : SimpleGraph V} {seed U : Finset (Sym2 V)}
    {w : Sym2 V → ℝ} {eps : ℝ} {f k r : ℕ} {B : Sym2 V → Finset (Sym2 V)}
    (hB : BlockingData G seed w ((1+eps)*(2*k-1)) f B)
    (hT : T.IsTree) (hTG : T≤G) (hTseed : ∀ e∈T.edgeSet,e∈seed)
    (hUG : ∀ e∈U,e∈G.edgeSet) (hUseed : ∀ e∈U,e∉seed)
    (hhost : ∀ e∈U,Disjoint (B e) T.edgeFinset) (hcap : ∀ e∈U,(B e∩U).card≤r)
    (hw : ∀ e∈G.edgeSet,0<w e) (hr : 0<r) (hk : 0<k) (heps : 0≤eps)
    (hn : 2≤Fintype.card V) :
    (∑ e∈U,w e) ≤ 4*(r:ℝ)*
      extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)*totalWeight T w := by
  have hXG : T⊔edgeGraph U≤G := sup_le hTG (by
    intro a b hab
    exact G.mem_edgeSet.mp (hUG _ ((mem_edgeGraph U _).mp ((edgeGraph U).mem_edgeSet.mpr hab)).1))
  have hBX := hB.local_host hTG hTseed hUG hUseed hhost hcap
  have hUX : ∀ e∈U,e∈(T⊔edgeGraph U).edgeSet := by
    intro e he
    rw [edgeSet_sup]
    exact Set.mem_union_right _ ((mem_edgeGraph U e).mpr ⟨he,G.not_isDiag_of_mem_edgeSet (hUG e he)⟩)
  have hpos := threshold_at_least_two heps hk
  obtain ⟨R,K,hRX,hK,hKT,hg,hweight⟩ := exists_heavy_girth_host hBX hT le_sup_left hTseed
    hUX hUseed (by intro e he;simp only [he,ite_true];exact (hhost e he).mono_left inter_subset_left)
    (fun e he => (hw e (edgeSet_mono hXG he)).le) hr (by linarith)
  have hRG : R≤G := hRX.trans hXG
  have hwR : ∀ e∈R.edgeSet,0<w e := fun e he => hw e (edgeSet_mono hRG he)
  have hKpos := tree_totalWeight_pos hK.2.1 hn w (fun e he => hwR e (edgeSet_mono hK.1 he))
  have hb := corrected_lightness_le_extremal hK hwR hg hpos hn (le_refl _)
  have hmul := (div_le_iff₀ hKpos).mp hb
  have hcoeff := corrected_extremalLightness_nonneg (Fintype.card V) hpos
  have hupper := hmul.trans (mul_le_mul_of_nonneg_left hKT hcoeff)
  have hsum := (div_le_iff₀ (show (0:ℝ)<4*(r:ℝ) by positivity)).mp (hweight.trans hupper)
  nlinarith
end LightEFTSpanners

namespace LightEFTSpanners
open SimpleGraph Finset LightSpanners
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
attribute [local instance] Classical.propDecidable

/-- The per-host sampling/pruning proof applies to a genuine subtree vertex
set, rather than requiring the host to span all original vertices. All local
weights, seed edges and blockers are transported from the actual global graph. -/
theorem full_induced_host_extremal_bound {G Q : SimpleGraph W}
    {T : SimpleGraph V} {w : Sym2 W → ℝ} {eps : ℝ} {f k r : ℕ}
    {B : Sym2 W → Finset (Sym2 W)} (j : V ↪ W)
    (hQG : Q≤G) (hB : BlockingData G Q.edgeFinset w ((1+eps)*(2*k-1)) f B)
    (hT : T.IsTree) (hmapQ : T.map j≤Q) (U : Finset (Sym2 V))
    (hUG : ∀ e∈U, j.sym2Map e∈G.edgeSet)
    (hUQ : ∀ e∈U, j.sym2Map e∉Q.edgeFinset)
    (hhost : ∀ e∈U, Disjoint (B (j.sym2Map e)) (T.map j).edgeFinset)
    (hcap : ∀ e∈U,(B (j.sym2Map e) \ Q.edgeFinset).card≤r)
    (hw : ∀ e∈G.edgeSet, 0<w e) (hr : 0<r) (hk : 0<k) (heps : 0≤eps)
    (hn : 2≤Fintype.card V) :
    (∑ e∈U.map j.sym2Map,w e) ≤ 4*(r:ℝ)*
      (extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1))*totalWeight (T.map j) w := by
  have hTG : T≤G.comap j := map_le_iff_le_comap.mp (hmapQ.trans hQG)
  have hTQ : T≤Q.comap j := map_le_iff_le_comap.mp hmapQ
  have hseed : ∀ e∈T.edgeSet, e∈pullEdges j Q.edgeFinset := by
    intro e he
    apply (mem_pullEdges j _ e).mpr
    exact mem_edgeFinset.mpr ((mem_comap_edgeSet j Q e).mp (edgeSet_mono hTQ he))
  have hlocal : ∀ e∈U,(pullEdges j (B (j.sym2Map e))∩U).card≤r := by
    intro e he
    apply le_trans _ (hcap e he)
    apply card_le_card_of_injOn j.sym2Map
    · intro d hd
      obtain ⟨hdB,hdU⟩ := mem_inter.mp hd
      exact mem_sdiff.mpr ⟨(mem_pullEdges j _ d).mp hdB,hUQ d hdU⟩
    · intro a _ b _ hab
      exact j.sym2Map.injective hab
  have hp := full_host_extremal_weight_bound (hB.comap j) hT hTG hseed
    (fun e he => (mem_comap_edgeSet j G e).mpr (hUG e he))
    (fun e he hd => hUQ e he ((mem_pullEdges j _ e).mp hd))
    (fun e he => (disjoint_pullEdges_host j _ T).mpr (hhost e he))
    hlocal (fun e he => hw _ ((mem_comap_edgeSet j G e).mp he)) hr hk heps hn
  rw [mapped_candidate_weight,totalWeight_map_embedding]
  exact hp

/-- The original vertex count bounds every induced host, including empty
candidate sets and singleton hosts. No hidden minimum host size is needed. -/
theorem full_induced_host_extremal_global_order {G Q : SimpleGraph W}
    {T : SimpleGraph V} {w : Sym2 W → ℝ} {eps : ℝ} {f k r : ℕ}
    {B : Sym2 W → Finset (Sym2 W)} (j : V ↪ W)
    (hQG : Q≤G) (hB : BlockingData G Q.edgeFinset w ((1+eps)*(2*k-1)) f B)
    (hT : T.IsTree) (hmapQ : T.map j≤Q) (U : Finset (Sym2 V))
    (hUG : ∀ e∈U, j.sym2Map e∈G.edgeSet)
    (hUQ : ∀ e∈U, j.sym2Map e∉Q.edgeFinset)
    (hhost : ∀ e∈U, Disjoint (B (j.sym2Map e)) (T.map j).edgeFinset)
    (hcap : ∀ e∈U,(B (j.sym2Map e) \ Q.edgeFinset).card≤r)
    (hw : ∀ e∈G.edgeSet, 0<w e) (hr : 0<r) (hk : 0<k) (heps : 0≤eps) :
    (∑ e∈U.map j.sym2Map,w e) ≤ 4*(r:ℝ)*
      (extremalLightness (Fintype.card W) ((1+eps)*(2*k-1)+1))*totalWeight (T.map j) w := by
  have hTw : 0≤totalWeight (T.map j) w := by
    unfold totalWeight
    apply sum_nonneg
    intro e he
    have he' : e ∈ (T.map j).edgeSet := by
      simpa only [mem_edgeFinset] using he
    exact (hw e (edgeSet_mono (hmapQ.trans hQG) he')).le
  by_cases hU : U.Nonempty
  · obtain ⟨e,he⟩ := hU
    obtain ⟨a,b⟩ := e
    have hab : a≠b := by
      intro h
      subst b
      have hh := hUG _ he
      exact G.loopless.irrefl (j a) hh
    have hnV : 2≤Fintype.card V := Nat.succ_le_iff.mpr
      (Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩)
    have hp := full_induced_host_extremal_bound j hQG hB hT hmapQ U hUG hUQ
      hhost hcap hw hr hk heps hnV
    have hmono := corrected_extremalLightness_mono (Fintype.card_le_of_injective j j.injective)
      (threshold_at_least_two heps hk)
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ hTw
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  · have heq : U=∅ := not_nonempty_iff_eq_empty.mp hU
    simp only [heq,map_empty,sum_empty]
    have hL := corrected_extremalLightness_nonneg (Fintype.card W) (threshold_at_least_two heps hk)
    positivity
end LightEFTSpanners

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners
variable {V W J : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
private theorem full_blocking_seed_enumeration {G Q : SimpleGraph W} {w : Sym2 W → ℝ}
    {t : ℝ} {f : ℕ} {B : Sym2 W → Finset (Sym2 W)} (a : Fintype Q.edgeSet)
    (hB : BlockingData G (@SimpleGraph.edgeFinset W Q a) w t f B) :
    BlockingData G (@SimpleGraph.edgeFinset W Q
      (@SimpleGraph.fintypeEdgeSet W Q inferInstance (fun _ _ => Classical.propDecidable _))) w t f B := by
  cases Subsingleton.elim a (@SimpleGraph.fintypeEdgeSet W Q inferInstance
    (fun _ _ => Classical.propDecidable _))
  exact hB

/-- Every sampled host's actually retained greedy graph admits the existing
local girth/pruning/extremal bound on its own genuine vertex domain. -/
theorem full_retained_host_extremal_bound (j : V ↪ W) (T : SimpleGraph V) (hT : T.IsTree)
    (w : Sym2 W → ℝ) (eps : ℝ) (k : ℕ) (hk : 0<k) (heps : 0≤eps)
    (a : J) (S : Finset (Sym2 W)) (rs : List (Sym2 W × Finset J))
    (hs : (rs.map Prod.fst).Pairwise (fun e d => w d≤w e))
    (hn : (rs.map Prod.fst).Nodup)
    (hdis : ∀ e∈rs.map Prod.fst,e∉(T.map j).edgeFinset)
    (hdiag : ∀ e∈rs.map Prod.fst,¬e.IsDiag)
    (himage : ∀ e A,(e,A)∈rs → a∈A → ∃ d,j.sym2Map d=e)
    (hw : ∀ e∈(T.map j).edgeFinset∪(rs.map Prod.fst).toFinset,0<w e) :
    retainedWeight (T.map j).edgeFinset w ((1+eps)*(2*k-1)) a S rs≤
      4*extremalLightness (Fintype.card W) ((1+eps)*(2*k-1)+1)*totalWeight (T.map j) w := by
  classical
  let t : ℝ := (1+eps)*(2*k-1)
  let l := selectedList a S rs
  let E := greedyEdges (T.map j).edgeFinset w t 0 l
  let C := edgeGraph E
  let U := E\(T.map j).edgeFinset
  have hls := selectedList_sublist a S rs
  have hnd : ∀ e∈(T.map j).edgeFinset∪l.toFinset,¬e.IsDiag := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact (T.map j).not_isDiag_of_mem_edgeFinset he
    · exact hdiag e (hls.subset (List.mem_toFinset.mp he))
  have ht : 0≤t+1 := by have hh := threshold_at_least_two heps hk;dsimp [t];linarith
  obtain ⟨B,hB⟩ := greedy_has_blocking (T.map j).edgeFinset w t 0 ht l
    (hs.sublist hls) (hls.nodup hn) (fun e he => hdis e (hls.subset he)) hnd
  have hBC (e) : B e=∅ := card_eq_zero.mp (Nat.le_zero.mp (hB.capped e))
  have hTC : T.map j≤C := by
    have hh := edgeGraph_mono (greedy_seed_subset (T.map j).edgeFinset w t 0 l)
    simpa only [edgeGraph,coe_edgeFinset,fromEdgeSet_edgeSet,C,E] using hh
  have hUC : ∀ e∈U,e∈C.edgeSet := by
    intro e he
    have heE := (mem_sdiff.mp he).1
    exact (mem_edgeGraph E e).mpr ⟨heE,hnd e (greedy_subset _ _ _ _ _ heE)⟩
  have hUmap : (pullEdges j U).map j.sym2Map=U := by
    ext e
    constructor
    · rintro he
      obtain ⟨d,hd,rfl⟩ := mem_map.mp he
      exact (mem_pullEdges j U d).mp hd
    · intro he
      obtain ⟨heE,heT⟩ := mem_sdiff.mp he
      have hel := List.mem_toFinset.mp ((mem_union.mp (greedy_subset _ _ _ _ _ heE)).resolve_left heT)
      obtain ⟨A,hA,ha⟩ := selectedList_record a S rs hel
      obtain ⟨d,rfl⟩ := himage e A hA ha
      exact mem_map.mpr ⟨d,(mem_pullEdges j U d).mpr he,rfl⟩
  have hwC : ∀ e∈C.edgeSet,0<w e := by
    intro e he
    rcases mem_union.mp (greedy_subset _ _ _ _ _ ((mem_edgeGraph E e).mp he).1) with he | he
    · exact hw e (mem_union_left _ he)
    · exact hw e (mem_union_right _ (List.mem_toFinset.mpr (hls.subset (List.mem_toFinset.mp he))))
  have hp := full_induced_host_extremal_global_order (f:=0) (r:=1) (G:=C) (Q:=T.map j) (T:=T) (w:=w) (eps:=eps) (k:=k) j hTC
    (full_blocking_seed_enumeration _ hB) hT (le_refl (T.map j))
    (pullEdges j U) (fun e he => hUC _ ((mem_pullEdges j U e).mp he))
    (fun e he => by simpa only [mem_edgeFinset] using (mem_sdiff.mp ((mem_pullEdges j U e).mp he)).2)
    (fun e _ => by simp [hBC]) (fun e _ => by simp [hBC]) hwC (by decide) hk heps
  simpa only [hUmap,Nat.cast_one,mul_one,retainedWeight,U,E,l,t] using hp
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners
variable {V W J : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
attribute [local instance] Classical.propDecidable

/-- The actual accepted-host history has a bounded assigned weight. Its
probability lower bound and an extremal retained sample are both constructed. -/
theorem full_assigned_host_extremal_bound (j : V ↪ W) (T : SimpleGraph V) (hT : T.IsTree)
    (Q : Finset (Sym2 W)) (w : Sym2 W → ℝ) (eps : ℝ) (k f h : ℕ)
    (hk : 0<k) (heps : 0≤eps) (hf : 2≤f)
    (eligible : Sym2 W → Finset J) (host : J → Finset (Sym2 W))
    (a : J) (hhost : host a=(T.map j).edgeFinset) (hTQ : host a⊆Q)
    (rs : List (Sym2 W × Finset J))
    (hs : (rs.map Prod.fst).Pairwise (fun e d => w d≤w e))
    (hn : (rs.map Prod.fst).Nodup) (hdis : ∀ e∈rs.map Prod.fst,e∉Q)
    (hdiag : ∀ e∈rs.map Prod.fst,¬e.IsDiag)
    (himage : ∀ e A,(e,A)∈rs → a∈A → ∃ d,j.sym2Map d=e)
    (hw : ∀ e∈Q∪(rs.map Prod.fst).toFinset,0<w e)
    (hgood : ApprovedHistory Q w ((1+eps)*(2*k-1)) f h eligible host rs) :
    assignedWeight w a rs≤64*(f:ℝ)*
      extremalLightness (Fintype.card W) ((1+eps)*(2*k-1)+1)*totalWeight (T.map j) w := by
  obtain ⟨S,_,hS⟩ := exists_heavy_retained_host_sample Q w ((1+eps)*(2*k-1)) f h
    eligible host rs a hf hTQ hn hdis
    (fun e he => (hw e (mem_union_right _ (List.mem_toFinset.mpr he))).le) hgood
  rw [hhost] at hS
  have hp := full_retained_host_extremal_bound j T hT w eps k hk heps a S rs hs hn
    (fun e he hmem => hdis e he (hTQ (hhost.symm ▸ hmem))) hdiag himage
    (fun e he => hw e (mem_union.mp he |>.elim
      (fun he => mem_union_left _ (hTQ (hhost.symm ▸ he))) (mem_union_right _)))
  have hh := (div_le_iff₀ (show (0:ℝ)<16*(f:ℝ) by positivity)).mp (hS.trans hp)
  nlinarith
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {A : I → Type*} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
attribute [local instance] Classical.propDecidable

omit [DecidableEq V] in
private theorem full_aux_weight_eq_edge_sum (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (a : Fintype G.edgeSet) : totalWeight G w=∑ e∈@SimpleGraph.edgeFinset V G a,w e := by
  unfold totalWeight
  have hh (a b : Fintype G.edgeSet) :
      (∑ e∈@SimpleGraph.edgeFinset V G a,w e)=∑ e∈@SimpleGraph.edgeFinset V G b,w e := by
    cases Subsingleton.elim a b;rfl
  exact hh _ _

/-- The actual accepted voting history is charged to genuine embedded tree
hosts. Every original host edge is charged at most twice. -/
theorem full_voting_subtree_weight (Q : SimpleGraph V) (w : Sym2 V → ℝ) (eps : ℝ) (k f h : ℕ)
    (hk : 0<k) (heps : 0≤eps) (hf : 2≤f)
    (indices : Finset I) (j : ∀ i,A i ↪ V) (T : ∀ i,SimpleGraph (A i))
    (eligible : Sym2 V → Finset I) (rs : List (Sym2 V × Finset I))
    (htree : ∀ i∈indices,(T i).IsTree) (htreeQ : ∀ i∈indices,(T i).map (j i)≤Q)
    (hsub : ∀ e∈rs.map Prod.fst,eligible e⊆indices)
    (himage : ∀ e∈rs.map Prod.fst,∀ i∈eligible e,∃ d,(j i).sym2Map d=e)
    (hcong : ∀ e∈Q.edgeFinset,
      (hosts indices (fun i => ((T i).map (j i)).edgeFinset) e).card≤2)
    (hs : (rs.map Prod.fst).Pairwise (fun e d => w d≤w e))
    (hn : (rs.map Prod.fst).Nodup) (hdis : ∀ e∈rs.map Prod.fst,e∉Q.edgeFinset)
    (hdiag : ∀ e∈rs.map Prod.fst,¬e.IsDiag)
    (hw : ∀ e∈Q.edgeFinset∪(rs.map Prod.fst).toFinset,0<w e)
    (hg : ApprovedHistory Q.edgeFinset w ((1+eps)*(2*k-1)) f h eligible
      (fun i => ((T i).map (j i)).edgeFinset) rs) :
    (h:ℝ)*(rs.map (fun r => w r.1)).sum≤128*(f:ℝ)*
      extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)*totalWeight Q w := by
  let L := extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)
  have hL : 0≤L := corrected_extremalLightness_nonneg _ (threshold_at_least_two heps hk)
  have hmult := voting_weight_incidence Q.edgeFinset w ((1+eps)*(2*k-1)) f h eligible
    (fun i => ((T i).map (j i)).edgeFinset) indices rs hsub
    (fun e he => (hw e (mem_union_right _ (List.mem_toFinset.mpr he))).le) hg
  have hper : (∑ i∈indices,assignedWeight w i rs)≤
      64*(f:ℝ)*L*(∑ i∈indices,totalWeight ((T i).map (j i)) w) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply full_assigned_host_extremal_bound (j i) (T i) (htree i hi) Q.edgeFinset w eps k f h
      hk heps hf eligible (fun i => ((T i).map (j i)).edgeFinset) i rfl
      (edgeFinset_mono (htreeQ i hi)) rs hs hn hdis hdiag ?_ hw hg
    intro e B he hiB
    exact himage e (List.mem_map.mpr ⟨(e,B),he,rfl⟩) i ((approved_record hg he).1 hiB)
  have htreeSub : ∀ i∈indices,((T i).map (j i)).edgeFinset⊆Q.edgeFinset :=
    fun i hi => edgeFinset_mono (htreeQ i hi)
  have htinc := weighted_incidence indices Q.edgeFinset
    (fun i => ((T i).map (j i)).edgeFinset) w htreeSub
  have htw : (∑ i∈indices,totalWeight ((T i).map (j i)) w)≤2*totalWeight Q w := by
    have heq : (∑ i∈indices,totalWeight ((T i).map (j i)) w)=
        ∑ i∈indices,∑ e∈((T i).map (j i)).edgeFinset,w e := by
      apply sum_congr rfl;intro i _;exact full_aux_weight_eq_edge_sum _ w _
    rw [heq,full_aux_weight_eq_edge_sum Q w _,htinc,mul_sum]
    apply sum_le_sum
    intro e he
    have hc : ((hosts indices (fun i => ((T i).map (j i)).edgeFinset) e).card:ℝ)≤2 := by
      exact_mod_cast hcong e he
    exact mul_le_mul_of_nonneg_right hc (hw e (mem_union_left _ he)).le
  have hz := mul_le_mul_of_nonneg_left htw (show (0:ℝ)≤64*(f:ℝ)*L by positivity)
  exact (hmult.trans hper).trans (by nlinarith)
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {A : I → Type*} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
attribute [local instance] Classical.propDecidable

theorem full_voting_output_weight_bound (G Q : SimpleGraph V) (hQ : Q≤G)
    (w : Sym2 V → ℝ) (eps : ℝ) (k f h : ℕ) (hk : 0<k) (heps : 0≤eps) (hf : 2≤f) (hh : 0<h)
    (indices : Finset I) (j : ∀ i,A i ↪ V) (T : ∀ i,SimpleGraph (A i))
    (eligible : Sym2 V → Finset I) (tape : Tape V I)
    (htree : ∀ i∈indices,(T i).IsTree) (htreeQ : ∀ i∈indices,(T i).map (j i)≤Q)
    (hsub : ∀ e∈G.edgeFinset\Q.edgeFinset,eligible e⊆indices)
    (himage : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ i∈eligible e,∃ d,(j i).sym2Map d=e)
    (hcong : ∀ e∈Q.edgeFinset,
      (hosts indices (fun i => ((T i).map (j i)).edgeFinset) e).card≤2)
    (hw : ∀ e∈G.edgeSet,0<w e)
    (hacc : AccurateTrace Q.edgeFinset w ((1+eps)*(2*k-1)) f eligible
      (fun i => ((T i).map (j i)).edgeFinset) tape h (input G Q w)) :
    totalWeight (output G Q w ((1+eps)*(2*k-1)) eligible
      (fun i => ((T i).map (j i)).edgeFinset) tape h) w≤
      (1+128*(f:ℝ)*extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)/h)*totalWeight Q w := by
  let rs := history Q.edgeFinset w ((1+eps)*(2*k-1)) eligible
    (fun i => ((T i).map (j i)).edgeFinset) tape h (input G Q w)
  have hsl := history_sublist Q.edgeFinset w ((1+eps)*(2*k-1)) eligible
    (fun i => ((T i).map (j i)).edgeFinset) tape h (input G Q w)
  have hin (e) (he : e∈rs.map Prod.fst) : e∈G.edgeFinset\Q.edgeFinset :=
    mem_sdiff.mpr ((mem_input G Q w e).mp (hsl.subset he))
  have hnd := hsl.nodup (input_nodup G Q w)
  have hdi (e) (he : e∈rs.map Prod.fst) : ¬e.IsDiag :=
    G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp (hin e he)).1
  have hdis (e) (he : e∈rs.map Prod.fst) : e∉Q.edgeFinset := (mem_sdiff.mp (hin e he)).2
  have hg := history_approved Q.edgeFinset w ((1+eps)*(2*k-1)) f h eligible
    (fun i => ((T i).map (j i)).edgeFinset) tape (input G Q w) hacc
  have hb := full_voting_subtree_weight Q w eps k f h hk heps hf indices j T eligible rs htree htreeQ
    (fun e he => hsub e (hin e he)) (fun e he => himage e (hin e he)) hcong
    ((input_sorted G Q w).sublist hsl) hnd hdis hdi
    (by
      intro e he
      rcases mem_union.mp he with he | he
      · exact hw e (edgeSet_mono hQ (mem_edgeFinset.mp he))
      · exact hw e (mem_edgeFinset.mp (mem_sdiff.mp (hin e (List.mem_toFinset.mp he))).1)) hg
  have hweight : totalWeight (output G Q w ((1+eps)*(2*k-1)) eligible
      (fun i => ((T i).map (j i)).edgeFinset) tape h) w=
      totalWeight Q w+(rs.map (fun r => w r.1)).sum := by
    rw [output,history_edges,seed_union_list_weight _ _ _ hnd hdis hdi]
    simp only [List.map_map,Function.comp_def,rs]
  rw [hweight]
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  have hb' : (rs.map (fun r => w r.1)).sum≤
      (128*(f:ℝ)*extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)*totalWeight Q w)/(h:ℝ) :=
    (le_div_iff₀ hr).mpr (by nlinarith [hb])
  calc
    _ ≤ totalWeight Q w+(128*(f:ℝ)*extremalLightness (Fintype.card V)
      ((1+eps)*(2*k-1)+1)*totalWeight Q w)/(h:ℝ) := add_le_add (le_refl _) hb'
    _ = _ := by ring
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]
attribute [local instance] Classical.propDecidable

 theorem full_positive_output (G Q : SimpleGraph V) (hQ : Q≤G)
    (w : Sym2 V → ℝ) (t : ℝ) (f h : ℕ)
    (eligible : Sym2 V → Finset J) (host : J → Finset (Sym2 V)) (tape : Tape V J)
    (hf : 0<f) (ht : 1≤t) (hw : ∀ e,0≤w e)
    (hhost : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ j∈eligible e,host j⊆Q.edgeFinset)
    (hcount : ∀ e∈G.edgeFinset\Q.edgeFinset,2*f+h≤(eligible e).card)
    (hcong : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ d,(hosts (eligible e) host d).card≤2)
    (hacc : AccurateTrace Q.edgeFinset w t (max 2 f) eligible host tape h (input G Q w)) :
    IsEFTSpanner G (output G Q w t eligible host tape h) w t f := by
  rcases (show f=1 ∨ 2≤f by omega) with rfl|hf2
  · have hcount' : ∀ e∈G.edgeFinset\Q.edgeFinset,2+h≤(eligible e).card := by simpa using hcount
    have hgraph : edgeGraph (Q.edgeFinset∪(input G Q w).toFinset)=G := by
      apply SimpleGraph.edgeSet_injective
      ext e
      simp only [mem_edgeGraph,mem_union,List.mem_toFinset,mem_input,mem_edgeFinset]
      constructor
      · rintro ⟨he,_⟩
        rcases he with he | ⟨he,_⟩
        · exact SimpleGraph.edgeSet_mono hQ he
        · exact he
      · intro he
        refine ⟨?_,G.not_isDiag_of_mem_edgeSet he⟩
        by_cases heQ : e∈Q.edgeSet
        · exact Or.inl heQ
        · exact Or.inr ⟨he,heQ⟩
    have hin : ∀ e∈input G Q w,e∈G.edgeFinset\Q.edgeFinset := by
      intro e he
      exact mem_sdiff.mpr ((mem_input G Q w e).mp he)
    have h := one_edges_isEFTSpanner Q.edgeFinset w t 2 h eligible host tape (by decide) ht hw
      (input G Q w) (fun e he => G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp (hin e he)).1)
      (fun e he => hhost e (hin e he)) (fun e he => hcount' e (hin e he))
      (fun e he => hcong e (hin e he)) hacc
    simpa only [hgraph,output] using h
  · rw [max_eq_right hf2] at hacc
    exact output_isEFTSpanner G Q hQ w t f h eligible host tape hf2 ht hw hhost hcount hcong hacc
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- The same actual sampled-voting output is correct and light on its reached-
state accuracy event. All packing and tree-host premises are constructed from
an actual seed preserver. No supplied lightness or probability oracle occurs. -/
theorem full_exists_constructed_voting_weight {G Q : SimpleGraph V} {q f h : ℕ}
    (hQ : IsFTConnectivityPreserver G Q q) (hbudget : 2*f+h≤q+1)
    (w : Sym2 V → ℝ) (eps : ℝ) (k : ℕ) (hf : 0<f) (hh : 0<h) (hk : 0<k) (heps : 0≤eps)
    (hw : ∀ e,0≤w e) (hwpos : ∀ e∈G.edgeSet,0<w e) :
    ∃ F : Fin (q+1) → SimpleGraph V,
      (∀ i,F i≤Q ∧ (F i).IsAcyclic) ∧
      ∀ tape : Tape V (ForestComponentIndex F),
        AccurateTrace Q.edgeFinset w ((1+eps)*(2*k-1)) (max 2 f)
          (componentEligible univ F) (componentHost F) tape h (input G Q w) →
        IsEFTSpanner G (output G Q w ((1+eps)*(2*k-1))
          (componentEligible univ F) (componentHost F) tape h) w ((1+eps)*(2*k-1)) f ∧
        totalWeight (output G Q w ((1+eps)*(2*k-1))
          (componentEligible univ F) (componentHost F) tape h) w≤
          (1+128*((max 2 f:ℕ):ℝ)*extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)/h)*totalWeight Q w := by
  classical
  obtain ⟨F,hF,hcount,hsub,hcong⟩ := exists_voting_forest_hosts hQ
  refine ⟨F,hF,?_⟩
  intro tape hacc
  have ht : 1≤(1+eps)*(2*(k:ℝ)-1) := by
    have hh := threshold_at_least_two heps hk;linarith
  constructor
  · apply full_positive_output G Q hQ.1 w ((1+eps)*(2*k-1)) f h
      (componentEligible univ F) (componentHost F) tape hf ht hw
      (fun e _ => hsub e) (fun e he => hbudget.trans (hcount e he))
      (fun e _ => hcong e) hacc
  · let A : ForestComponentIndex F → Type _ := fun p => p.2
    let j : ∀ p,A p ↪ V := fun p => componentEmbedding (F p.1) p.2
    let T : ∀ p,SimpleGraph (A p) := fun p => p.2.toSimpleGraph
    apply full_voting_output_weight_bound G Q hQ.1 w eps k (max 2 f) h hk heps (le_max_left _ _) hh
      (forestComponentIndices univ F) j T (componentEligible univ F) tape
      (fun p _ => component_isTree (hF p.1).2 p.2)
      (fun p _ => (component_tree_le (F p.1) p.2).trans (hF p.1).1)
      (fun _ _ => filter_subset _ _) (fun _ _ p hp => (mem_filter.mp hp).2)
      (fun d _ => component_full_congestion univ F hcong d) hwpos hacc
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset FiniteProbability LightSpanners
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- Correctness and undivided output weight for every actual seed preserver.
The independent sample law supplies the reached-state accuracy event. -/
theorem full_exists_seed_high_probability {G Q : SimpleGraph V}
    (w : Sym2 V → ℝ) (q f h k s : ℕ) (eps : ℝ)
    (hQ : IsFTConnectivityPreserver G Q q) (hbudget : 2*f+h≤q+1)
    (hf : 0<f) (hh : 0<h) (hk : 0<k) (heps : 0≤eps)
    (hw : ∀ e,0≤w e) (hwpos : ∀ e∈G.edgeSet,0<w e) :
    ∃ F : Fin (q+1) → SimpleGraph V,
      (∀ i,F i≤Q ∧ (F i).IsAcyclic) ∧
      (executionLaw (V:=V) (J:=ForestComponentIndex F) (max 2 f) (le_max_left _ _)
        (repetitionCount (Fintype.card V) s) (input G Q w)).prob (fun a => ¬(
          IsEFTSpanner G (output G Q w ((1+eps)*(2*k-1))
            (componentEligible univ F) (componentHost F) (assignmentTape a) h)
            w ((1+eps)*(2*k-1)) f ∧
          totalWeight (output G Q w ((1+eps)*(2*k-1))
            (componentEligible univ F) (componentHost F) (assignmentTape a) h) w≤
            (1+128*((max 2 f:ℕ):ℝ)*extremalLightness (Fintype.card V)
              ((1+eps)*(2*k-1)+1)/h)*totalWeight Q w)) ≤ ((Fintype.card V:ℝ)^s)⁻¹ := by
  obtain ⟨F,hF,hgood⟩ := full_exists_constructed_voting_weight hQ hbudget w eps k hf hh hk heps hw hwpos
  refine ⟨F,hF,?_⟩
  apply le_trans (Law.prob_mono _ (fun a hbad hacc => hbad (hgood (assignmentTape a) hacc)))
  exact constructed_inaccurate_probability G Q w _ q (max 2 f) h s (le_max_left _ _) hQ F

/-- A supplied two-approximate q-fault preserver yields the corrected
baseline 2 and the charged coefficient 256 against an internally attained
minimum preserver. No statistical accuracy or desired output bound is assumed. -/
theorem full_exists_two_approximate_seed_high_probability (G Q : SimpleGraph V)
    (w : Sym2 V → ℝ) (q f h k s : ℕ) (eps : ℝ)
    (hQ : IsFTConnectivityPreserver G Q q)
    (happrox : ∀ R,IsMinimumFTPreserver G R w q → totalWeight Q w≤2*totalWeight R w)
    (hbudget : 2*f+h≤q+1) (hf : 0<f) (hh : 0<h) (hk : 0<k) (heps : 0≤eps)
    (hw : ∀ e,0≤w e) (hwpos : ∀ e∈G.edgeSet,0<w e) :
    ∃ R : SimpleGraph V,IsMinimumFTPreserver G R w q ∧
      ∃ F : Fin (q+1) → SimpleGraph V,
        (∀ i,F i≤Q ∧ (F i).IsAcyclic) ∧
        (executionLaw (V:=V) (J:=ForestComponentIndex F) (max 2 f) (le_max_left _ _)
          (repetitionCount (Fintype.card V) s) (input G Q w)).prob (fun a => ¬(
            IsEFTSpanner G (output G Q w ((1+eps)*(2*k-1))
              (componentEligible univ F) (componentHost F) (assignmentTape a) h)
              w ((1+eps)*(2*k-1)) f ∧
            competitiveLightness (output G Q w ((1+eps)*(2*k-1))
              (componentEligible univ F) (componentHost F) (assignmentTape a) h) R w≤
              2+256*((max 2 f:ℕ):ℝ)*extremalLightness (Fintype.card V)
                ((1+eps)*(2*k-1)+1)/h)) ≤ ((Fintype.card V:ℝ)^s)⁻¹ := by
  obtain ⟨R,hR⟩ := exists_minimum_preserver G w q
  obtain ⟨F,hF,hprob⟩ := full_exists_seed_high_probability w q f h k s eps hQ
    hbudget hf hh hk heps hw hwpos
  refine ⟨R,hR,F,hF,?_⟩
  apply (Law.prob_mono _ ?_).trans hprob
  intro a hbad hgood
  apply hbad
  refine ⟨hgood.1,?_⟩
  have hL := corrected_extremalLightness_nonneg (Fintype.card V) (threshold_at_least_two heps hk)
  have hC : 0≤1+128*((max 2 f:ℕ):ℝ)*extremalLightness (Fintype.card V)
      ((1+eps)*(2*k-1)+1)/h := by positivity
  by_cases hz : totalWeight R w=0
  · simp only [competitiveLightness,hz,div_zero]
    positivity
  · have hn : 0≤totalWeight R w := by
      unfold totalWeight
      exact sum_nonneg (fun e _ => hw e)
    have hp : 0<totalWeight R w := lt_of_le_of_ne hn (Ne.symm hz)
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (1+128*((max 2 f:ℕ):ℝ)*extremalLightness (Fintype.card V)
          ((1+eps)*(2*k-1)+1)/h)*totalWeight Q w := hgood.2
      _ ≤ (1+128*((max 2 f:ℕ):ℝ)*extremalLightness (Fintype.card V)
          ((1+eps)*(2*k-1)+1)/h)*(2*totalWeight R w) :=
        mul_le_mul_of_nonneg_left (happrox R hR) hC
      _ = _ := by ring

end LightEFTSpanners.CorrectedVoting

