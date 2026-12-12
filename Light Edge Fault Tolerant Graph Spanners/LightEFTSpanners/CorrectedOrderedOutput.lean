import LightEFTSpanners.CorrectedRawGraph
import LightEFTSpanners.CorrectedVotingOutputWeight

/-! Reprove the two good-event implications for any certified schedule.
The controller below is exactly CorrectedVoting.edges. Only the supplied
order changes. No confluence claim about equal weights is needed. -/
namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]
attribute [local instance] Classical.propDecidable

noncomputable def orderedOutput (l : List (Sym2 V)) (Q : SimpleGraph V) (w : Sym2 V → ℝ)
    (t : ℝ) (eligible : Sym2 V → Finset J) (host : J → Finset (Sym2 V))
    (tape : Tape V J) (h : ℕ) : SimpleGraph V :=
  edgeGraph (edges Q.edgeFinset w t eligible host tape h l)

theorem ordered_correct (G Q : SimpleGraph V) (hQ : Q≤G)
    (w : Sym2 V → ℝ) (t : ℝ) (f h : ℕ)
    (eligible : Sym2 V → Finset J) (host : J → Finset (Sym2 V)) (tape : Tape V J)
    {l : List (Sym2 V)} (hl : Raw.Schedule G Q w l)
    (hf : 2≤f) (ht : 1≤t) (hw : ∀ e,0≤w e)
    (hhost : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ j∈eligible e,host j⊆Q.edgeFinset)
    (hcount : ∀ e∈G.edgeFinset\Q.edgeFinset,2*f+h≤(eligible e).card)
    (hcong : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ d,(hosts (eligible e) host d).card≤2)
    (hacc : AccurateTrace Q.edgeFinset w t f eligible host tape h l) :
    IsEFTSpanner G (orderedOutput l Q w t eligible host tape h) w t f := by
  have hgraph : edgeGraph (Q.edgeFinset∪l.toFinset)=G := by
    apply SimpleGraph.edgeSet_injective
    ext e
    simp only [mem_edgeGraph,mem_union,List.mem_toFinset,hl.mem,mem_edgeFinset]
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
  have hin : ∀ e∈l,e∈G.edgeFinset\Q.edgeFinset := by
    intro e he
    exact mem_sdiff.mpr ((hl.mem e).mp he)
  have h := edges_isEFTSpanner Q.edgeFinset w t f h eligible host tape hf ht hw
    l (fun e he => G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp (hin e he)).1)
    (fun e he => hhost e (hin e he)) (fun e he => hcount e (hin e he))
    (fun e he => hcong e (hin e he)) hacc
  simpa only [hgraph,orderedOutput] using h

variable {I : Type*} [DecidableEq I]
variable {A : I → Type*} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]

theorem ordered_weight (G Q : SimpleGraph V) (hQ : Q≤G)
    (w : Sym2 V → ℝ) (eps : ℝ) (k f h : ℕ) (hk : 0<k) (heps : 0<eps) (hf : 2≤f) (hh : 0<h)
    (indices : Finset I) (j : ∀ i,A i ↪ V) (T : ∀ i,SimpleGraph (A i))
    (eligible : Sym2 V → Finset I) (tape : Tape V I)
    (htree : ∀ i∈indices,(T i).IsTree) (htreeQ : ∀ i∈indices,(T i).map (j i)≤Q)
    (hsub : ∀ e∈G.edgeFinset\Q.edgeFinset,eligible e⊆indices)
    (himage : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ i∈eligible e,∃ d,(j i).sym2Map d=e)
    (hcong : ∀ e∈Q.edgeFinset,
      (hosts indices (fun i => ((T i).map (j i)).edgeFinset) e).card≤2)
    {l : List (Sym2 V)} (hl : Raw.Schedule G Q w l)
    (hw : ∀ e∈G.edgeSet,0<w e)
    (hacc : AccurateTrace Q.edgeFinset w ((1+eps)*(2*k-1)) f eligible
      (fun i => ((T i).map (j i)).edgeFinset) tape h l) :
    totalWeight (orderedOutput l Q w ((1+eps)*(2*k-1)) eligible
      (fun i => ((T i).map (j i)).edgeFinset) tape h) w≤
      (1+128*(f:ℝ)*extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)/h)*totalWeight Q w := by
  let rs := history Q.edgeFinset w ((1+eps)*(2*k-1)) eligible
    (fun i => ((T i).map (j i)).edgeFinset) tape h l
  have hsl := history_sublist Q.edgeFinset w ((1+eps)*(2*k-1)) eligible
    (fun i => ((T i).map (j i)).edgeFinset) tape h l
  have hin (e) (he : e∈rs.map Prod.fst) : e∈G.edgeFinset\Q.edgeFinset :=
    mem_sdiff.mpr ((hl.mem e).mp (hsl.subset he))
  have hnd := hsl.nodup hl.nodup
  have hdi (e) (he : e∈rs.map Prod.fst) : ¬e.IsDiag :=
    G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp (hin e he)).1
  have hdis (e) (he : e∈rs.map Prod.fst) : e∉Q.edgeFinset := (mem_sdiff.mp (hin e he)).2
  have hg := history_approved Q.edgeFinset w ((1+eps)*(2*k-1)) f h eligible
    (fun i => ((T i).map (j i)).edgeFinset) tape l hacc
  have hb := voting_subtree_weight Q w eps k f h hk heps hf indices j T eligible rs htree htreeQ
    (fun e he => hsub e (hin e he)) (fun e he => himage e (hin e he)) hcong
    (hl.sorted.sublist hsl) hnd hdis hdi
    (by
      intro e he
      rcases mem_union.mp he with he | he
      · exact hw e (edgeSet_mono hQ (mem_edgeFinset.mp he))
      · exact hw e (mem_edgeFinset.mp (mem_sdiff.mp (hin e (List.mem_toFinset.mp he))).1)) hg
  have hweight : totalWeight (orderedOutput l Q w ((1+eps)*(2*k-1)) eligible
      (fun i => ((T i).map (j i)).edgeFinset) tape h) w=
      totalWeight Q w+(rs.map (fun r => w r.1)).sum := by
    rw [orderedOutput,history_edges,seed_union_list_weight _ _ _ hnd hdis hdi]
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
