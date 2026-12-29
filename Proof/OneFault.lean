import LightEFTSpanners.CorrectedTheorem13Runtime

/-! One-fault specialization of the corrected proofs at 013fcd1d.
The graph's fault tolerance is one throughout. The denominator rateDen ≥ 2 controls
only sampling and its cost. One failed edge hits at most two hosts. Thus we
require 2+h eligible hosts even when d=2, preserving the comparison budget.
The base execution, concentration and charging lemmas are reused unmodified. -/
namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V J : Type*} [DecidableEq V] [DecidableEq J]
attribute [local instance] Classical.propDecidable
theorem one_fault_witness_forces_votes (Q E : Finset (Sym2 V)) (w : Sym2 V → ℝ)
    (t : ℝ) (rateDen h : ℕ) (eligible : Sym2 V → Finset J)
    (host : J → Finset (Sym2 V)) (tape : Tape V J) (e : Sym2 V)
    (hf : 2≤rateDen) (hQE : Q⊆E)
    (hhost : ∀ j∈eligible e,host j⊆Q)
    (hcount : 2+h≤(eligible e).card)
    (hcong : ∀ d,(hosts (eligible e) host d).card≤2)
    (hacc : ∀ j∈eligible e,|estimate Q E (host j) w t e (tape E e j)-
      testProbability Q E (host j) w t rateDen e|≤1/16)
    (hbad : ¬FTCovered (edgeGraph E) w t 1 e) :
    h≤(votes Q w t eligible host tape E e).card := by
  classical
  simp only [FTCovered,not_forall] at hbad
  obtain ⟨F,hF,_,hbadF⟩ := hbad
  have hh := two_congestion_hosts (eligible e) host F 1 h hcount hF (fun d _ => hcong d)
  apply hh.trans
  apply card_le_card
  intro j hj
  obtain ⟨hj,hdis⟩ := mem_filter.mp hj
  apply mem_filter.mpr
  refine ⟨hj,?_⟩
  apply CorrectedSampling.accepts_required_edge
  · exact fault_witness_testProbability Q E (host j) F w t rateDen e hf (hF.trans (by omega))
      ((hhost j hj).trans hQE) hdis hbadF
  · exact hacc j hj
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V J : Type*} [DecidableEq V] [DecidableEq J]
attribute [local instance] Classical.propDecidable
theorem one_edges_covered (Q : Finset (Sym2 V)) (w : Sym2 V → ℝ) (t : ℝ)
    (rateDen h : ℕ) (eligible : Sym2 V → Finset J) (host : J → Finset (Sym2 V))
    (tape : Tape V J) (hf : 2≤rateDen) (ht : 1≤t) (hw : ∀ e,0≤w e)
    (l : List (Sym2 V)) (hl : ∀ e∈l,¬e.IsDiag)
    (hhost : ∀ e∈l,∀ j∈eligible e,host j⊆Q)
    (hcount : ∀ e∈l,2+h≤(eligible e).card)
    (hcong : ∀ e∈l,∀ d,(hosts (eligible e) host d).card≤2)
    (hacc : AccurateTrace Q w t rateDen eligible host tape h l) :
    ∀ e∈l,FTCovered (edgeGraph (edges Q w t eligible host tape h l)) w t 1 e := by
  induction l with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hprev,hcur⟩ := hacc
    have htail (d) (hd : d∈es) : d∈e::es := List.mem_cons_of_mem e hd
    have hi := ih (fun d hd => hl d (htail d hd))
      (fun d hd => hhost d (htail d hd)) (fun d hd => hcount d (htail d hd))
      (fun d hd => hcong d (htail d hd)) hprev
    intro d hd
    simp only [edges]
    split_ifs with hvote
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact ftCovered_of_mem ht hw ((mem_edgeGraph _ _).mpr
          ⟨mem_insert_self _ _,hl d (by simp)⟩)
      · exact ftCovered_mono (edgeGraph_mono (subset_insert _ _)) (hi d hd)
    · rcases List.mem_cons.mp hd with rfl | hd
      · by_contra hb
        exact hvote (one_fault_witness_forces_votes Q (edges Q w t eligible host tape h es)
          w t rateDen h eligible host tape d hf (seed_subset Q w t eligible host tape h es)
          (hhost d (by simp)) (hcount d (by simp)) (hcong d (by simp)) hcur hb)
      · exact hi d hd

 theorem one_edges_isEFTSpanner (Q : Finset (Sym2 V)) (w : Sym2 V → ℝ) (t : ℝ)
    (rateDen h : ℕ) (eligible : Sym2 V → Finset J) (host : J → Finset (Sym2 V))
    (tape : Tape V J) (hf : 2≤rateDen) (ht : 1≤t) (hw : ∀ e,0≤w e)
    (l : List (Sym2 V)) (hl : ∀ e∈l,¬e.IsDiag)
    (hhost : ∀ e∈l,∀ j∈eligible e,host j⊆Q)
    (hcount : ∀ e∈l,2+h≤(eligible e).card)
    (hcong : ∀ e∈l,∀ d,(hosts (eligible e) host d).card≤2)
    (hacc : AccurateTrace Q w t rateDen eligible host tape h l) :
    IsEFTSpanner (edgeGraph (Q∪l.toFinset))
      (edgeGraph (edges Q w t eligible host tape h l)) w t 1 := by
  apply ftCovered_edges_spanner (edgeGraph_mono (subset_input Q w t eligible host tape h l))
  intro e he
  obtain ⟨he,hn⟩ := (mem_edgeGraph _ _).mp he
  rcases mem_union.mp he with he | he
  · exact ftCovered_of_mem ht hw ((mem_edgeGraph _ _).mpr
      ⟨seed_subset Q w t eligible host tape h l he,hn⟩)
  · exact one_edges_covered Q w t rateDen h eligible host tape hf ht hw l hl hhost hcount hcong hacc
      e (List.mem_toFinset.mp he)
end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting
variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]
attribute [local instance] Classical.propDecidable
theorem one_ordered_correct (G Q : SimpleGraph V) (hQ : Q≤G)
    (w : Sym2 V → ℝ) (t : ℝ) (rateDen h : ℕ)
    (eligible : Sym2 V → Finset J) (host : J → Finset (Sym2 V)) (tape : Tape V J)
    {l : List (Sym2 V)} (hl : Raw.Schedule G Q w l)
    (hf : 2≤rateDen) (ht : 1≤t) (hw : ∀ e,0≤w e)
    (hhost : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ j∈eligible e,host j⊆Q.edgeFinset)
    (hcount : ∀ e∈G.edgeFinset\Q.edgeFinset,2+h≤(eligible e).card)
    (hcong : ∀ e∈G.edgeFinset\Q.edgeFinset,∀ d,(hosts (eligible e) host d).card≤2)
    (hacc : AccurateTrace Q.edgeFinset w t rateDen eligible host tape h l) :
    IsEFTSpanner G (orderedOutput l Q w t eligible host tape h) w t 1 := by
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
  have h := one_edges_isEFTSpanner Q.edgeFinset w t rateDen h eligible host tape hf ht hw
    l (fun e he => G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp (hin e he)).1)
    (fun e he => hhost e (hin e he)) (fun e he => hcount e (hin e he))
    (fun e he => hcong e (hin e he)) hacc
  simpa only [hgraph,orderedOutput] using h

end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting ParallelSubdivision EvenSplitting
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable
variable {G Q : SimpleGraph V} {q : ℕ} {F : Fin (q+1) → SimpleGraph V}
theorem one_ordered_good {rateDen h : ℕ} (hQ : IsFTConnectivityPreserver G Q q)
    (hp : Packing G Q F) (hbudget : 2+h≤q+1)
    (w : Sym2 V → ℝ) (eps : ℝ) (k : ℕ) (hf : 2≤rateDen) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (hw : ∀ e,0≤w e) (hwpos : ∀ e∈G.edgeSet,0<w e)
    {l : List (Sym2 V)} (hl : Raw.Schedule G Q w l)
    (tape : Tape V (ForestComponentIndex F))
    (hacc : AccurateTrace Q.edgeFinset w ((1+eps)*(2*k-1)) rateDen
      (componentEligible univ F) (componentHost F) tape h l) :
    let H := orderedOutput l Q w ((1+eps)*(2*k-1)) (componentEligible univ F)
      (componentHost F) tape h
    IsEFTSpanner G H w ((1+eps)*(2*k-1)) 1 ∧
    totalWeight H w ≤
      (1+128*(rateDen:ℝ)*extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)/h)*totalWeight Q w := by
  have ht : 1≤(1+eps)*(2*(k:ℝ)-1) := by
    have := actual_threshold_gt_two heps hk
    linarith
  constructor
  · apply one_ordered_correct G Q hQ.1 w ((1+eps)*(2*k-1)) rateDen h
      (componentEligible univ F) (componentHost F) tape hl hf ht hw
      (fun _ _ p _ => edgeFinset_mono
        ((component_tree_le (F p.1) p.2).trans (hp.forest p.1).1))
      (fun e he => hbudget.trans (hp.count e he)) (fun e _ => hp.congestion e) hacc
  · let A : ForestComponentIndex F → Type _ := fun p => p.2
    let j : ∀ p,A p ↪ V := fun p => componentEmbedding (F p.1) p.2
    let T : ∀ p,SimpleGraph (A p) := fun p => p.2.toSimpleGraph
    apply ordered_weight G Q hQ.1 w eps k rateDen h hk heps hf hh
      (forestComponentIndices univ F) j T (componentEligible univ F) tape
      (fun p _ => component_isTree (hp.forest p.1).2 p.2)
      (fun p _ => (component_tree_le (F p.1) p.2).trans (hp.forest p.1).1)
      (fun _ _ => filter_subset _ _) (fun _ _ p h => (mem_filter.mp h).2)
      (fun d _ => (forest_component_congestion univ F d).trans (hp.load d)) hl hwpos hacc

end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedRuntime
open SimpleGraph Finset FiniteProbability LightSpanners
variable {n : ℕ}
attribute [local instance] Classical.propDecidable
theorem one_ordered_measured (G Q R : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℚ)
    (q rateDen h k s : ℕ) (eps : ℚ) (hQ : IsFTConnectivityPreserver G Q q)
    (happrox : totalWeight Q (fun e => (w e:ℝ)) ≤ 2*totalWeight R (fun e => (w e:ℝ)))
    (hbudget : 2+h≤q+1) (hf : 2≤rateDen) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (hw : ∀ e,0≤w e) (hwpos : ∀ e∈G.edgeSet,0<w e)
    {l : List (Sym2 (Fin n))} (hl : Raw.Schedule G Q (fun e => (w e:ℝ)) l)
    {F : Fin (q+1) → SimpleGraph (Fin n)} (hp : CorrectedVoting.Packing G Q F)
    (indices : List (ForestComponentIndex F)) (hi : indices.toFinset = univ) :
    (CorrectedVoting.executionLaw (V:=Fin n) (J:=ForestComponentIndex F) rateDen hf
      (CorrectedVoting.polynomialRepetitions (Fintype.card (Fin n)) s) l).prob (fun a =>
        let z := CorrectedExecution.edgesWork indices Q.edgeFinset w hw
          (paperStretch eps k) (CorrectedVoting.componentEligible univ F)
          (CorrectedVoting.componentHost F) (CorrectedVoting.assignmentTape a) h l
        ¬(IsEFTSpanner G (edgeGraph z.1) (fun e => (w e:ℝ)) (paperStretch eps k:ℝ) 1 ∧
          competitiveLightness (edgeGraph z.1) R (fun e => (w e:ℝ)) ≤
            2+256*(rateDen:ℝ)*extremalLightness n ((paperStretch eps k:ℝ)+1)/h ∧
          z.2 ≤ 1+l.length*(indices.length*(CorrectedVoting.polynomialRepetitions (Fintype.card (Fin n)) s*
            (distanceBudget n+2)+5)+4))) ≤ ((n:ℝ)^s)⁻¹ := by
  let wr : Sym2 (Fin n) → ℝ := fun e => (w e:ℝ)
  have hwR : ∀ e, 0 ≤ wr e := fun e => by change 0 ≤ (w e:ℝ); exact_mod_cast hw e
  have hwposR : ∀ e∈G.edgeSet, 0 < wr e := fun e he => by
    change 0 < (w e:ℝ)
    exact_mod_cast hwpos e he
  have hepsR : 0 < (eps:ℝ) := by exact_mod_cast heps
  have hb := CorrectedVoting.ordered_inaccurate_probability G Q wr
    ((1+(eps:ℝ))*(2*k-1)) q rateDen h s hf hQ F hl
  simp only [Fintype.card_fin] at hb
  apply (Law.prob_mono _ ?_).trans hb
  intro a hbad hacc
  apply hbad
  obtain ⟨he,hcost⟩ := CorrectedExecution.assignment_run_spec indices Q.edgeFinset
    w hw (paperStretch eps k) (CorrectedVoting.componentEligible univ F)
    (CorrectedVoting.componentHost F) (CorrectedVoting.polynomialRepetitions (Fintype.card (Fin n)) s) a h l hi
  obtain ⟨hsp,hwt⟩ := CorrectedVoting.one_ordered_good hQ hp hbudget wr eps k
    hf hh hk hepsR hwR hwposR hl (CorrectedVoting.assignmentTape a) hacc
  simp only [Fintype.card_fin] at hwt
  refine ⟨?_,?_,hcost⟩
  · rw [he,paperStretch_cast]
    exact hsp
  · rw [he,paperStretch_cast]
    exact CorrectedVoting.charge_ratio hwR
      (extremalLightness_nonneg n (actual_threshold_gt_two hepsR hk)) happrox hwt

end LightEFTSpanners.CorrectedRuntime

namespace LightEFTSpanners.Raw
open SimpleGraph Finset LightSpanners CorrectedRuntime
variable {n : ℕ}
attribute [local instance] Classical.propDecidable
theorem one_conditional_run (xs : List (Row n)) (hv : Valid xs) (q rateDen h k s : ℕ)
    (eps : ℚ) (hbudget : 2+h≤q+1) (hf : 2≤rateDen) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (zSeed : SeedData n) (hs : seedOK xs q zSeed)
    (F : Fin (q+1) → SimpleGraph (Fin n))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (zSeed).1) F)
    (indices : List (ForestComponentIndex F)) (hi : indices.toFinset = univ) :
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (CorrectedVoting.executionLaw (V:=Fin n) (J:=ForestComponentIndex F) rateDen hf
      (reps n s) (candidates xs (seedKeys xs zSeed)).1).prob (fun a =>
        let z := run xs hv zSeed indices (CorrectedVoting.componentEligible univ F)
          (CorrectedVoting.componentHost F) (introStretch eps k) h (CorrectedVoting.assignmentTape a)
        ¬(Valid z.rows ∧ z.rows.Sublist xs ∧
          IsEFTSpanner (graph xs) (graph z.rows) (realWeight xs) (introStretch eps k:ℝ) 1 ∧
          competitiveLightness (graph z.rows) R (realWeight xs) ≤
            2+256*(rateDen:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ∧
          z.calls ≤ xs.length ∧ z.preparation ≤ 2+xs.length*(4*xs.length+10+6*xs.length) ∧
          z.loops ≤ 1+xs.length*(indices.length*(reps n s*(distanceBudget n+2)+5)+4))) ≤
      ((n:ℝ)^s)⁻¹ := by
  unfold reps
  let Q := edgeGraph (zSeed).1
  obtain ⟨R,hr⟩ := exists_minimum_preserver (graph xs) (realWeight xs) q
  obtain ⟨hrep,hq,hcalls,happrox,hl⟩ := raw_seed_spec hv hs
  refine ⟨R,hr,?_⟩
  have hm := one_ordered_measured (graph xs) Q R (weight xs) q rateDen h k s (introEpsilon eps k)
    hq (happrox R hr.1) hbudget hf hh hk (introEpsilon_pos heps hk)
    (weight_nonneg hv) (positive hv) hl hp indices hi
  rw [paperStretch_introEpsilon eps hk] at hm
  have hkeys : (seedKeys xs zSeed).toFinset = Q.edgeFinset := by
    ext e
    rw [List.mem_toFinset,mem_edgeFinset]
    exact hrep e
  have hlen : (seedKeys xs zSeed).length ≤ xs.length := by
    rw [seedKeys,List.length_map]
    exact List.length_filter_le _ _
  have hc := candidates_work xs (seedKeys xs zSeed)
  have hlc : (candidates xs (seedKeys xs zSeed)).1.length ≤ xs.length := by
    rw [candidates_value,List.length_map]
    exact prepare_length _ _
  apply (FiniteProbability.Law.prob_mono _ ?_).trans hm
  intro a bad z good
  dsimp only [z] at good
  apply bad
  obtain ⟨hsp,hlight,hcost⟩ := good
  rw [introStretch_threshold] at hlight
  simp only [run,← show seedKeys xs zSeed =
    (restrictRows xs (zSeed).1).map Row.key from rfl,hkeys]
  rw [restrict_graph hv hsp.1]
  refine ⟨restrict_valid hv _,List.filter_sublist,hsp,hlight,hcalls,hc.trans ?_,hcost.trans ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlc) _

end LightEFTSpanners.Raw

namespace LightEFTSpanners.Raw
open SimpleGraph Finset LightSpanners CorrectedRuntime Fair
variable {n : ℕ}
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 800000 in
theorem one_fair_conditional_run (xs : List (Row n)) (hv : Valid xs) (q rateDen h k s : ℕ)
    (eps : ℚ) (hn : 2 ≤ n) (hbudget : 2+h≤q+1) (hf : 2≤rateDen) (hh : 0<h)
    (hk : 0<k) (heps : 0<eps) (zSeed : SeedData n) (hs : seedOK xs q zSeed)
    (F : Fin (q+1) → SimpleGraph (Fin n))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (zSeed).1) F)
    (indices : List (ForestComponentIndex F)) (hi : indices.toFinset = univ) :
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (tapeLaw (Fin n) (ForestComponentIndex F) (reps n (s+1))
      (wordWidth n rateDen s (ForestComponentIndex F) (order xs zSeed).length)
      (order xs zSeed).length).prob (fun x =>
        let dec := fairRun xs hv zSeed indices (CorrectedVoting.componentEligible univ F)
          (CorrectedVoting.componentHost F) rateDen h k s eps
        let z := dec.value x
        dec.ok x ≠ true ∨ ¬(Valid z.rows ∧ z.rows.Sublist xs ∧
          IsEFTSpanner (graph xs) (graph z.rows) (realWeight xs) (introStretch eps k:ℝ) 1 ∧
          competitiveLightness (graph z.rows) R (realWeight xs) ≤
            2+256*(rateDen:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ∧
          z.calls ≤ xs.length ∧ z.preparation ≤ 2+xs.length*(4*xs.length+10+6*xs.length) ∧
          z.loops ≤ 1+xs.length*(indices.length*(reps n (s+1)*(distanceBudget n+2)+5)+4))) ≤
      ((n:ℝ)^s)⁻¹ := by
  obtain ⟨R,hr,hprob⟩ := one_conditional_run xs hv q rateDen h k (s+1) eps hbudget hf hh hk heps
    zSeed hs F hp indices hi
  refine ⟨R,hr,?_⟩
  have h := transfer n rateDen s (reps n (s+1)) hn hf (order xs zSeed) _ hprob
  exact h

end LightEFTSpanners.Raw

namespace LightEFTSpanners.Raw.Hosts
open SimpleGraph Finset LightSpanners CorrectedRuntime Fair StoredForestHosts
variable {n q : ℕ}

def one_Good (xs : List (Row n)) (R : SimpleGraph (Fin n)) (rateDen h k s j : ℕ)
    (eps : ℚ) (z : Result n) : Prop :=
  Valid z.rows ∧ z.rows.Sublist xs ∧
  IsEFTSpanner (graph xs) (graph z.rows) (realWeight xs) (introStretch eps k:ℝ) 1 ∧
  competitiveLightness (graph z.rows) R (realWeight xs) ≤
    2+256*(rateDen:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ∧
  z.calls ≤ xs.length ∧ z.preparation ≤ 2+xs.length*(4*xs.length+10+6*xs.length) ∧
  z.loops ≤ 1+xs.length*(j*(reps n (s+1)*(distanceBudget n+2)+5)+4)

attribute [local instance] Classical.propDecidable

private noncomputable abbrev one_mathFI (es : Forests n (q+1)) : Fintype (Index es) := inferInstance
private noncomputable abbrev one_mathDE (es : Forests n (q+1)) : DecidableEq (Index es) := inferInstance

set_option maxHeartbeats 800000 in
private theorem one_using_indices (xs : List (Row n)) (hv : Valid xs) (rateDen h k s : ℕ)
    (eps : ℚ) (hn : 2 ≤ n) (hbudget : 2+h≤q+1) (hf : 2≤rateDen) (hh : 0<h)
    (hk : 0<k) (heps : 0<eps) (zSeed : SeedData n) (hs : seedOK xs q zSeed)
    (es : Forests n (q+1))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (zSeed).1) (family es))
    (fi : Fintype (Index es)) (di : DecidableEq (Index es)) :
    let _ := fi
    let _ := di
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (tapeLaw (Fin n) (Index es) (reps n (s+1))
      (wordWidth n rateDen s (Index es) (order xs zSeed).length)
      (order xs zSeed).length).prob (fun x =>
        let dec := fairRun xs hv zSeed (indices es) (eligible es) (host es) rateDen h k s eps
        dec.ok x ≠ true ∨ ¬one_Good xs R rateDen h k s (indices es).length eps (dec.value x)) ≤
      ((n:ℝ)^s)⁻¹ := by
  have hfi : fi = one_mathFI es := Subsingleton.elim _ _
  have hdi : di = one_mathDE es := Subsingleton.elim _ _
  subst fi di
  dsimp only
  rw [eligible_eq,host_eq]
  exact one_fair_conditional_run xs hv q rateDen h k s eps hn hbudget hf hh hk heps zSeed hs
    (family es) hp (indices es) (indices_univ es)

set_option maxHeartbeats 800000 in
theorem one_controller_spec (xs : List (Row n)) (hv : Valid xs) (rateDen h k s : ℕ)
    (eps : ℚ) (hn : 2 ≤ n) (hbudget : 2+h≤q+1) (hf : 2≤rateDen) (hh : 0<h)
    (hk : 0<k) (heps : 0<eps) (zSeed : SeedData n) (hs : seedOK xs q zSeed)
    (es : Forests n (q+1))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (zSeed).1) (family es)) :
    let _ := finiteIndex es
    let _ := indexEq es
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (tapeLaw (Fin n) (Index es) (reps n (s+1))
      (wordWidth n rateDen s (Index es) (order xs zSeed).length)
      (order xs zSeed).length).prob (fun x =>
        let dec := controller xs hv zSeed es rateDen h k s eps
        dec.ok x ≠ true ∨ ¬one_Good xs R rateDen h k s (indices es).length eps (dec.value x)) ≤
      ((n:ℝ)^s)⁻¹ :=
  one_using_indices xs hv rateDen h k s eps hn hbudget hf hh hk heps zSeed hs es hp
    (finiteIndex es) (indexEq es)

end LightEFTSpanners.Raw.Hosts

namespace LightEFTSpanners.Raw.Binary
open Fair Hosts StoredForestHosts CorrectedRuntime FiniteProbability LightSpanners
variable {n q : ℕ}

set_option maxHeartbeats 1200000 in
theorem one_active_verified {xs : List (Row n)} (hv : Valid xs)
    (z : SeedData n) (hz : seedOK xs q z) (es : Forests n (q+1))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph z.1) (family es))
    (hl : ∀ i, (es i).length ≤ xs.length) (hq : q+2 < n)
    (front budget rateDen h k s : ℕ) (eps eta : ℚ) (hcost : front ≤ budget)
    (hbudget : 2+h ≤ q+1) (hf : 2≤rateDen) (hdq : rateDen ≤ q) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (L : ℝ) (hL : 2+256*(rateDen:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ≤ L) :
    Verified xs q 1 k s eps L (budget + overhead xs rateDen k s eps eta)
      (active xs z es front rateDen h k s eps eta) := by
  rw [active_eq]
  let _ := finiteIndex es
  let _ := indexEq es
  obtain ⟨he,_,hk',heps',_⟩ := precision_fits xs rateDen k s eps eta
  have hs := execute_spec hv he z hz es xs.length hl (by omega) rateDen h k s eps (by omega) hk' heps'
  refine ⟨introStretch_le_twice heps.le hk,tape_bound xs z es rateDen s (by omega) (by omega),
    fun x => Nat.add_le_add hcost (hs x).2.2,?_⟩
  obtain ⟨R,hr,hprob⟩ := one_controller_spec xs hv rateDen h k s eps (by omega) hbudget hf hh hk heps
    z hz es hp
  refine ⟨R,hr,?_⟩
  apply le_trans _ hprob
  unfold Job.failure
  dsimp only
  apply Law.prob_mono
  intro x bad
  obtain ⟨ha,ho,_⟩ := hs x
  rcases bad with bad | bad
  · exact Or.inl (fun hy => bad (ha.trans hy))
  · right
    intro good
    obtain ⟨hy,hsub,hsp,hw,_⟩ := good
    apply bad
    exact ho.symm ▸ (show Outcome xs R 1 k eps L
      ((controller xs hv z es rateDen h k s eps).value x).rows from ⟨hy,hsub,hsp,hw.trans hL⟩)

theorem one_saturated_verified {xs : List (Row n)} (hv : Valid xs)
    (hn : n ≤ q+2) (budget rateDen k s : ℕ) (eps eta : ℚ) (hk : 0<k) (heps : 0<eps)
    (L : ℝ) (hL : 1 ≤ L) :
    Verified xs q 1 k s eps L (budget + overhead xs rateDen k s eps eta)
      (deterministicJob xs rateDen k s eps eta) := by
  obtain ⟨hsp,R,hr,_,hw⟩ := saturated_run xs hv q 1 hn _ (threshold heps hk).1
  have hg : Outcome xs R 1 k eps L xs :=
    ⟨hv,List.Sublist.refl _,hsp,hw.trans hL⟩
  refine ⟨introStretch_le_twice heps.le hk,?_,?_,R,hr,?_⟩
  · simp [Job.bits,deterministicJob]
  · intro x
    apply le_trans _ (Nat.le_add_left _ _)
    unfold overhead afterProducers
    apply le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_right
    unfold totalSlots
    dsimp only
    omega
  · simp only [Job.failure,deterministicJob,Law.prob,ne_eq,not_true_eq_false,hg,
      or_self,ite_false,Finset.sum_const_zero]
    positivity

theorem one_job_verified {P : Front n} {time : List (Row n) → ℕ → ℕ}
    (hP : P.Contract time) (xs : List (Row n)) (hv : Valid xs)
    (q rateDen h k s : ℕ) (eps eta : ℚ)
    (hbudget : 2+h ≤ q+1) (hf : 2≤rateDen) (hdq : rateDen ≤ q) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (L : ℝ) (hL : 2+256*(rateDen:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ≤ L) :
    Verified xs q 1 k s eps L (time xs q + overhead xs rateDen k s eps eta)
      (job P xs q rateDen h k s eps eta) := by
  unfold job
  split
  · rename_i hn
    have he := extremalLightness_nonneg n (threshold heps hk).2
    apply one_saturated_verified hv hn _ rateDen k s eps eta hk heps L
    exact le_trans (le_trans (by norm_num : (1:ℝ) ≤ 2)
      (le_add_of_nonneg_right (by positivity))) hL
  · rename_i hn
    obtain ⟨hz,hp,hl,hc⟩ := hP xs hv q (by omega)
    exact one_active_verified hv _ hz _ hp hl (by omega) _ _ rateDen h k s eps eta hc
      hbudget hf hdq hh hk heps L hL

end LightEFTSpanners.Raw.Binary

