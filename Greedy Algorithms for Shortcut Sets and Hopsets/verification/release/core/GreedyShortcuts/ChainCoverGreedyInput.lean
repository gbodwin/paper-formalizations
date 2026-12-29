import GreedyShortcuts.ChainCoverPreparedFlows
import GreedyShortcuts.ChainExecutableMoment
import GreedyShortcuts.ComputedChainContext
import GreedyShortcuts.ChainReferenceExecutable

/-! Pass the accepted raw flow cover to the executable path and greedy stages. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths CanonicalSegments ChainUnion ChainCover ChainFirst Finset
open LinearDistancePreservers.ConsistentTiebreaking
open GreedyShortcuts.FlowPriceTransport

/-- The checked lists are the ordered node lists of a disjoint family in
the full original graph. Isolated vertices are part of the path claim. -/
def DecodedCover.Realizes (out : DecodedCover) (records : List (ℕ × ℕ))
    (total ell : ℕ) : Prop :=
  let G := edgeGraph (originalEdges total records)
  out.slots ≤ ell ∧
  ∃ C : Fin out.slots → Chain G,
    Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
    (∀ i : Fin out.slots, out.chains[i.val] = List.ofFn (fun j => ((C i).node j).val)) ∧
    ∀ (s t : Fin total) (q : DWalk s t), Allowed G q →
      (q.support.toFinset \ coveredVertices C).card ≤ total/ell

theorem coverFromCertificate_realizes (records : List (ℕ × ℕ)) (total ell : ℕ)
    {p : Prepared} (hp : prepare records = some p)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total) {prices : Vector ℤ (4*p.labels.size+2)}
    {amounts : List ℕ} {out : DecodedCover}
    (ho : coverFromCertificate p ell prices amounts = some out) :
    out.Realizes records total ell := by
  have hok (hn : 0 < p.labels.size) : SparseCertificate.checkPacked (min ell p.labels.size)
      (min ell p.labels.size) prices p.edges amounts = true := by
    unfold coverFromCertificate at ho
    rw [ite_eq_right (Nat.ne_of_gt hn)] at ho
    simp only [Transport.certifiedExtract] at ho
    split at ho
    · assumption
    · simp at ho
  obtain ⟨out',hout,hn,C,hd,hl,hc⟩ :=
    coverFromCertificate_spec records total ell hp bound he hle prices amounts hok
  have h := Option.some.inj (ho.symm.trans hout)
  subst out'
  exact ⟨hn.trans_le (min_le_left _ _),C,hd,hl,hc⟩

/-- Successful output already certifies the actual lists. No solver
optimality premise is needed to trust a successful result. -/
theorem coverFromFlows_sound (records : List (ℕ × ℕ)) (total ell : ℕ)
    {p : Prepared} (hp : prepare records = some p)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total) {first second : List ℕ} {out : DecodedCover}
    (ho : coverFromFlows p ell first second = some out) :
    out.Realizes records total ell := by
  let rs := PriceInput.residualArcs (min ell p.labels.size) p.edges first
  let prices := PriceInput.recover rs second
  have hcall : coverFromCertificate p ell prices first = some out := by
    by_cases hzero : p.labels.size = 0
    · simpa only [coverFromCertificate,hzero,ite_true] using
        (by simpa only [coverFromFlows,hzero,ite_true] using ho :
          some (⟨0,Vector.replicate 0 []⟩ : DecodedCover) = some out)
    · rw [coverFromFlows,ite_eq_right hzero] at ho
      dsimp only at ho
      split at ho
      · exact ho
      · simp at ho
  exact coverFromCertificate_realizes records total ell hp bound he hle hcall

theorem coverWithSolver_sound (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total) {out : DecodedCover}
    (ho : coverWithSolver solve records ell = some out) :
    out.Realizes records total ell := by
  unfold coverWithSolver at ho
  cases hp : prepare records with
  | none => simp [hp] at ho
  | some p =>
    rw [hp] at ho
    change (if p.labels.size = 0 then coverFromFlows p ell [] [] else
      (solve (preparedSplitRequest p ell)).bind fun a =>
        (solve (preparedPriceRequest p ell a)).bind fun b => coverFromFlows p ell a b) =
      some out at ho
    split at ho
    · exact coverFromFlows_sound records total ell hp bound he hle ho
    · obtain ⟨a,_,ha⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨b,_,hb⟩ := Option.bind_eq_some_iff.mp ha
      exact coverFromFlows_sound records total ell hp bound he hle hb

namespace DecodedCover

variable {out : DecodedCover} {records : List (ℕ × ℕ)} {total ell : ℕ}
variable (h : out.Realizes records total ell)

include h in
private theorem decodedNode_lt (i : Fin out.slots) (v : ℕ)
    (hv : v ∈ out.chains[i.val]) : v < total := by
  obtain ⟨_,C,_,hl,_⟩ := h
  rw [hl] at hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact ((C i).node j).isLt

/-- Erasure of the checked bounds leaves just the returned numeric
node lists, now typed by the original vertex range. -/
def finChain (i : Fin out.slots) : List (Fin total) :=
  out.chains[i.val].pmap (fun v hv => ⟨v,hv⟩) (decodedNode_lt h i)

theorem finChain_map_val (i : Fin out.slots) :
    (finChain h i).map Fin.val = out.chains[i.val] := by
  simp [finChain,List.map_pmap]

private theorem finChain_eq_ofFn
    (C : Fin out.slots → Chain (edgeGraph (originalEdges total records)))
    (hl : ∀ i : Fin out.slots, out.chains[i.val] = List.ofFn (fun j => ((C i).node j).val))
    (i : Fin out.slots) :
    finChain h i = List.ofFn (C i).node := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [finChain_map_val,hl,List.map_ofFn]
  rfl

private theorem finChain_chainList (i : Fin out.slots) :
    ComputedChainSearch.ChainList (edgeGraph (originalEdges total records)) (finChain h i) := by
  have hw := h
  obtain ⟨_,C,_,hl,_⟩ := hw
  rw [finChain_eq_ofFn h C hl i]
  constructor
  · exact List.nodup_ofFn.mpr (C i).injective
  · intro a b ha hb hab
    simpa only [List.length_ofFn,List.getElem_ofFn] using
      (C i).forward ⟨a,by simpa only [List.length_ofFn] using ha⟩
        ⟨b,by simpa only [List.length_ofFn] using hb⟩ hab

/-- The chain data are computed from the certified lists. The existential
cover theorem is used only in proofs that the data are legal. -/
def family (i : Fin out.slots) : Chain (edgeGraph (originalEdges total records)) :=
  ComputedChainPacking.chainOfList _ (finChain h i) (finChain_chainList h i)

private theorem family_support (C : Fin out.slots → Chain (edgeGraph (originalEdges total records)))
    (hl : ∀ i : Fin out.slots, out.chains[i.val] = List.ofFn (fun j => ((C i).node j).val))
    (i : Fin out.slots) : (family h i).support = (C i).support := by
  unfold family
  rw [ComputedChainPacking.chainOfList_support,finChain_eq_ofFn h C hl]
  ext v
  simp [Chain.support]

theorem family_disjoint : Pairwise (fun i j => Disjoint (family h i).support (family h j).support) := by
  have hw := h
  obtain ⟨_,C,hdis,hl,_⟩ := hw
  intro i j hij
  rw [family_support h C hl i,family_support h C hl j]
  exact hdis hij

theorem family_path_bound (s t : Fin total) (q : DWalk s t)
    (hq : Allowed (edgeGraph (originalEdges total records)) q) :
    (q.support.toFinset \ coveredVertices (family h)).card ≤ total/ell := by
  have hw := h
  obtain ⟨_,C,_,hl,hc⟩ := hw
  have he : coveredVertices (family h) = coveredVertices C := by
    unfold coveredVertices
    exact Finset.biUnion_congr rfl (fun i _ => family_support h C hl i)
  simpa only [he] using hc s t q hq

/-- Preprocess each returned chain at its actual length. The ambient
height is one shared size bound for chains of different lengths. -/
def context (hG : Acyclic (edgeGraph (originalEdges total records))) :
    ChainDistance.Context (Fin total) (Fin out.slots) where
  G := edgeGraph (originalEdges total records)
  acyclic := hG
  chains := family h
  disjoint := family_disjoint h
  K := 6*PathFour.computedHeight total+1
  witnesses := fun i =>
    let C := family h i
    let W := PathFour.computedWitness C.length
    { edges := W.edges
      forward := W.forward
      card_le := W.card_le.trans (by
        have hm : PathFour.computedHeight C.length ≤ PathFour.computedHeight total := by
          rw [PathFour.computedHeight_eq,PathFour.computedHeight_eq]
          exact PathFour.height_min ((C.length_le.trans_eq (Fintype.card_fin total)).trans
            (PathFour.height_spec total))
        exact Nat.mul_le_mul_right _ (by omega))
      short := W.short }

theorem context_cover (hG : Acyclic (edgeGraph (originalEdges total records))) :
    IsCover (context h hG) (total/ell) := by
  classical
  intro s t q hq _
  apply (Finset.card_le_card ?_).trans (family_path_bound h s t q hq)
  intro v hv
  obtain ⟨hwalk,hlabel⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_sdiff.mpr ⟨hwalk,?_⟩
  intro hc
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
  change label (family h) v = none at hlabel
  rw [label_of_mem (family h) (family_disjoint h) hi] at hlabel
  contradiction

end DecodedCover

def rawEdge (records : List (ℕ × ℕ)) (total : ℕ) (u v : Fin total) : Bool :=
  decide ((u.val,v.val) ∈ records ∧ u ≠ v)

theorem rawEdge_iff (records : List (ℕ × ℕ)) (total : ℕ) (u v : Fin total) :
    rawEdge records total u v = true ↔ edgeGraph (originalEdges total records) u v := by
  simp only [rawEdge,decide_eq_true_eq,edgeGraph,mem_originalEdges]

namespace DecodedCover

variable {out : DecodedCover} {records : List (ℕ × ℕ)} {total ell : ℕ}
variable (h : out.Realizes records total ell)
variable (hG : Acyclic (edgeGraph (originalEdges total records)))

/-- Run the literal original objective after the checked cover and
its four-hop preprocessing. -/
def originalShortcuts (D : ℕ) : Finset (Fin total × Fin total) :=
  let T := context h hG
  T.base ∪ ChainExecutableGreedy.output T (rawEdge records total) D

theorem originalShortcuts_spec (D : ℕ) (hD : 2≤D) :
    let G := edgeGraph (originalEdges total records)
    let H := originalShortcuts h hG D
    H ⊆ candidates G ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 2*(total/ell)+5*D+4 := by
  let T := context h hG
  let edge := rawEdge records total
  have he : ∀ u v, edge u v = true ↔ T.G u v := rawEdge_iff records total
  have hlegal : originalShortcuts h hG D ⊆ candidates T.G := Finset.union_subset
    (ChainNormalization.union_subset T.chains T.witnesses)
    (ChainExecutableGreedy.output_legal T edge he D hD)
  exact ⟨hlegal,reachable_augment_iff _ _ hlegal,fun s t hr => by
    obtain ⟨q,hq,hlen⟩ := ChainExecutableGreedy.output_hop_bound T edge he D hD (context_cover h hG) hr
    exact (hopDist_le_walk _ q hq).trans hlen⟩

theorem originalShortcuts_card_moment (D R : ℕ) (hD : 3≤D) (hR : 0<R) (hscale : R^3≤D^2) :
    (originalShortcuts h hG D).card ≤
      (6*PathFour.computedHeight total+1)*total + 2*(256*(total*ell)/R^2+1) := by
  let T := context h hG
  let edge := rawEdge records total
  have he : ∀ u v, edge u v = true ↔ T.G u v := rawEdge_iff records total
  have hbase : T.base.card ≤ (6*PathFour.computedHeight total+1)*total := by
    change T.base.card ≤ T.K*total
    simpa only [ChainDistance.Context.base,Fintype.card_fin] using
      (ChainNormalization.union_card_le T.chains T.disjoint T.witnesses)
  have hg := ChainExecutableGreedy.output_card_moment T edge he D hD R hR hscale
  have hle : 2*(256*(total*out.slots)/R^2+1) ≤ 2*(256*(total*ell)/R^2+1) := by
    gcongr
    exact h.1
  exact (Finset.card_union_le T.base (ChainExecutableGreedy.output T edge D)).trans
    (Nat.add_le_add hbase (hg.trans hle))

/-- Run the corrected fixed-reference objective on the same accepted cover. -/
def referenceShortcuts (D : ℕ) : Finset (Fin total × Fin total) :=
  let T := context h hG
  T.base ∪ ChainReferenceExecutable.output T (rawEdge records total) D

theorem referenceShortcuts_spec (D : ℕ) (hD : 4≤D) :
    let G := edgeGraph (originalEdges total records)
    let H := referenceShortcuts h hG D
    H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight total+1)*total + 2*(128*(total*ell)/D^2+1) ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 2*(total/ell)+5*D+4 := by
  let T := context h hG
  let edge := rawEdge records total
  let P := ChainComputedReference.priorities T
  have he : ∀ u v, edge u v = true ↔ T.G u v := rawEdge_iff records total
  let R := ChainReferenceExecutable.argminTrace T edge he D hD
  have hstop := ChainFixedReference.ArgminTrace.stopped_after_budget T P hD R
  have hb := ChainFixedReference.ArgminTrace.output_bounds T P hD (context_cover h hG) R
    (ChainFixedReference.budget T D) hstop
  have heq : referenceShortcuts h hG D =
      T.base ∪ R.edges (ChainFixedReference.budget T D) := by
    change T.base ∪ ChainReferenceExecutable.output T edge D = _
    rw [ChainReferenceExecutable.output_eq_budget_state T edge he D]
    rfl
  dsimp only
  rw [heq]
  refine ⟨hb.1,?_,reachable_augment_iff _ _ hb.1,?_⟩
  · have hS : T.important.card ≤ total*ell := T.important_card.trans (by
      simp only [Fintype.card_fin]
      exact Nat.mul_le_mul_left total h.1)
    refine hb.2.1.trans ?_
    change (6*PathFour.computedHeight total+1)*Fintype.card (Fin total) +
      2*(128*T.important.card/D^2+1) ≤ _
    rw [Fintype.card_fin]
    gcongr
  · intro s t hr
    obtain ⟨q,hq,hlen⟩ := hb.2.2 s t hr
    exact (hopDist_le_walk _ q hq).trans (by omega)

end DecodedCover

/-- Successful cover data together with the erased proof that it covers
the input. This calls the cover wrapper once for either objective. -/
def acceptedCover (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total) :
    Option {out : DecodedCover // out.Realizes records total ell} :=
  match hc : coverWithSolver solve records ell with
  | none => none
  | some out => some ⟨out,coverWithSolver_sound solve records total ell bound he hle hc⟩

theorem acceptedCover_payload (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total) :
    (acceptedCover solve records total ell bound he hle).map Subtype.val =
      coverWithSolver solve records ell := by
  unfold acceptedCover
  split <;> simp_all only [Option.map_none,Option.map_some]

/-- The external solver is only a producer of proposed amounts. For
every successful result, all data used by the greedy algorithm are checked. -/
def originalRun (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) :
    Option (Finset (Fin total × Fin total)) :=
  (acceptedCover solve records total ell bound he hle).map fun out =>
    DecodedCover.originalShortcuts out.property hG D

theorem originalRun_spec (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (hD : 2≤D)
    {H : Finset (Fin total × Fin total)} (ho : originalRun solve records total ell D bound he hle hG = some H) :
    let G := edgeGraph (originalEdges total records)
    H ⊆ candidates G ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 2*(total/ell)+5*D+4 := by
  obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp ho
  exact DecodedCover.originalShortcuts_spec out.property hG D hD

theorem originalRun_card_moment (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell D R : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (hD : 3≤D)
    (hR : 0<R) (hscale : R^3≤D^2) {H : Finset (Fin total × Fin total)}
    (ho : originalRun solve records total ell D bound he hle hG = some H) :
    H.card ≤ (6*PathFour.computedHeight total+1)*total + 2*(256*(total*ell)/R^2+1) := by
  obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp ho
  exact DecodedCover.originalShortcuts_card_moment out.property hG D R hD hR hscale

/-- This separate entry point uses the same flow cover and the corrected
fixed-reference objective. -/
def referenceRun (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) :
    Option (Finset (Fin total × Fin total)) :=
  (acceptedCover solve records total ell bound he hle).map fun out =>
    DecodedCover.referenceShortcuts out.property hG D

theorem referenceRun_spec (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (hD : 4≤D)
    {H : Finset (Fin total × Fin total)} (ho : referenceRun solve records total ell D bound he hle hG = some H) :
    let G := edgeGraph (originalEdges total records)
    H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight total+1)*total + 2*(128*(total*ell)/D^2+1) ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 2*(total/ell)+5*D+4 := by
  obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp ho
  exact DecodedCover.referenceShortcuts_spec out.property hG D hD

/-- The corrected run uses the near-linear size bound at the chain-cover
scale, with explicit numerical bounds on the number and coverage of chains. -/
theorem referenceRun_at_cover_scale (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell D A : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (hD : 4≤D)
    (hwidth : ell ≤ A*D^2) (hcover : total/ell ≤ D)
    {H : Finset (Fin total × Fin total)} (ho : referenceRun solve records total ell D bound he hle hG = some H) :
    let G := edgeGraph (originalEdges total records)
    H ⊆ candidates G ∧ H.card ≤ (6*PathFour.computedHeight total+1+256*A)*total+2 ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 7*D+4 := by
  obtain ⟨hlegal,hsize,hreach,hhops⟩ := referenceRun_spec solve records total ell D
    bound he hle hG hD ho
  have hmul := Nat.div_le_div_right (c := D^2)
    (Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left total hwidth))
  rw [show 128*(total*(A*D^2)) = 128*total*A*D^2 by ring,
    Nat.mul_div_cancel _ (pow_pos (by omega) _)] at hmul
  exact ⟨hlegal,by nlinarith,hreach,fun s t hr => (hhops s t hr).trans (by omega)⟩

/-- Completeness of certificate acceptance when the solver returns the
two exact integral optima on the prepared DAG. -/
theorem acceptedCover_of_optima (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell : ℕ) {p : Prepared} (hp : prepare records = some p)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (f : ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size))
    (hf : f.IsMinCost) (g : FlowPriceTransport.Flow f.residual)
    (hg : g.IsMinCost (ChainCoverFlow.Flow.residualPrice p.graph)) :
    let k := min ell p.labels.size
    let first := (arcs k (List.finRange p.labels.size) p.edges).map (fun a => f.amount a.tail a.head)
    let rs := PriceInput.residualArcs k p.edges first
    let e := PriceInput.splitEquiv p.labels.size
    let second := PriceInput.serializeAuxiliary rs (fun v => g.start (e.symm v))
      (fun u v => g.amount (e.symm u) (e.symm v))
    (p.labels.size ≠ 0 → solve (preparedSplitRequest p ell) = some first) →
    (p.labels.size ≠ 0 → solve (preparedPriceRequest p ell first) = some second) →
    (acceptedCover solve records total ell bound he hle).isSome = true := by
  dsimp only
  intro hfirst hsecond
  obtain ⟨out,hout,_⟩ := coverFromFlows_spec records total ell hp bound he hle f hf g hg
  have hs := (coverWithSolver_of_responses solve hp ell hfirst hsecond).trans hout
  rw [← acceptedCover_payload solve records total ell bound he hle] at hs
  simpa only [Option.isSome_map,Option.isSome_some] using congrArg Option.isSome hs

end GreedyShortcuts.ChainCoverFlow.SparseInput
