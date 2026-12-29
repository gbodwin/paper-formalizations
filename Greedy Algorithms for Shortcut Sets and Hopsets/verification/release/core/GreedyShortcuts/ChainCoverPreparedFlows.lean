import GreedyShortcuts.ChainCoverFlowPriceInput
import GreedyShortcuts.ChainCoverPreparedCertificate

/-! A raw prepared cover needs only the integral arc amounts from two
exact primal solves. The existing verifier checks the recovered prices
before the extractor uses the first flow. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths CanonicalSegments ChainUnion ChainCover Finset
open LinearDistancePreservers.ConsistentTiebreaking
open GreedyShortcuts.FlowPriceTransport

/-- The exact split-flow instance in the verifier's arc and vertex order. -/
def preparedSplitRequest (p : Prepared) (ell : ℕ) : PriceInput.Request (4*p.labels.size+2) :=
  let k := min ell p.labels.size
  let index := compactIndex p.labels.size
  ⟨(arcs k (List.finRange p.labels.size) p.edges).map fun a =>
    ⟨⟨index a.tail,index a.head,a.price⟩,a.limit⟩,
    Vector.ofFn fun i =>
      if i = index .source then (k : ℤ) else if i = index .sink then -(k : ℤ) else 0⟩

/-- The second solver instance in packed coordinates, with the
artificial source at the final index. -/
def preparedPriceRequest (p : Prepared) (ell : ℕ) (first : List ℕ) :
    PriceInput.Request (4*p.labels.size+2+1) :=
  let support := PriceInput.residualArcs (min ell p.labels.size) p.edges first
  ⟨PriceInput.auxiliaryArcs support,PriceInput.auxiliarySupply (4*p.labels.size+2)⟩

/-- Recover and check prices, then return the decoded cover. The first
response is checked against the reconstructed split input. The second
response supplies paths for recovering prices, with its full length
matched to the reconstructed auxiliary arc list. -/
def coverFromFlows (p : Prepared) (ell : ℕ) (first second : List ℕ) :
    Option DecodedCover :=
  if p.labels.size = 0 then some ⟨0,Vector.replicate 0 []⟩
  else
    let support := PriceInput.residualArcs (min ell p.labels.size) p.edges first
    let size := 4*p.labels.size+2
    if second.length = size+support.length then
      coverFromCertificate p ell (PriceInput.recover support second) first
    else none

/-- Supply an exact integral amounts solver for packed requests. Its
response order is the order of the arcs in the request. -/
def coverWithSolver (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (ell : ℕ) : Option DecodedCover := do
  let p ← prepare records
  if p.labels.size = 0 then
    coverFromFlows p ell [] []
  else
    let first ← solve (preparedSplitRequest p ell)
    let second ← solve (preparedPriceRequest p ell first)
    coverFromFlows p ell first second

theorem coverWithSolver_of_responses (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    {records : List (ℕ × ℕ)} {p : Prepared} (hp : prepare records = some p) (ell : ℕ)
    {first second : List ℕ}
    (hf : p.labels.size ≠ 0 → solve (preparedSplitRequest p ell) = some first)
    (hg : p.labels.size ≠ 0 → solve (preparedPriceRequest p ell first) = some second) :
    coverWithSolver solve records ell = coverFromFlows p ell first second := by
  unfold coverWithSolver
  rw [hp]
  change (if p.labels.size = 0 then coverFromFlows p ell [] [] else
    (solve (preparedSplitRequest p ell)).bind fun a =>
      (solve (preparedPriceRequest p ell a)).bind fun b => coverFromFlows p ell a b) = _
  split
  · rename_i h
    simp only [coverFromFlows,ite_eq_left h]
  · rename_i h
    rw [hf h]
    simp only [Option.bind_some,hg h]

/-- Any successful nonempty response passed the checker with the
actual recovered prices, irrespective of how its amounts were obtained. -/
theorem coverFromFlows_check_of_some (p : Prepared) (ell : ℕ) {first second : List ℕ}
    {out : DecodedCover} (hn : p.labels.size ≠ 0)
    (ho : coverFromFlows p ell first second = some out) :
    let k := min ell p.labels.size
    let rs := PriceInput.residualArcs k p.edges first
    SparseCertificate.checkPacked k k (PriceInput.recover rs second) p.edges first = true := by
  dsimp only
  unfold coverFromFlows at ho
  rw [ite_eq_right hn] at ho
  dsimp only at ho
  split at ho
  · unfold coverFromCertificate at ho
    rw [ite_eq_right hn] at ho
    simp only [Transport.certifiedExtract] at ho
    split at ho
    · assumption
    · simp at ho
  · simp at ho

private theorem prepared_edge_spec {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (u v : Fin p.labels.size) :
    (u,v) ∈ p.edges ↔ u ≠ v ∧ p.graph u v := by
  change p.graph u v ↔ _
  exact ⟨fun h => ⟨ne_of_lt (hp.forward _ _ h),h⟩,And.right⟩

/-- The optimum responses yield accepted prices on the exact
prepared input and reach the existing certificate path. -/
theorem coverFromFlows_of_optima {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (ell : ℕ)
    (f : ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size))
    (hf : f.IsMinCost)
    (g : FlowPriceTransport.Flow f.residual)
    (hg : g.IsMinCost (ChainCoverFlow.Flow.residualPrice p.graph)) :
    let k := min ell p.labels.size
    let first := (arcs k (List.finRange p.labels.size) p.edges).map (fun a => f.amount a.tail a.head)
    let rs := PriceInput.residualArcs k p.edges first
    let e := PriceInput.splitEquiv p.labels.size
    let second := PriceInput.serializeAuxiliary rs (fun v => g.start (e.symm v))
      (fun u v => g.amount (e.symm u) (e.symm v))
    SparseCertificate.checkPacked k k (PriceInput.recover rs second) p.edges first = true ∧
      coverFromFlows p ell first second = coverFromCertificate p ell (PriceInput.recover rs second) first := by
  dsimp only
  refine ⟨PriceInput.recover_checkPacked (Prepared.acyclic hp) f hf g hg p.edges hp.nodup
    (prepared_edge_spec hp),?_⟩
  simp only [coverFromFlows]
  split
  · rename_i hzero
    simp [coverFromCertificate,hzero]
  · rw [PriceInput.serializeAuxiliary_length,PriceInput.auxiliaryArcs_length,ite_eq_left rfl]

/-- The two-solve pipeline's actual decoded chains satisfy the bound for
every path in the original ambient graph, including isolated vertices.
The two solver responses are the integral optima of the respective
packed instances. -/
theorem coverFromFlows_spec (records : List (ℕ × ℕ)) (total ell : ℕ) {p : Prepared}
    (hp : prepare records = some p)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (f : ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size))
    (hf : f.IsMinCost)
    (g : FlowPriceTransport.Flow f.residual)
    (hg : g.IsMinCost (ChainCoverFlow.Flow.residualPrice p.graph)) :
    let k := min ell p.labels.size
    let first := (arcs k (List.finRange p.labels.size) p.edges).map (fun a => f.amount a.tail a.head)
    let rs := PriceInput.residualArcs k p.edges first
    let e := PriceInput.splitEquiv p.labels.size
    let second := PriceInput.serializeAuxiliary rs (fun v => g.start (e.symm v))
      (fun u v => g.amount (e.symm u) (e.symm v))
    ∃ out, coverFromFlows p ell first second = some out ∧
      out.slots = k ∧
      ∃ C : Fin out.slots → Chain (edgeGraph (originalEdges total records)),
        Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
        (∀ i : Fin out.slots, out.chains[i.val] = List.ofFn (fun j => ((C i).node j).val)) ∧
        ∀ (s t : Fin total) (q : DWalk s t), Allowed (fun u v => (u.val,v.val) ∈ records) q →
          (q.support.toFinset \ coveredVertices C).card ≤ total/ell := by
  dsimp only
  obtain ⟨hok,heq⟩ := coverFromFlows_of_optima (prepare_sound hp) ell f hf g hg
  rw [heq]
  obtain ⟨out,hout,hslots,C,hdis,hlists,hcov⟩ :=
    coverFromCertificate_spec records total ell hp bound he hle _ _ (fun _ => hok)
  exact ⟨out,hout,hslots,C,hdis,hlists,fun s t q hq =>
    hcov s t q ((original_walk_iff records q).mpr hq)⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
