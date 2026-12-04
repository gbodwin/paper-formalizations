import DirectedFlowCutGap.CertifiedResidualNeighborGuard
import DirectedFlowCutGap.CertifiedVertexHorizonEdgeFamily

/-! Convert checked residual labels and local degrees to a single valid
original cut. The graph may contain many residual components. -/
namespace DirectedFlowCutGap.CertifiedResidualClusterGuard

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalCheckedCorridorFamily (lowerFactor)
open ExactFlowCutGap (efg)

open CertifiedResidualNeighborGuard (residual residual_iff outgoing incoming paidEdges_sound_of_short)

private def cluster {n : ℕ} (label : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => label u = i

/-- Require no crossing residual arc. Each cluster must fit the path
limit outright or have both residual degrees strictly above half its size. -/
private def checkWith {n : ℕ} (retained : Fin n → Fin n → Bool) (label : Fin n → Fin n) (limit : ℕ) : Bool :=
  decide ((∀ s t, retained s t = true → label s = label t) ∧
    ∀ v, (cluster label (label v)).card ≤ limit+1 ∨
      ((cluster label (label v)).card < 2 * (Finset.univ.filter fun u => retained v u = true).card ∧
        (cluster label (label v)).card < 2 * (Finset.univ.filter fun u => retained u v = true).card))

def check {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) (label : Fin n → Fin n) (limit : ℕ) : Bool :=
  checkWith (residual A paid) label limit

/-- Read the paid flag directly when checking a residual arc. -/
def checkFlags {n : ℕ} (A paid : Adjacency n) (label : Fin n → Fin n) (limit : ℕ) : Bool :=
  checkWith (fun s t => (A.get s).get t && !(paid[s.val][t.val])) label limit

theorem checkFlags_refines {n : ℕ} (A paid : Adjacency n) (label : Fin n → Fin n) (limit : ℕ) :
    checkFlags A paid label limit = check A (MeasuredCommonArcs.maskSupport paid) label limit := by
  unfold check checkFlags
  congr 1
  funext s t
  simp [CertifiedResidualNeighborGuard.residual, MeasuredCommonArcs.mem_maskSupport]

theorem check_short {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) (label : Fin n → Fin n)
    {limit : ℕ} (enoughHops : 2 ≤ limit) (accepted : check A paid label limit = true) (s t : Fin n)
    (reaches : Nonempty (SimplePath (edgeDeletedGraph (graph A) paid) s t)) :
    ∃ p : SimplePath (edgeDeletedGraph (graph A) paid) s t, p.edges.card ≤ limit := by
  obtain ⟨same, enough⟩ := of_decide_eq_true accepted
  obtain ⟨path⟩ := reaches
  have labelAt (i : Fin (path.edgeLength+1)) : label (path.vertex i) = label s := by
    induction i using Fin.induction with
    | zero => rw [path.source_eq]
    | succ j earlier =>
      exact (same _ _ ((residual_iff A paid _ _).mpr (path.adjacent j))).symm.trans earlier
  have endpoints : label t = label s := by
    simpa only [path.target_eq] using labelAt (Fin.last path.edgeLength)
  by_cases small : (cluster label (label s)).card ≤ limit+1
  · have within : path.vertices ⊆ cluster label (label s) := by
      intro vertex member
      obtain ⟨i, rfl⟩ := (path.mem_vertices vertex).mp member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, labelAt i⟩
    have fits := Finset.card_le_card within
    refine ⟨path, ?_⟩
    rw [path.card_vertices] at fits
    rw [path.card_edges]
    omega
  · let out := outgoing A paid s
    let inn := incoming A paid t
    have within : out ∪ inn ⊆ cluster label (label s) := by
      intro u member
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp member with forward | backward
      · exact (same s u (Finset.mem_filter.mp forward).2).symm
      · exact (same u t (Finset.mem_filter.mp backward).2).trans endpoints
    have overlap := Finset.card_union_add_card_inter out inn
    have fits := Finset.card_le_card within
    have outFloor : (cluster label (label s)).card < 2*out.card := (enough s).resolve_left small |>.1
    have inFloor : (cluster label (label s)).card < 2*inn.card := by
      have largeT : ¬ (cluster label (label t)).card ≤ limit+1 := by simpa only [endpoints] using small
      have floor : (cluster label (label t)).card < 2*inn.card := ((enough t).resolve_left largeT).2
      rw [endpoints] at floor
      exact floor
    have common : (out ∩ inn).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨via, both⟩ := common
    obtain ⟨forward, backward⟩ := Finset.mem_inter.mp both
    obtain ⟨result, size⟩ := ExactFlowCutGap.exists_simple_path_of_two_hops _ (Or.inr ⟨via,
      (residual_iff A paid s via).mp (Finset.mem_filter.mp forward).2,
      (residual_iff A paid via t).mp (Finset.mem_filter.mp backward).2⟩)
    exact ⟨result, size.trans enoughHops⟩

def tryCut {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n) : Option (Finset (Edge n)) :=
  let factor := lowerFactor n (originalTotal A w)
  let paid := RationalFactorTunedResidual.paidEdges A w factor
  if 0 < factor ∧ check A paid label (8*factor) = true then some paid else none

theorem tryCut_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n)
    {cut : Finset (Edge n)} (result : tryCut A w label = some cut) :
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold tryCut at result
  dsimp only at result
  split at result
  · rename_i accepts
    cases result
    let k := lowerFactor n (originalTotal A w)
    let paid := RationalFactorTunedResidual.paidEdges A w k
    have minimum : 2 ≤ 8 * k := by
      have positive : 0 < k := accepts.1
      omega
    have short : ∀ s t, Nonempty (SimplePath (edgeDeletedGraph (graph A) paid) s t) →
        ∃ p : SimplePath (edgeDeletedGraph (graph A) paid) s t, (p.edges.card : ℝ) ≤ 8 * (k : ℝ) := by
      intro s t reached
      obtain ⟨path, bound⟩ := check_short A paid label minimum accepts.2 s t reached
      exact ⟨path, by exact_mod_cast bound⟩
    exact paidEdges_sound_of_short A w short
  · simp at result

/-- Use one cut after a successful cluster check, with the proved horizon
family as the fallback. -/
def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n) : List (Finset (Edge n)) :=
  match tryCut A w label with
  | some cut => [cut]
  | none => CertifiedVertexHorizonEdgeFamily.cuts A w

theorem cuts_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n) :
    let L := cuts A w label
    0 < L.length ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  dsimp only [cuts]
  cases returned : tryCut A w label with
  | none => exact CertifiedVertexHorizonEdgeFamily.cuts_spec A w
  | some cut =>
    obtain ⟨valid, marginal⟩ := tryCut_sound A w label returned
    refine ⟨by simp, ?_, fun e => ?_⟩
    · intro X member
      rw [List.mem_singleton] at member
      exact member.symm ▸ valid
    · by_cases member : e ∈ cut
      · have allowed : (1 : ℝ) ≤ 16 * (originalWeight A w e : ℝ) *
            (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
          refine (marginal e member).trans ?_
          gcongr
          norm_num
        simpa [member] using allowed
      · have nonnegative : (0 : ℝ) ≤ 16 * (originalWeight A w e : ℝ) *
            (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by positivity
        simpa [member] using nonnegative

theorem cuts_singleton_of_accepted {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n)
    {cut : Finset (Edge n)} (accepted : tryCut A w label = some cut) :
    (cuts A w label).length = 1 := by
  simp [cuts, accepted]

/-- Use the binary paid flags throughout the certificate, then build the
selected cut only when the certificate succeeds. -/
def tryCutFlags {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n) : Option (Finset (Edge n)) :=
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  let paid := (RationalFactorTunedResidual.paidMaskWork A w factor).1.1
  if 0 < factor ∧ checkFlags A paid label (8*factor) = true then some (MeasuredCommonArcs.maskSupport paid) else none

theorem tryCutFlags_refines {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n) :
    tryCutFlags A w label = tryCut A w label := by
  let factor := lowerFactor n (originalTotal A w)
  let width := (Finset.univ : Finset (Edge n)).sup fun e =>
    max (w[e.1.val][e.2.val]).num.length (w[e.1.val][e.2.val]).den.length
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] width := by
    have bound : max (w[s.val][t.val]).num.length (w[s.val][t.val]).den.length ≤ width :=
      Finset.le_sup (f := fun e : Edge n => max (w[e.1.val][e.2.val]).num.length (w[e.1.val][e.2.val]).den.length)
        (Finset.mem_univ (s,t))
    exact ⟨(le_max_left _ _).trans bound, (le_max_right _ _).trans bound⟩
  have factorFits : factor ≤ n := (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
    ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))
  have flags := (RationalFactorTunedResidual.paidMaskWork_spec A w factorFits fit).1
  simp only [tryCutFlags, tryCut, MeasuredCertifiedPaidFactor.prepare_value, checkFlags_refines]
  dsimp only [factor] at flags
  rw [flags]

theorem tryCutFlags_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n)
    {cut : Finset (Edge n)} (result : tryCutFlags A w label = some cut) :
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  rw [tryCutFlags_refines] at result
  exact tryCut_sound A w label result

end DirectedFlowCutGap.CertifiedResidualClusterGuard
