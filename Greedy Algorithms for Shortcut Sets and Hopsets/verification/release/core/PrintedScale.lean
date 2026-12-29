import OriginalRaw
import GreedyShortcuts.ChainPaperValidity

namespace GreedyShortcuts.ChainCoverFlow.SparseInput
open DirectedPaths CanonicalSegments AnchoredCache

/-- All input numberings including isolated labels. -/
theorem original_printed_scales (records : List (ℕ × ℕ)) (n : ℕ) (hn : 8 ≤ n)
    (bound : ∀ a b, (a,b) ∈ records → a < n ∧ b < n)
    (hG : Acyclic (edgeGraph (originalEdges n records))) :
    let D := Nat.nthRoot 3 n
    let ell := Nat.nthRoot 3 (8*n^2)
    let scales := population_halving_printed_scales n hn
    let G := edgeGraph (originalEdges n records)
    ∃ H, cycleOriginalRun records n ell D bound scales.2.1 scales.2.2.1 hG = some H ∧
      H ⊆ candidates G ∧ H.card ≤ (6*PathFour.height n+1+10*2^126)*n+2 ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 7*D+4 := by
  let D := Nat.nthRoot 3 n
  let ell := Nat.nthRoot 3 (8*n^2)
  obtain ⟨hD,he,hle,hw,hu⟩ := population_halving_printed_scales n hn
  have hN : n ≤ (D+1)^3 := (Nat.lt_pow_nthRoot_add_one (by decide) _).le
  obtain ⟨H,ho,hl,hc,hr,hh⟩ := cycleOriginalRun_active records n ell D bound he hle hG hD hN
  refine ⟨H,ho,hl,?_,hr,?_⟩
  · rw [PathFour.computedHeight_eq] at hc
    have hdiv := Nat.div_le_div_right (c := D^2) (Nat.mul_le_mul_left (2^126) (Nat.mul_le_mul_left n hw))
    rw [show 2^126*(n*(5*D^2)) = (5*2^126*n)*D^2 by ring,
      Nat.mul_div_cancel _ (Nat.pow_pos (by omega))] at hdiv
    apply hc.trans
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hdiv 1)) _).trans
    exact le_of_eq (by ring)
  · intro s t h
    change n/ell ≤ D at hu
    exact (hh s t h).trans (by omega)

def packedEdge (records : List (ℕ × ℕ)) (n : ℕ) : Fin n → Fin n → Bool :=
  let M := Vector.ofFn fun u => Vector.ofFn fun v => rawEdge records n u v
  fun u v => M[u][v]

theorem packedEdge_eq (records : List (ℕ × ℕ)) (n : ℕ) :
    packedEdge records n = rawEdge records n := by
  funext u v
  simp [packedEdge]

/-- Topologically numbered records. The second field accounts for
dense relaxation and candidate-scoring slots. -/
def cachedRecords (records : List (ℕ × ℕ)) (n : ℕ) (hn : 8 ≤ n)
    (bound : ∀ a b, (a,b) ∈ records → a < n ∧ b < n)
    (hG : Acyclic (edgeGraph (originalEdges n records))) :
    Option (Finset (Fin n × Fin n) × ℕ) :=
  let scales := population_halving_printed_scales n hn
  (cycleCover records n (Nat.nthRoot 3 (8*n^2)) bound scales.2.1 scales.2.2.1).map fun out =>
    let T := DecodedCover.context out.property hG
    let r := result (ChainForwardScore.prepare T (packedEdge records n)) (Nat.nthRoot 3 n)
    (T.base ∪ r.edges,slots r)

theorem cachedRecords_spec (records : List (ℕ × ℕ)) (n : ℕ) (hn : 8 ≤ n)
    (bound : ∀ a b, (a,b) ∈ records → a < n ∧ b < n)
    (hG : Acyclic (edgeGraph (originalEdges n records)))
    (ho : ∀ a b, (a,b) ∈ records → a ≠ b → a < b) :
    let D := Nat.nthRoot 3 n
    let ell := Nat.nthRoot 3 (8*n^2)
    let scales := population_halving_printed_scales n hn
    let B := 2^130*n+2
    ∃ H W, cachedRecords records n hn bound hG = some (H,W) ∧
      cycleOriginalRun records n ell D bound scales.2.1 scales.2.2.1 hG = some H ∧
      W ≤ (B+2)*n^3+2*B*n^4 ∧ H.card ≤ (6*PathFour.height n+1+10*2^126)*n+2 := by
  let D := Nat.nthRoot 3 n
  let ell := Nat.nthRoot 3 (8*n^2)
  obtain ⟨hD,he,hle,hw,_⟩ := population_halving_printed_scales n hn
  obtain ⟨H,hH,_,hc,_⟩ := original_printed_scales records n hn bound hG
  obtain ⟨out,hout,hEq⟩ := Option.map_eq_some_iff.mp hH
  let T := DecodedCover.context out.property hG
  have hN : n ≤ (D+1)^3 := (Nat.lt_pow_nthRoot_add_one (by decide) _).le
  have horder (u v : Fin n) (hne : u ≠ v) (h : rawEdge records n u v = true) : u < v :=
    ho u.val v.val (of_decide_eq_true h).1 (fun he => hne (Fin.ext he))
  have hw' : out.val.slots ≤ 8*D^2 := out.property.1.trans
    (hw.trans (Nat.mul_le_mul_right _ (by decide)))
  have hrun := original_algorithm T (rawEdge records n) (rawEdge_iff records n)
    horder D hD hN hw' (DecodedCover.context_cover out.property hG)
  refine ⟨H,_,?_,hH,hrun.2.2.2.2.2.1,hc⟩
  unfold cachedRecords
  rw [packedEdge_eq]
  refine Option.map_eq_some_iff.mpr ⟨out,hout,?_⟩
  exact Prod.ext ((congrArg (fun J => T.base ∪ J) hrun.1).trans hEq) rfl

end GreedyShortcuts.ChainCoverFlow.SparseInput
