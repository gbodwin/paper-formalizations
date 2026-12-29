import PolynomialVFT.Simulate
import PolynomialVFT.Instantiate
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

namespace Oracle
variable {I : Type} [Fintype I] (o : Oracle V) (S : I → Finset V)

/-- Two membership-list lengths and one query per common index. -/
def scans (e : Sym2 V) :=
  co S {(ends e).1} + co S {(ends e).2} + hits S e

variable [Fintype V]
theorem scan_bound (e : Sym2 V) :
    scans S e ≤ 3*univ.sup (fun u => co S {u}) := by
  let M := univ.sup fun u => co S {u}
  have hu (u) : co S {u} ≤ M := Finset.le_sup (f := fun u => co S {u}) (mem_univ u)
  have hh : hits S e ≤ co S {(ends e).1} := by
    apply count_mono
    intro i hi
    apply singleton_subset_iff.mpr
    apply hi
    have h := label e
    have hv : (ends e).1 ∈ s((ends e).1,(ends e).2).toFinset := by simp [Sym2.toFinset_mk_eq]
    rw [h] at hv
    exact hv
  unfold scans
  have := hu (ends e).1
  have := hu (ends e).2
  change _ ≤ 3*M
  omega


def result (G : SimpleGraph V) (w : Sym2 V → ℝ) (k d : ℕ) : SimpleGraph V :=
  edgeGraph (o.simulate S (2*k-1) d (greedyInput G w)).1

def invoice (G : SimpleGraph V) (w : Sym2 V → ℝ) (k d prep : ℕ) : ℕ :=
  let z := o.simulate S (2*k-1) d (greedyInput G w)
  prep + (∑ e ∈ G.edgeFinset, scans S e) + ∑ i, o.paid (z.2 i)

/-- No cost assumption about outputs is required. The oracle contract is
local to initialization, insertion and read-only queries. -/
theorem refinement (G : SimpleGraph V) (w : Sym2 V → ℝ) (k d prep : ℕ) (hk : 1 ≤ k) :
    o.result S G w k d = output G w (fast S (2*k-1) d) ∧
    o.invoice S G w k d prep ≤ work G (output G w (fast S (2*k-1) d)) k prep S := by
  obtain ⟨h1,_,h3⟩ := o.invariant S k d hk (greedyInput G w)
    ((greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList)
  constructor
  · rw [result,h1,output]
  · let z := o.simulate S (2*k-1) d (greedyInput G w)
    have hh : ∑ i, o.paid (z.2 i) ≤ o.amortized z.2 :=
      sum_le_sum (fun i _ => Nat.le_add_right _ _)
    have hscan := sum_le_sum (s := G.edgeFinset) (fun e _ => scan_bound S e)
    rw [sum_const,smul_eq_mul] at hscan
    rw [h1] at h3
    unfold invoice work
    rw [label_eq]
    dsimp only
    nlinarith only [hh.trans h3,hscan]

variable {f U k : ℕ}

/-- Combined correctness and amortized cost, quantifying over every valid
implementation and all random tapes, including exceptional outcomes. -/
theorem randomized_refinement [NeZero f] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hk : 1 ≤ k) (hd : Dense G f)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    WHP (Fintype.card V) (fun x : Batch V f (rounds V f) =>
      Result G (o.result (sample ∘ x) G w k 32) w k f sizeC) ∧
    (∑ x : Batch V f (rounds V f), o.invoice (sample ∘ x) G w k 32
      (Fintype.card V * amount f (rounds V f))) ≤
      Fintype.card (Batch V f (rounds V f)) * (3*(16*98304*logs V*sizeC*
        target (Fintype.card V) G.edgeFinset.card k f U)) := by
  constructor
  · have he (x : Batch V f (rounds V f)) :
        o.result (sample ∘ x) G w k 32 = fastOutput G w k x :=
      (o.refinement _ G w k 32 0 hk).1
    simp_rw [he]
    exact fast_whp G w hw hk hd.1
  · apply le_trans _ (lemma45 G w hw hk hd.1 hd.2 hu)
    exact sum_le_sum fun x _ => (o.refinement (sample ∘ x) G w k 32 _ hk).2

theorem deterministic_refinement {R : Type} [Fintype R] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (hk : 1 ≤ k) {D B : ℕ} {h : I → V → R}
    (hp : package G w k f D B h) (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    Result G (o.result (bucketSets h) G w k (10*(2+2*D))) w k f
      (2*(160*D^2*(10*(2+2*D)))*20^2) ∧
    f * o.invoice (bucketSets h) G w k (10*(2+2*D))
      ((200*D+40)*Fintype.card I*f*Fintype.card V) ≤
      16*((200*D+40)*B)*(1+2*(160*D^2*(10*(2+2*D)))*20^2)*
        target (Fintype.card V) G.edgeFinset.card k f U := by
  have h0 := o.refinement (bucketSets h) G w k (10*(2+2*D))
    ((200*D+40)*Fintype.card I*f*Fintype.card V) hk
  rw [h0.1]
  exact ⟨hp.2.1.2.2.2,(Nat.mul_le_mul_left _ h0.2).trans (hp.2.2 U hu)⟩
end Oracle
end PolynomialVFT
