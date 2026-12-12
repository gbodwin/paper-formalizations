import LightEFTSpanners.CorrectedGraphFlow
import LightEFTSpanners.ExecutableVoting

/-! A bounded, polynomial number of integral flow searches replaces
the all-cuts test on a proposed preserver. This does not enumerate
fault sets or assume a candidate is correct. -/
namespace LightEFTSpanners.Flow
open SimpleGraph Finset Raw
variable {n : ℕ}

def preserver (G Q : SimpleGraph (V n)) [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (q : ℕ) : Bool :=
  decide ((∀ u v, Q.Adj u v → G.Adj u v) ∧
    ∀ u v, G.Adj u v → ¬ Q.Adj u v → connected Q u v (q+1) = true)

def checkSubset (xs : List (Row n)) (F : Finset (Key n)) (q : ℕ) :=
  preserver (ExecutableVoting.graph (keys xs)) (ExecutableVoting.graph F) q

theorem preserver_iff (G Q : SimpleGraph (V n)) [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (q : ℕ) : preserver G Q q = true ↔ IsFTConnectivityPreserver G Q q := by
  rw [preserver,decide_eq_true_eq]
  constructor
  · rintro ⟨hs,h⟩
    have hl : Q ≤ G := fun {a b} => hs a b
    refine ⟨hl,?_⟩
    intro F hF a b
    refine ⟨?_,Reachable.mono (afterFaults_mono hl F)⟩
    rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons u v z huv _ ih =>
      apply Reachable.trans _ ih
      by_cases hm : Q.Adj u v
      · exact Adj.reachable ⟨hm,huv.2⟩
      apply (connected_iff Q u v _).mp (h u v huv.1 hm)
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Nat.lt_succ_of_le hF
  · intro h
    exact ⟨fun _ _ he => h.1 he,fun u v he hn =>
      (connected_iff Q u v _).mpr (h.missing_edge_edgeReachable he hn)⟩

theorem checkSubset_iff (xs : List (Row n)) (F : Finset (Key n)) (q : ℕ) :
    checkSubset xs F q = true ↔
      IsFTConnectivityPreserver (Raw.graph xs) (LightSpanners.edgeGraph F) q :=
  preserver_iff (ExecutableVoting.graph (keys xs)) (ExecutableVoting.graph F) q

theorem subset_equivalence {xs : List (Row n)} (hv : Valid xs) (F : Finset (Key n))
    (hF : F ⊆ keys xs) (q : ℕ) :
    checkSubset xs F q = Reference.feasible xs q F := by
  classical
  have h : LightSpanners.edgeGraph F ≤ Raw.graph xs := by
    intro a b he
    exact ⟨hF he.1,he.2⟩
  have he : (LightSpanners.edgeGraph F).edgeFinset = F := by
    ext e
    rw [mem_edgeFinset,LightSpanners.mem_edgeGraph]
    rw [keys_eq hv] at hF
    exact ⟨And.left,fun h => ⟨h,(Raw.graph xs).not_isDiag_of_mem_edgeFinset (hF h)⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [checkSubset_iff,Reference.feasible_iff hv,← SeedRounding.covered_iff h,he]

end LightEFTSpanners.Flow
