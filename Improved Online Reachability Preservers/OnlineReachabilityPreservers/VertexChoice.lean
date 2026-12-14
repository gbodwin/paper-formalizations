import OnlineReachabilityPreservers.VertexPrice

/-! Pay the smaller charge independently at every vertex. The threshold
depends only on parameters, so no knowledge of the pruned lists is needed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.VertexTrace
open Detour DescendingReturn Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L w : ℕ} {rows kept : Fin p → List (Fin n)}

def capped (rows : Fin p → List (Fin n)) (w R : ℕ) :=
  ∑ x, min ((labels rows x).card - w) R

def selected (rows : Fin p → List (Fin n)) (w R : ℕ) :=
  univ.filter fun x => R < (labels rows x).card - w

theorem split_cost (rows : Fin p → List (Fin n)) (w R : ℕ) :
    let S := selected rows w R
    excess rows w S + S.card*R = capped rows w R := by
  intro S
  let f := fun x => min ((labels rows x).card - w) R
  have low : excess rows w S = ∑ x ∈ univ \ S, f x := by
    apply sum_congr rfl
    intro x m
    have le : (labels rows x).card - w ≤ R :=
      le_of_not_gt fun gt => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,gt⟩)
    exact (min_eq_left le).symm
  have high : S.card*R = ∑ x ∈ S, f x := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ m => (min_eq_right (le_of_lt (mem_filter.mp m).2)).symm
  rw [low,high]
  exact sum_sdiff (subset_univ S)

theorem choose (ss : ∀ i, (rows i).Nodup)
    (ok : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (pos : 0 < D*L*D) (w : ℕ) :
    let S := selected rows w (toll p h D L)
    ∃ out : Fin p → List (Fin n), (∀ i, (out i).Sublist (rows i)) ∧
      Quiet rows out h S ∧ (∀ i x, x ∈ out i → (i,x) ∉ mask rows w S) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (out i).length) +
        cost n p h D L + capped rows w (toll p h D L) := by
  intro S
  obtain ⟨pre,sub,pay,rich⟩ := DescendingReturn.prune ss
    (fun _ le => ok (le.trans (by omega))) h D L
  let E := S.biUnion (screen rows pre h)
  let F := mask rows w S ∪ E
  have sum : E.card ≤ S.card * toll p h D L := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := S) (fun x _ => screen_bound ok large rich pos x)
  have price : F.card ≤ capped rows w (toll p h D L) :=
    (card_union_le ..).trans ((Nat.add_le_add mask_bound sum).trans_eq (split_cost ..))
  refine ⟨erasePieceIncidences pre F,fun i => (erasePieceIncidences_sublist pre F i).trans (sub i),
    ?_,?_,?_⟩
  · intro i x y mx my back
    obtain ⟨on,off⟩ := mem_erasePieceIncidences.mp my
    exact off (mem_union_right _ (mem_biUnion.mpr ⟨x,mx,caught on back⟩))
  · intro i x m hit
    exact (mem_erasePieceIncidences.mp m).2 (mem_union_left _ hit)
  have bill := erasePieceIncidences_mass_add_loss (fun i => (sub i).nodup (ss i)) univ F
  have le := (card_le_card (inter_subset_right (s₁ := pieceIncidences pre univ) (s₂ := F))).trans price
  omega

end OnlineReachabilityPreservers.VertexTrace
