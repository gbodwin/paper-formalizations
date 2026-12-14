import OnlineReachabilityPreservers.ZigzagCover

/-! A loss bound expressed solely in the input lists and chosen sets.
The total number of possible terminal labels need only be counted once
per marked landing, even across different source paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L T : ℕ} {rows : Fin p → List (Fin n)}
  {E : Finset (Fin p × Fin n)} {B : Finset (Fin p × Fin n × Fin n)}

private theorem route {x y : Fin n} {l : List (Fin p)} {A}
    (tr : Interior.Trace rows x y l A) : Route rows x y l := by
  induction tr with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

/-- Marking all pairs is always a cover at threshold one. -/
theorem all_cover (rows : Fin p → List (Fin n)) (h : ℕ) :
    Cover rows h 1 (pairs rows rows h) ∅ := by
  refine ⟨Subset.refl _,?_⟩
  intro x l A tr nd ne len
  cases tr with
  | nil => contradiction
  | @cons i x y z l A step tail =>
    obtain ⟨off,clean⟩ := List.nodup_cons.mp nd
    have m : (i,x,y) ∈ pairs rows rows h :=
      mem_filter.mpr ⟨mem_univ _,step.2.1,step,l,route tail,clean,off,by simpa using len⟩
    refine ⟨(i,y),mem_inter.mpr ⟨by simp,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩⟩
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,m⟩⟩

noncomputable def loss (rows : Fin p → List (Fin n)) (h D L T : ℕ)
    (B : Finset (Fin p × Fin n × Fin n)) (E : Finset (Fin p × Fin n)) :=
  cost n p h D L + E.card + ((4*h)^2 * (terminals rows B).card)/(T*D*L*D)

theorem Cover.prune (cov : Cover rows h T B E)
    (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (pos : 0 < T*D*L*D) :
    ∃ core : Fin p → List (Fin n), (∀ i, (core i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (core i).length) + loss rows h D L T B E ∧
      NoCycle core h := by
  obtain ⟨kept,sub,pay,rich⟩ := DescendingReturn.prune ss
    (fun _ le => ok (le.trans (by omega))) h D L
  have upper := (Nat.le_div_iff_mul_le pos).mpr (paid ok large rich cov.valid T)
  let F := E ∪ heavy B T
  have nd (i) := (sub i).nodup (ss i)
  have price := erasePieceIncidences_mass_add_loss nd univ F
  have incl : pieceIncidences kept univ ∩ F ⊆ E ∪ (pieceIncidences kept univ ∩ heavy B T) := by
    intro q m
    obtain ⟨on,hq⟩ := mem_inter.mp m
    exact mem_union.mpr ((mem_union.mp hq).imp_right fun z => mem_inter.mpr ⟨on,z⟩)
  have bound := (card_le_card incl).trans (card_union_le ..)
  refine ⟨_,fun i => (erasePieceIncidences_sublist kept F i).trans (sub i),?_,cov.safe ss sub⟩
  unfold loss
  omega

/-- Global cap for use when support data are unavailable. -/
theorem terminals_bound (rows : Fin p → List (Fin n)) (B : Finset (Fin p × Fin n × Fin n)) :
    (terminals rows B).card ≤ n*p := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ (terminals rows B)

end OnlineReachabilityPreservers.DescendingReturn
