import OnlineReachabilityPreservers.RungsOutput
import OnlineReachabilityPreservers.RungsWitness
import OnlineReachabilityPreservers.HalfSixIntervalPacking

/-! Unless a large remainder has a width menu, pack disjoint certificates. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset Crest Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p t M : ℕ} {rows : Family n p}

def Packed (rows : Family n p) (M t : ℕ) :=
  ∃ B : Finset (Finset (Cell n p)),
    (∀ U ∈ B, U ⊆ pieceIncidences rows univ ∧ U.card = t*t ∧ Trace rows (M/p) t t t U) ∧
    (B : Set (Finset (Cell n p))).PairwiseDisjoint id ∧
    20*mass rows < 20*(t*t*B.card) + M

theorem pack (ht : 0 < t) (ss : ∀ i, (rows i).Nodup)
    (force : ∀ S ⊆ pieceIncidences rows univ, M ≤ 20*S.card → Trace rows (M/p) t t t S) :
    Packed rows M t := by
  classical
  let A := pieceIncidences rows univ
  let F := univ.filter fun U => U ⊆ A ∧ U.card = t*t ∧ Trace rows (M/p) t t t U
  have member (U) (h : U ∈ F) := (mem_filter.mp h).2
  obtain ⟨B,sub,disj,_,hit,cost⟩ := exists_maximum_disjoint_pattern_packing F (t*t)
    (fun U h => card_pos.mp ((member U h).2.1.symm ▸ Nat.mul_pos ht ht))
    (fun U h => (member U h).2.1.le)
  refine ⟨B,fun U h => member U (sub h),disj,?_⟩
  let D := B.biUnion id
  have rest : 20*(A \ D).card < M := by
    by_contra! big
    obtain ⟨U,part,count,pattern⟩ := (force (A \ D) sdiff_subset big).extract
    obtain ⟨v,hv⟩ := hit U (mem_filter.mpr ⟨mem_univ _,part.trans sdiff_subset,count,pattern⟩)
    exact (mem_sdiff.mp (part (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
  have total : mass rows = A.card := (pieceIncidences_card ss univ).symm
  have bound : A.card ≤ (A \ D).card + D.card :=
    (card_le_card (show A ⊆ A \ D ∪ D from fun v h => by
      by_cases x : v ∈ D
      · exact mem_union_right _ x
      exact mem_union_left _ (mem_sdiff.mpr ⟨h,x⟩))).trans (card_union_le ..)
  change D.card ≤ _ at cost
  omega

theorem forced (nd : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : mass rows ≤ M) (ht : 0 < t)
    (bad : ¬ RowBand.Clean n p 6 M (loss t)) :
    ∀ S ⊆ pieceIncidences rows univ, M ≤ 20*S.card → Trace rows (M/p) t t t S := by
  intro S sub big
  by_contra no
  rw [by_fibers S] at big
  exact bad (output rows nd ok unique safe hn hp dense long upper (fiber S)
    (fun i x h => List.mem_toFinset.mpr (mem_pieceIncidences.mp (sub (fiber_mem.mp h))).2) big ht no)

end OnlineReachabilityPreservers.Rungs
