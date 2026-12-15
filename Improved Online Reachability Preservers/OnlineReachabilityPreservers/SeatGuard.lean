import OnlineReachabilityPreservers.SeatContact
import OnlineReachabilityPreservers.QuayEnds
import OnlineReachabilityPreservers.FjordPieces

/-! A marked comparison need only pass one of three tests. The first
uses the initial vertex. The other two concern the terminal vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset River MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def Guard (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ ⦃R s t⦄, s ∈ T R → t ∈ T R → Before rows R s t →
    (rows R).idxOf s/W = (rows R).idxOf t/W →
    Landing rows W s R ∨ (∀ P, t ∈ T P → ¬Landing rows W t P) ∨
      (∀ P, ¬Contact rows W t R P)

theorem split (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (cross : ∀ i, ∀ x ∈ T i, Crossing rows W i x)
    (test : Guard rows W T) : BridgeFree (Before (marked rows W T)) 8 := by
  intro d small
  refine ⟨fun b => ?_⟩
  obtain ⟨_,hs,source⟩ := mem_marked.mp b.riverStep.1
  obtain ⟨_,ht,target⟩ := mem_marked.mp b.riverStep.2.1
  have dep := cross _ _ target
  have st := Bay.project ss b.riverStep
  have same := hs.trans ht.symm
  obtain ⟨⟨P,mark,land⟩,w,eq,_⟩ := Bay.contact ss meet safe free small b dep
  rcases test source target st same with arr|no|clear
  · exact Fjord.no_competitor meet safe free st same dep arr (by decide) w
  · exact no P mark land
  have seven : BridgeFree (Before rows) 7 := fun _ h => free (by omega)
  have minimal {l} (q : OtherRowWalk rows b.river.fst (b.vertex 0)
      (b.vertex (Fin.last (d+1))) l) : 7 ≤ l := by
    by_contra! bad
    exact (safe.noWalkSeven (@meet) seven (by omega) st).false q
  exact clear _ (contact meet safe seven w (fun q => minimal q) eq rfl st same.symm dep)

theorem guarded_clean (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (cross : ∀ i, ∀ x ∈ T i, Crossing rows (4*M/p) i x)
    (test : Guard rows (4*M/p) T) (gain : 13*M ≤ 40*∑ i, (T i).card) : Result n p M := by
  let W := 4*M/p
  let b (i) := Quay.blocks (rows i).length W
  have size : (∑ i, (b i-1))*W ≤ M := by
    rw [sum_mul]
    refine le_trans (sum_le_sum fun i _ => ?_) upper
    dsimp [b,Quay.blocks]
    split
    · simp
    · rw [Nat.add_sub_cancel]
      exact (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)
  by_contra fail
  have bound := Quay.charge ss sub (split ss meet safe free cross test) hn hp dense long
    upper fail (fun _ => 1) b (fun i x h =>
      ⟨Quay.first (cross i x h),Quay.place (List.mem_toFinset.mp (sub i h))⟩)
    (by change 2*((∑ i, (b i-1))*W) ≤ 7*M; omega)
  change 1000*(∑ i, (T i).card) < 257*M + 68*((∑ i, (b i - 1))*W) at bound
  omega

end OnlineReachabilityPreservers.Seat
