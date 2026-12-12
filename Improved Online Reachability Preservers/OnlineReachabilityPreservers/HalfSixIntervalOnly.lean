import OnlineReachabilityPreservers.HalfSixMixedSample
import OnlineReachabilityPreservers.HalfSixSingleLog
import OnlineReachabilityPreservers.WidthBlockProfiles

/-! Split the rows first, then use the half-six degree theorem.
This order does not require any terminal-vertex condition. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem interval_only_split (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (one : LinearRows rows)
    (safe : FullThreeReturnIntervalsAvoidDirectedTriangles rows) (L : ℕ) :
    HalfBridgeFree (Before (splitListPaths rows L)) 6 := by
  let parent : ListBlockIndex rows L → Fin p := Sigma.fst
  let pieces := splitListPaths rows L
  have step {i x y} (h : Before pieces i x y) : Before rows (parent i) x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex rows L => rows j.fst)
      (ss i.fst) List.filter_sublist h
  have together {i j q x y} (_same : parent i=parent j) (different : parent i≠parent q)
      (old : Before rows (parent i) x y) (back : Before pieces q y x)
      (_left : x∈pieces i) (_right : y∈pieces j) : i=j := by
    have rev := step back
    exact (listBefore_ne old (one different old.1 rev.2.1 old.2.1 rev.1)).elim
  have noReturn : NoCrossedTwoStepReturnWithThreeInterval rows pieces parent := by
    intro i j a c x y z _ _ otherA otherC distinct _ _ reverse first last bridge
    obtain ⟨b,usesInterval⟩ := bridge
    let cycle := DirectedRowTriangle.ofSteps distinct otherA.symm otherC.symm (step first) (step last) reverse
    exact safe b cycle 2 usesInterval
  exact free.split_list_paths_six_of_no_crossed_two_step_with_three_interval parent
    (block_parent_mono (fun i => (rows i).toFinset) L) (fun {_ _ _} => step)
    (fun {_ _ _} => splitListPaths_disjoint) (fun {_ _ _ _ _} => together)
    (fun {_ _} => contiguousBlocks_separated) noReturn

/-- If there are at least two cells per budgeted row on average,
take exactly p full blocks of a common length. -/
theorem interval_uniform (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (one : LinearRows rows)
    (safe : FullThreeReturnIntervalsAvoidDirectedTriangles rows) (hp : 0 < p)
    (large : 2*p ≤ ∑ i, (rows i).length) :
    let K := ∑ i, (rows i).length
    ∃ out : Fin p → List (Fin n), (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) 6 ∧ (∀ i, (out i).length = K/(2*p)) ∧
      K ≤ 4*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ K := by
  let K := ∑ i, (rows i).length
  let L := K/(2*p)
  let pieces := splitListPaths rows L
  have pos : 0 < L := Nat.div_pos large (by omega)
  have fit : 2*p*L ≤ K := Nat.mul_div_le K (2*p)
  have lower : K < 2*p*(L+1) := Nat.lt_mul_div_succ K (by omega)
  obtain ⟨full,eq,rem⟩ := splitListPaths_full_block_profile rows ss pos
  have room : p ≤ full.card := by
    have pay : K ≤ Fintype.card (ListBlockIndex rows L)*L := calc
      K = ∑ j, (pieces j).length := (splitListPaths_size rows ss L).symm
      _ ≤ ∑ _j : ListBlockIndex rows L, L :=
        sum_le_sum fun j _ => localPathBlock_length _ (ss j.fst) pos _
      _ = _ := by simp
    have h := card_sdiff_add_card_eq_card (subset_univ full)
    rw [rem,Fintype.card_fin,card_univ] at h
    by_contra! few
    have : Fintype.card (ListBlockIndex rows L) < 2*p := by omega
    exact (Nat.mul_lt_mul_of_pos_right this pos).not_ge (fit.trans pay)
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq room
  let e := S.orderEmbOfFin size
  let out (i : Fin p) := pieces (e i)
  have len (i) : (out i).length = L := eq _ (sub (S.orderEmbOfFin_mem size i))
  have total : (∑ i, (out i).length) = p*L := by simp [len]
  refine ⟨out,fun i => List.filter_sublist.nodup (ss (e i).fst),?_,len,?_,?_⟩
  · intro k small b early
    exact interval_only_split ss free one safe L small
      (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
  · rw [total]
    change K ≤ _
    nlinarith only [lower,Nat.mul_le_mul_left p (show 1 ≤ L from pos)]
  rw [total]
  change _ ≤ K
  nlinarith only [fit]

end OnlineReachabilityPreservers.IncidenceSample
