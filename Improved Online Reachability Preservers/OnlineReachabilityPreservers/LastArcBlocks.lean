import OnlineReachabilityPreservers.LastArcSplit
import OnlineReachabilityPreservers.RowBandBoundary

/-! Pass from reserved positions in the original blocks to equal lengths.
All widths are calculated before the reservation and the final cut. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison RowBand
variable {M r : ℕ}

/-- Both intact sides are within their respective blocks. -/
def Exposed (src rows : Family n p) (W : ℕ) (i j a : Fin p) (x y z : Fin n) :=
  Rising rows i j a x y z ∧ block src W i x < block src W i y ∧
    Step src rows W j y z ∧ Step src rows W a x z

theorem legal (ss : ∀ i, (src i).Nodup) (base : Support src rows 6)
    (sub : ∀ i, (rows i).Sublist (src i)) (ready : Ready src rows W 2)
    (avoid : ∀ ⦃i j a x y z⦄, Exposed src rows W i j a x y z → False) :
    HalfBridgeFree (Before (marked src W (fun i => (rows i).toFinset))) 6 := by
  let T (i) := (rows i).toFinset
  have ok : HalfBridgeFree (Before rows) 6 :=
    localOrderAdmissible_of_sublist (half := true) ss sub base.free
  refine LastArc.split (fun j => j.fst) base sub ready ok
    (block_parent_mono (fun i => (src i).toFinset) W) ?_ ?_ ?_
  · intro j x y step
    have l := mem_marked.mp step.1
    have r := mem_marked.mp step.2.1
    have orig : Before src j.fst x y :=
      (splitListPaths_disjointContiguousPieces src W).project ss
        (listBefore_of_sublist (paths := splitListPaths src W) (cut := marked src W T)
          (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
    exact ⟨(listBefore_sublist_iff (paths := src) (cut := rows) (ss j.fst) (sub j.fst)
      (List.mem_toFinset.mp l.2.2) (List.mem_toFinset.mp r.2.2)).mpr orig,
      l.2.1.trans r.2.1.symm⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ x y ne same a b
    change i = j at same
    subst j
    intro e
    apply ne
    exact congrArg (fun z => (⟨i,z⟩ : ListBlockIndex src W))
      (Fin.ext ((mem_marked.mp a).2.1.symm.trans (e.trans (mem_marked.mp b).2.1)))
  exact fun _ _ _ _ _ _ tri lt last direct => avoid ⟨tri,lt,last,direct⟩

theorem trim (ss : ∀ i, (rows i).Nodup) (hp : 0 < p) (long : p ≤ M) (cap : mass rows ≤ M)
    (T : Fin p → Finset (Fin n)) (incl : ∀ i, T i ⊆ (rows i).toFinset)
    (share : M ≤ r * ∑ i, (T i).card)
    (legal : HalfBridgeFree (Before (marked rows (M/p) T)) 6) :
    Flat n p 6 M (8*r^2) := by
  let W := M/p
  have pos : 0 < W := Nat.div_pos long hp
  let pieces := marked rows W T
  have inside (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have simple (j) : (pieces j).Nodup := (inside j).nodup (List.filter_sublist.nodup (ss _))
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (incl i) W
  have upper : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (inside j).length_le).trans
      ((splitListPaths_size rows ss W).trans_le cap)
  have bound := blockIndex_card_precise (fun i => (rows i).toFinset) pos
  simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
  change Fintype.card (ListBlockIndex rows W) ≤ p + mass rows / W at bound
  have slots : Fintype.card (ListBlockIndex rows W)*W ≤ 2*M := by
    refine (Nat.mul_le_mul_right W bound).trans ?_
    rw [Nat.add_mul]
    have a : p*W ≤ M := Nat.mul_div_le M p
    have b := Nat.div_mul_le_self (mass rows) W
    omega
  have supply : M ≤ 2*(p*W) := by
    have a : M < p*(W+1) := Nat.lt_mul_div_succ M hp
    have b := Nat.le_mul_of_pos_right p pos
    rw [mul_add,mul_one] at a
    omega
  rw [← total] at share
  have pr := Nat.pos_of_mul_pos_right ((hp.trans_le long).trans_le share)
  obtain ⟨q,fit,e,h,ph,big,keep⟩ := capacity_sample (p := p) (fun j => (pieces j).length)
    pos (Nat.mul_pos (by decide : 0 < 2) pr)
    (slots.trans ((Nat.mul_le_mul_left 2 share).trans_eq (mul_assoc 2 r _).symm))
    (fun j => (inside j).length_le.trans (localPathBlock_length _ (ss _) pos _))
    (upper.trans supply)
  have low : M ≤ 8*r^2*(q*h) := by
    exact share.trans ((Nat.mul_le_mul_left r keep).trans_eq (by ring))
  have pq := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left ((hp.trans_le long).trans_le low))
  have allowed : HalfBridgeFree (Before (fun i => pieces (e i))) 6 := by
    intro d le b early
    exact legal le (b.mapPaths e e.injective (fun _ _ _ step => step)) (e.strictMono early)
  exact ⟨n,le_rfl,q,fit,h,pq,ph,low,shorten (fun i => simple (e i)) allowed big⟩


theorem flat (ss : ∀ i, (src i).Nodup) (base : Support src rows 6)
    (sub : ∀ i, (rows i).Sublist (src i)) (ready : Ready src rows (M/p) 2)
    (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M) (share : M ≤ r * mass rows)
    (avoid : ∀ ⦃i j a x y z⦄, Exposed src rows (M/p) i j a x y z → False) :
    Flat n p 6 M (8*r^2) := by
  apply trim ss hp long cap (fun i => (rows i).toFinset)
    (fun i _ m => List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp m)))
    _ (legal ss base sub ready avoid)
  simpa only [mass,List.toFinset_card_of_nodup ((sub _).nodup (ss _))] using share

end OnlineReachabilityPreservers.LastArc
