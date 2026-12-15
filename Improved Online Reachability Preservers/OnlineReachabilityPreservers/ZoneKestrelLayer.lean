import OnlineReachabilityPreservers.ZoneKestrelClean
import OnlineReachabilityPreservers.BalancedIncidenceLayerPaths

/-! Remove the smallest of 32 equitable layers to pay both rounding losses at once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem afterDrop {d b x y : ℕ} (hb : 0 < b) (dense : 8*b ≤ M)
    (bound : b*d ≤ 12*M) (share : d/32 ≤ x) (bill : y+x = d) :
    y ≤ 3*(4*M/b) := by
  have scale : 31*d ≤ 96*(4*M/b) := by
    apply Nat.le_of_mul_le_mul_left _ hb
    nlinarith only [River.floor_bound hb dense,bound]
  omega

theorem removeLayer (ss : ∀ i, (rows i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : 8*n ≤ mass rows) (long : 8*p ≤ mass rows)
    (deg : ∀ v, n*(hits rows v).card ≤ 12*mass rows)
    (len : ∀ i, p*(rows i).length ≤ 12*mass rows) :
    ∃ out, (∀ i, (out i).Sublist (rows i)) ∧ 31*mass rows ≤ 32*mass out ∧
      (∀ v, (hits out v).card ≤ 3*(4*mass rows/n)) ∧
      (∀ i, (SharedBins.marks out i).card ≤ 3*(4*mass rows/p)) := by
  obtain ⟨layer,sub,size,count,partition,_⟩ :=
    exists_equitable_incidence_layer_sublists rows ss (by decide : 0 < 32)
  have total : (∑ c, mass (layer c)) = mass rows := by
    unfold mass
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (partition i).1
  obtain ⟨c,_,low⟩ := exists_min_image univ (fun c => mass (layer c)) univ_nonempty
  have small := sum_le_sum (s:=univ) low
  rw [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at small
  let out (i) := (rows i).filter fun v => decide (v ∉ layer c i)
  have part (i) : (out i).Sublist (rows i) := List.filter_sublist
  have rowBill (i) : (out i).length + (layer c i).length = (rows i).length := by
    have eq : (out i).toFinset = (rows i).toFinset \ (layer c i).toFinset := by
      ext v
      simp [out]
    rw [← List.toFinset_card_of_nodup ((part i).nodup (ss i)),
      ← List.toFinset_card_of_nodup ((sub c i).nodup (ss i)),
      ← List.toFinset_card_of_nodup (ss i),eq]
    exact card_sdiff_add_card_eq_card fun v m =>
      List.mem_toFinset.mpr ((sub c i).subset (List.mem_toFinset.mp m))
  have paid : mass out + mass (layer c) = mass rows := by
    unfold mass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => rowBill i
  refine ⟨out,part,by omega,fun v => ?_,fun i => ?_⟩
  · apply afterDrop hn dense (deg v) (count c v).1
    have eq : hits out v = hits rows v \ hits (layer c) v := by
      ext i
      simp [hits,mem_occurrences,SharedBins.marks,out]
    rw [eq]
    apply card_sdiff_add_card_eq_card
    intro i m
    exact mem_occurrences.mpr (List.mem_toFinset.mpr
      ((sub c i).subset (List.mem_toFinset.mp ((mem_occurrences (marks:=SharedBins.marks (layer c)) (i:=i)).mp m))))
  unfold SharedBins.marks
  rw [List.toFinset_card_of_nodup ((part i).nodup (ss i))]
  exact afterDrop hp long (len i) (size c i).1 (rowBill i)

end OnlineReachabilityPreservers.Kestrel
