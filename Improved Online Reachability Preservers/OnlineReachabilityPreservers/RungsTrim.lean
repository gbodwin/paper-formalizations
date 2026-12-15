import OnlineReachabilityPreservers.HalfSixCapacityTrim
import OnlineReachabilityPreservers.RowBandCleaning
import OnlineReachabilityPreservers.CrestSample

/-! Bound capacity against both the selected mass and the original mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset
local notation "Before" => SourceAudit.BeforeIn

def loss (t : ℕ) := 768000*((32000*t)*106)

theorem prefix_cost : Crest.loss 18 64100 = 106 := by decide

theorem trim {J : Type*} [Fintype J] [LinearOrder J] {n p M W t : ℕ}
    (pieces : J → List (Fin n)) (nd : ∀ j, (pieces j).Nodup)
    (free : HalfBridgeFree (Before pieces) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (wide : M/p ≤ W) (ht : 0 < t)
    (count : Fintype.card J * W ≤ 8*M + 100*∑ j, (pieces j).length)
    (room : Fintype.card J * W ≤ 64100*(∑ j, (pieces j).length))
    (cap : ∀ j, (pieces j).length ≤ W)
    (mass : M ≤ 32000*t * ∑ j, (pieces j).length) (upper : (∑ j, (pieces j).length) ≤ M) :
    RowBand.Clean n p 6 M (loss t) := by
  by_cases high : M ≤ 100 * ∑ j, (pieces j).length
  · obtain ⟨v,hv,q,hq,out,ss,ok,low,top,caps⟩ :=
      halfSix_capacity_trim pieces nd free hn hp dense long wide
        (by decide : 0 < 900) (by omega) cap high upper
    exact ⟨v,hv,q,hq,out,ss,ok,low.trans
      (Nat.mul_le_mul_right _ (show 768000*(100*(4*900)) ≤ loss t by unfold loss;omega)),top,caps⟩
  have pw := (Nat.div_pos long hp).trans_le wide
  have supply : M ≤ 2*(p*W) := by
    have := Nat.mod_add_div M p
    have := Nat.mod_lt M hp
    have := Nat.mul_le_mul_left p wide
    have := Nat.le_mul_of_pos_right p pw
    omega
  have slots : Fintype.card J ≤ 18*p :=
    Nat.le_of_mul_le_mul_right (by rw [mul_assoc];omega) pw
  obtain ⟨q,fit,e,h,hq,_,big,keep⟩ := Crest.sample (fun j => (pieces j).length)
    (by decide : 0 < 64100) slots room cap (Nat.pos_of_mul_pos_left ((hp.trans_le long).trans_le mass))
  rw [prefix_cost] at keep
  have lower : M ≤ 32000*t*106*(q*h) := by
    rw [mul_assoc (32000*t)]
    exact mass.trans (Nat.mul_le_mul_left _ keep)
  let rows (i : Fin q) := (pieces (e i)).take h
  have sub (i) : (rows i).Sublist (pieces (e i)) := List.take_sublist ..
  have simple (i) := (sub i).nodup (nd _)
  have allowed : HalfBridgeFree (Before rows) 6 := by
    intro k hk b early
    exact free hk (b.mapPaths e e.injective (fun i _ _ step =>
      listBefore_of_sublist (paths := fun j => pieces (e j)) (nd _) (sub i) step)) (e.strictMono early)
  have len (i) : (rows i).length = h := by simp only [rows,List.length_take,min_eq_left (big i)]
  have total : (∑ i, (rows i).length) = q*h := by simp [len]
  have bounded : (∑ i, (rows i).length) ≤ M := by
    refine (sum_le_sum (fun i _ => (sub i).length_le)).trans ?_
    have image := sum_le_sum_of_subset (f := fun j => (pieces j).length)
      (subset_univ (univ.image e))
    rw [sum_image e.injective.injOn] at image
    exact image.trans upper
  have small (i : Fin q) : (univ.filter fun j => rows j ≠ []).card * (rows i).length ≤
      2 * ∑ j, (rows j).length := by
    rw [len,total]
    have count' : (univ.filter fun j => rows j ≠ []).card ≤ q := by
      simpa using card_le_univ (univ.filter fun j => rows j ≠ [])
    exact (Nat.mul_le_mul_right _ count').trans (by omega)
  rw [← total] at lower
  obtain ⟨v,hv,t,ht,out,valid,ok,keep,ceil,caps⟩ :=
    regularization_list_output_average_half_six_of_row_mean rows simple allowed hn hq dense
      (fit.trans long) lower bounded small
  exact ⟨v,hv,t,ht.trans fit,out,valid,ok,keep,ceil,caps⟩

end OnlineReachabilityPreservers.Rungs
