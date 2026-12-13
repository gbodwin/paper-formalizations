import OnlineReachabilityPreservers.OrderedVolume
import OnlineReachabilityPreservers.OrderedProjection

/-! Keep the cycle exclusion when passing to equal positive lengths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open HalfCrossing Comparison
variable {M r g : ℕ}

def Uniform (n p k g M C : ℕ) : Prop :=
  ∃ q ≤ p, ∃ out : Family n q, (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
    NoCycle out g ∧ M ≤ C * mass out ∧ mass out ≤ M ∧
    ∀ i, q * (out i).length = mass out

theorem uniform (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (one : Unique rows) (safe : NoCycle rows g) (hp : 0 < p) (long : p ≤ M) (cap : mass rows ≤ M)
    (T : Fin p → Finset (Fin n)) (incl : ∀ i, T i ⊆ (rows i).toFinset)
    (share : M ≤ r * ∑ i, (T i).card)
    (quiet : ∀ i x, x ∈ T i → ¬ Cross rows (M/p) i x (k-4)) :
    Uniform n p k g M (8*r^2) := by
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
  have legal : HalfBridgeFree (Before pieces) k :=
    HalfCrossing.split ss one free (by omega) quiet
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
  have allowed : HalfBridgeFree (Before (fun i => pieces (e i))) k := by
    intro d le b early
    exact legal le (b.mapPaths e e.injective (fun _ _ _ step => step)) (e.strictMono early)
  let out (i : Fin q) := (pieces (e i)).take h
  have sub (i) : (out i).Sublist (pieces (e i)) := List.take_sublist ..
  have cut (i) : (out i).Sublist (splitListPaths rows W (e i)) := (sub i).trans (inside _)
  have len (i) : (out i).length = h := by simp [out,List.length_take,min_eq_left (big i)]
  have count : mass out = q*h := by simp [mass,len]
  have room : q*h ≤ M := by
    have hw := (big ⟨0,pq⟩).trans ((inside _).length_le.trans
      (localPathBlock_length _ (ss _) pos _))
    exact (Nat.mul_le_mul fit hw).trans (Nat.mul_div_le M p)
  refine ⟨q,fit,out,fun i => (sub i).nodup (simple _),
    localOrderAdmissible_of_sublist (paths := fun i => pieces (e i)) (half := true)
      (fun _ => simple _) sub allowed,?_,by rwa [count],by rwa [count],fun i => by rw [count,len]⟩
  refine project_cycle safe (fun i => (e i).fst) ?_
  intro j x y step
  exact (splitListPaths_disjointContiguousPieces rows W).project ss
    (listBefore_of_sublist (paths := fun i => splitListPaths rows W (e i)) (cut := out)
      (List.filter_sublist.nodup (ss (e j).fst)) (cut j) step)

end OnlineReachabilityPreservers.OrderedExpansion
