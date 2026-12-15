import OnlineReachabilityPreservers.ZoneIrisFlat
import OnlineReachabilityPreservers.ZoneIrisReserve
import OnlineReachabilityPreservers.TailOutput

/-! A relative length ceiling leads to square-root logarithmic loss at cutoff eight. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open SevenRanks (flatCost)
open RowBand Comparison

def fee : ℕ := ((4*2)^2)^2*112

def height (b : ℕ) := Nat.sqrt (Nat.log 2 (2*(b*fee))) + 1

def capped (b : ℕ) := max fee (max 2 (fee * flatCost (height b)) * RowBand.loss 8 1)

theorem linear {M c : ℕ} (hn : 0 < n) (hp : 0 < p) (pos : 0 < M)
    (pc : 0 < c) (low : M ≤ c*max n p) : Clean n p 8 M c := by
  obtain ⟨a,ha,b,hb,out,ss,ok,pay,cap,caps⟩ := Cascade.linear (k:=8) hn hp pos pc low
  exact ⟨a,ha,b,hb,out,ss,ok.halfFree,pay,cap,caps⟩

theorem prepare (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 8) :
    ∃ mid kept, Core mid kept ∧ (∀ i, (kept i).Sublist (rows i)) ∧ mass rows ≤ fee * mass kept := by
  obtain ⟨mid,sub,loss,safe⟩ := eliminate_half_cycles rows ss (by decide : 0 < 2) (fun _ le => free (by omega))
  have simple i := (sub i).nodup (ss i)
  have legal : HalfBridgeFree (Before mid) 8 :=
    localOrderAdmissible_of_sublist (half:=true) ss sub free
  obtain ⟨kept,sub',pay,arc,early⟩ := reserve mid simple
  refine ⟨mid,kept,⟨⟨simple,fun _ le => legal (by omega),safe⟩,legal,sub',arc,early⟩,
    fun i => (sub' i).trans (sub i),?_⟩
  rw [fee,mul_assoc]
  exact loss.trans (Nat.mul_le_mul_left _ pay)

theorem cap {b : ℕ} (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 8)
    (positive : 0 < mass rows) (small : ∀ i, p*(rows i).length ≤ b*mass rows) :
    Clean n p 8 (mass rows) (capped b) := by
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp (positive.trans_eq (pieceIncidences_card ss univ).symm)
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  obtain ⟨mid,part,h,inside,pay⟩ := prepare ss free
  have factor : fee ≤ capped b := le_max_left ..
  by_cases low : mass rows ≤ fee*max n p
  · exact linear hn hp positive ((show 0 < fee by decide).trans_le factor)
      (low.trans (Nat.mul_le_mul_right _ factor))
  have long : p ≤ mass part := le_of_not_gt fun e =>
    low (pay.trans (Nat.mul_le_mul_left _ (e.le.trans (le_max_right ..))))
  have original : p ≤ mass rows := long.trans (sum_le_sum fun i _ => (inside i).length_le)
  have limit (i) : (part i).length/(mass part/p) < 2^(height b * height b) := by
    have bound : (part i).length ≤ b*fee*mass part/p := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm,mul_assoc b]
      exact (Nat.mul_le_mul_left p (inside i).length_le).trans
        ((small i).trans (Nat.mul_le_mul_left _ pay))
    have fit : (part i).length/(mass part/p) ≤ 2*(b*fee) := (Nat.div_le_div_right bound).trans (Tail.ratio (mass part) p (b*fee))
    exact fit.trans_lt ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _)))
  obtain ⟨v,hv,q,hq,d,pq,pd,share,out,rest⟩ := h.flat (T:=height b) hp long (Nat.succ_pos _) limit
  have flat : Flat n p 8 (mass rows) (fee * flatCost (height b)) := by
    refine ⟨v,hv,q,hq,d,pq,pd,?_,out,rest⟩
    rw [mul_assoc]
    exact pay.trans (Nat.mul_le_mul_left _ share)
  exact Tail.raise (flat.clean original positive (by decide) (by decide)) (le_max_right ..)

end OnlineReachabilityPreservers.EightRanks
