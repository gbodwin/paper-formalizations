import OnlineReachabilityPreservers.TerminalScheduleBudget
import OnlineReachabilityPreservers.TerminalScheduleCopies
import OnlineReachabilityPreservers.WindowRangeMaximum

/-! At each fixed half cutoff and p³ ≤ n² the loss is sublogarithmic in
the number of paths. Enlarging the path budget incurs a second factor. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Finset RowBand Comparison AllCrossings
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h T r : ℕ} {rows : Family n p}

def exponent (h : ℕ) := RankSchedule.power (depth h) (depth h+1)
def charge (h T : ℕ) := 4*fee h * price h T
def loss (h T r : ℕ) :=
  let A := charge h T
  max (WindowRange.loss h A r) (24*A*spreadLoss (16*(24*A)*r))

theorem charge_pos (h : ℕ) (ht : 0 < T) : 0 < charge h T := by
  unfold charge fee price RankSchedule.budget
  positivity

theorem fee_le (h : ℕ) (ht : 0 < T) :
    4*fee h ≤ loss h T r := by
  have live : 0 < price h T := by unfold price RankSchedule.budget; positivity
  have high : 0 < spreadLoss (16*(24*charge h T)*r) := by unfold spreadLoss; positivity
  apply le_trans _ (le_max_right ..)
  exact ((Nat.le_mul_of_pos_right _ live).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 24))).trans (Nat.le_mul_of_pos_right _ high)

/-- The width schedule applies with the same half cutoff on both sides.
The size parameter T may be chosen with T^exponent just above log₂ p. -/
theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (lo : 2 ≤ h) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (hr : 0 < r) (ht : 0 < T) (fit : WindowRange.Room n p (mass rows) h (charge h T) r)
    (size : p < 2^(T^exponent h)) :
    Clean n p (h+4) (mass rows) (loss h T r) := by
  have lower := fee_le (r:=r) h ht
  by_cases small : mass rows ≤ loss h T r * max n p
  · obtain ⟨v,hv,q,hq,out,nd,good,low,upper,caps⟩ :=
      Cascade.linear (k:=h+4) hn hp pos (lt_of_lt_of_le (by unfold fee; positivity) lower) small
    exact ⟨v,hv,q,hq,out,nd,good.halfFree,low,upper,caps⟩
  obtain ⟨part,inside,fund,cut⟩ := reserve h ss
  have big : n ≤ mass part := by
    by_contra! low
    exact small (fund.trans (Nat.mul_le_mul lower (low.le.trans (le_max_left ..))))
  have limit (v) :
      (occurrences (fun i => (part i).toFinset) v).card / (mass part/n) < 2^(T^exponent h) := by
    have cnt : (occurrences (fun i => (part i).toFinset) v).card ≤ p := by
      simpa using card_le_univ (occurrences (fun i => (part i).toFinset) v)
    exact ((Nat.div_le_self ..).trans cnt).trans_lt size
  obtain ⟨D,wide,q,out,projected,nd,valid,cap,selected,room⟩ :=
    copies ss inside free cut hn big ht limit
  let V := Σₗ v : Fin n, Fin (q v)
  let S := ∑ i, (out i).length
  let A := charge h T
  have count : Fintype.card V * D ≤ 4 * mass part := by
    simpa only [V,mass,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using room
  have upper : S ≤ mass part := sum_le_sum fun i _ => by simpa using (projected i).length_le
  have top : mass part ≤ mass rows := sum_le_sum fun i _ => (inside i).length_le
  have keep : mass rows ≤ A * S := by
    rw [show A = 4*fee h * price h T from rfl,mul_assoc]
    exact fund.trans (Nat.mul_le_mul_left _ selected)
  obtain ⟨B,card,kept,simple,good,large,under,degree⟩ := trim nd valid hn big wide cap count
  have cardB : Fintype.card B ≤ n := by simpa only [Fintype.card_coe] using card
  have feePos : 0 < A := charge_pos h ht
  have budget := WindowRange.range lo feePos hr fit
    (keep.trans (Nat.mul_le_mul (by unfold WindowRange.selection; omega)
      (large.trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 64200)))))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left ..)) (lt_of_not_ge small))
  obtain ⟨l,hl,result,base,allowed,left,right,len,deg⟩ :=
    WindowPair.fit_scale hr simple good hp lo cardB budget (under.trans upper) degree
  have paid : mass rows ≤ 24*A * mass result := by
    refine keep.trans ((Nat.mul_le_mul_left _ (large.trans (Nat.mul_le_mul_left _ left))).trans_eq ?_)
    unfold mass
    ring
  have live : 0 < mass result := Nat.pos_of_mul_pos_left (pos.trans_le paid)
  have spaced := WindowRange.spread base (Nat.mul_pos (by positivity) hr)
    (top.trans paid) len deg
  obtain ⟨v,hv,w,hw,clean,nd',ok',take,le,caps⟩ :=
    regularization_of_spread (half:=true) (k:=h+4) base allowed live spaced
  refine ⟨v,hv.trans cardB,w,hw.trans hl,clean,nd',ok',?_,le.trans (right.trans top),caps⟩
  refine (paid.trans (Nat.mul_le_mul_left _ take)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

end OnlineReachabilityPreservers.TerminalSequence
