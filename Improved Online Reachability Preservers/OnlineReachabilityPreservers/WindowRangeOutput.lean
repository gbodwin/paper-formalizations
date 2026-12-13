import OnlineReachabilityPreservers.WindowRangeSpread

/-! Pay for the two-rank partition once. After trimming to the vertex
budget, split paths at a scale determined by the retained mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowRange
open Finset RowBand Comparison AllCrossings WindowPair
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M r t : ℕ} {rows : Family n p}

def selection (t : ℕ) := 262144 * (16000 * t)
def lastCost (h r : ℕ) := max (64200*(40*factor h)) (192600 * spreadLoss (16*192600*r))
def loss (h t r : ℕ) := selection t * lastCost h r

/-- The dense alternative has no restriction on the budget ratio. -/
def Room (n p M h t r : ℕ) : Prop :=
  p^3 ≤ r*n^2 ∨ (selection t * 64200 * (40*factor h))^4 * (n^2 * p^3) ≤ r*M^4

theorem range {K : ℕ} (large : 2 ≤ h) (ht : 0 < t) (hr : 0 < r)
    (fit : Room n p M h t r) (charge : M ≤ selection t * (64200*K))
    (high : loss h t r * max n p < M) : Range n p h K (p/r) := by
  have nonzero : 0 < selection t * 64200 := by unfold selection; positivity
  have lower : 40*factor h*max n p ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ nonzero
    calc
      _ = selection t * (64200*(40*factor h)) * max n p := by ring
      _ ≤ loss h t r * max n p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left ..))
      _ ≤ M := high.le
      _ ≤ _ := charge.trans_eq (mul_assoc ..).symm
  apply Range.of_size (by omega) lower
  apply Nat.le_of_mul_le_mul_left _ hr
  have cancel : r*((40*factor h)^4*(n^2*p^2*(p/r))) ≤ (40*factor h)^4*(n^2*p^3) := by
    calc
      _ = (40*factor h)^4*(n^2*p^2*(r*(p/r))) := by ring
      _ ≤ (40*factor h)^4*(n^2*p^2*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_div_le ..))
      _ = _ := by ring
  refine cancel.trans ?_
  rcases fit with few | dense
  · calc
      _ ≤ (40*factor h)^4*(n^2*(r*n^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ few)
      _ = r*(40*factor h*n)^4 := by ring
      _ ≤ r*K^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        ((Nat.mul_le_mul_left _ (le_max_left ..)).trans lower) _)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos nonzero 4)
  calc
    _ = (selection t * 64200 * (40*factor h))^4 * (n^2*p^3) := by ring
    _ ≤ r*M^4 := dense
    _ ≤ r*(selection t * (64200*K))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left charge _)
    _ = _ := by ring

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (lo : 3 ≤ h) (hi : h ≤ 6) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (hr : 0 < r) (ht : 0 < t) (fit : Room n p (mass rows) h t r)
    (size : ratio n p (mass rows) < 2^(t*t)) :
    Clean n p (h+4) (mass rows) (loss h t r) := by
  have sel : 262144 ≤ selection t := by unfold selection; omega
  have fin : 0 < lastCost h r := lt_of_lt_of_le (by unfold factor; positivity) (le_max_left ..)
  have enough : 262144 ≤ loss h t r := sel.trans (Nat.le_mul_of_pos_right _ fin)
  by_cases small : mass rows ≤ loss h t r * max n p
  · obtain ⟨v,hv,q,hq,out,nd,good,lower,upper,caps⟩ :=
      Cascade.linear (k:=h+4) hn hp pos (show 0 < loss h t r by omega) small
    exact ⟨v,hv,q,hq,out,nd,good.halfFree,lower,upper,caps⟩
  obtain ⟨outer,part,sub,inside,two,four,safe,retained,bound⟩ := cut ss free (by omega) pos
  have big : n ≤ mass part := by
    by_contra! low
    exact small (retained.trans (Nat.mul_le_mul enough (low.le.trans (le_max_left ..))))
  have limit (v) :
      (occurrences (fun i => (part i).toFinset) v).card / (mass part/n) < 2^(t*t) := by
    have le : mass rows / 262144 ≤ mass part := Nat.div_le_of_le_mul retained
    exact (Nat.div_le_div_right (bound v)).trans_lt ((Nat.div_le_div_left
      (max_le (Nat.div_pos big hn) (Nat.div_le_div_right le)) (by omega :
        0 < max 1 (mass rows/262144/n))).trans_lt size)
  have ok := localOrderAdmissible_of_sublist (half := true) ss sub free
  obtain ⟨D,wide,q,copies,projected,nd,valid,cap,selected,room⟩ :=
    pack_at (K:=h+4) (g:=2) (r:=4) (by omega) (by omega) (by decide) (by decide)
      (fun i => (sub i).nodup (ss i)) inside ok two four safe hn big ht limit
  let V := Σₗ v : Fin n, Fin (q v)
  let S := ∑ i, (copies i).length
  have count : Fintype.card V * D ≤ 32100*S := by
    simpa only [V,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using room
  have upper : S ≤ mass part := sum_le_sum fun i _ => by simpa using (projected i).length_le
  have top : S ≤ mass rows := upper.trans (sum_le_sum fun i _ => ((inside i).trans (sub i)).length_le)
  have keep : mass rows ≤ selection t * S := by
    rw [selection,mul_assoc]
    exact retained.trans (Nat.mul_le_mul_left _ selected)
  obtain ⟨A,card,kept,simple,good,large,under,degree⟩ := trim nd valid hn big wide upper cap count
  have cardA : Fintype.card A ≤ n := by simpa only [Fintype.card_coe] using card
  have budget := range (by omega) ht hr fit (keep.trans (Nat.mul_le_mul_left _ large)) (lt_of_not_ge small)
  obtain ⟨l,hl,out,base,allowed,left,right,len,deg⟩ :=
    fit_scale hr simple good hp (by omega) cardA budget under degree
  have paid : S ≤ 192600 * ∑ j, (out j).length := by unfold S; omega
  have live := Nat.pos_of_mul_pos_left (pos.trans_le keep)
  have spaced := spread base (Nat.mul_pos (by decide) hr) paid len deg
  obtain ⟨v,hv,w,hw,result,nd',ok',lower,le,caps⟩ :=
    regularization_of_spread (half:=true) (k:=h+4) base allowed
      (Nat.pos_of_mul_pos_left (live.trans_le paid)) spaced
  refine ⟨v,hv.trans cardA,w,hw.trans hl,result,nd',ok',?_,le.trans (right.trans top),caps⟩
  refine keep.trans ?_
  rw [loss,mul_assoc]
  apply Nat.mul_le_mul_left
  refine (paid.trans (Nat.mul_le_mul_left _ lower)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

end OnlineReachabilityPreservers.WindowRange
