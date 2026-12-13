import OnlineReachabilityPreservers.WindowPairCopies
import OnlineReachabilityPreservers.WindowPairBudget
import OnlineReachabilityPreservers.WindowPairSplit
import OnlineReachabilityPreservers.TerminalNineMaximum

/-! Half-nine cleaning without any hypothesis on the four events.
The factor depending on the number of width classes occurs only once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset RowBand Comparison AllCrossings
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p t : ℕ} {rows : Family n p}

def selectionLoss (t : ℕ) := 114688 * (16000 * t)
def finalLoss := max (64200*(40*factor 5)) (TerminalNine.bandCost 192600)
def cost (t : ℕ) := selectionLoss t * finalLoss

theorem select_pos (ht : 0 < t) : 0 < selectionLoss t := by
  unfold selectionLoss
  positivity

theorem final_ge : 64200*(40*factor 5) ≤ finalLoss := le_max_left ..

theorem small {M : ℕ} (hn : 0 < n) (hp : 0 < p) (pos : 0 < M) (ht : 0 < t)
    (low : M ≤ cost t * max n p) : Clean n p 9 M (cost t) := by
  have pf : 0 < finalLoss := lt_of_lt_of_le (by decide) final_ge
  have ok : 0 < cost t := Nat.mul_pos (select_pos ht) pf
  obtain ⟨v,hv,q,hq,out,nd,good,lo,hi,caps⟩ :=
    Cascade.linear (k:=9) hn hp pos ok low
  exact ⟨v,hv,q,hq,out,nd,good.halfFree,lo,hi,caps⟩

/-- Once the vertex copies are trimmed, use the actual support in the degree
bound. The numerical test on the number of paths still uses the original n. -/
theorem finish {V : Type} [Fintype V] [LinearOrder V] {kept : Fin p → List V}
    {M : ℕ} (nd : ∀ i, (kept i).Nodup) (ok : HalfBridgeFree (Before kept) 9)
    (hp : 0 < p) (fit : Fintype.card V ≤ n)
    (pos : 0 < M) (keep : M ≤ 64200 * ∑ i, (kept i).length)
    (upper : (∑ i, (kept i).length) ≤ M)
    (degree : ∀ z, Fintype.card V * (occurrences (fun i => (kept i).toFinset) z).card ≤ 4*M)
    (high : Range n p 5 (∑ i, (kept i).length) p) :
    Clean n p 9 M finalLoss := by
  obtain ⟨q,hq,out,simple,free,retained,under,len,deg⟩ :=
    fit_actual nd (h:=5) ok hp (by decide) fit high upper degree
  have paid : M ≤ 192600 * ∑ j, (out j).length := by omega
  obtain ⟨v,hv,l,hl,result,ss,allowed,lo,hi,caps⟩ :=
    TerminalNine.from_caps simple free pos paid under len deg
  exact ⟨v,hv.trans fit,l,hl.trans hq,result,ss,allowed,
    lo.trans (Nat.mul_le_mul_right _ (le_max_right ..)),hi,caps⟩

/-- The alternative mass test is useful beyond the small path budget range. -/
def Room (n p M t : ℕ) : Prop :=
  p^3 ≤ n^2 ∨ (selectionLoss t * 64200 * (40*factor 5))^4 * (n^2 * p^3) ≤ M^4

theorem room_of_trim {K M : ℕ} (ht : 0 < t) (fit : Room n p M t)
    (survives : M ≤ selectionLoss t * (64200*K))
    (high : 40 * factor 5 * max n p ≤ K) : Range n p 5 K p := by
  rcases fit with small | dense
  · exact Range.small (by decide) small le_rfl
      ((Nat.mul_le_mul_left _ (le_max_left ..)).trans high)
  apply Range.of_size (by decide) high
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos (select_pos ht) (by decide : 0<64200)) 4)
  calc
    _ = (selectionLoss t * 64200 * (40*factor 5))^4 * (n^2 * p^3) := by ring
    _ ≤ M^4 := dense
    _ ≤ (selectionLoss t * (64200*K))^4 := Nat.pow_le_pow_left survives _
    _ = _ := by ring

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (fit : Room n p (mass rows) t) (ht : 0 < t)
    (size : p / max 1 (mass rows / 114688 / n) < 2^(t*t)) :
    Clean n p 9 (mass rows) (cost t) := by
  obtain ⟨part,sub,two,three,safe,pay⟩ := prepare ss free
  change mass rows ≤ 114688 * mass part at pay
  by_cases dense : n ≤ mass part
  case neg =>
    refine small hn hp pos ht (pay.trans (Nat.mul_le_mul ?_ ((le_of_not_ge dense).trans (le_max_left ..))))
    have : 1 ≤ finalLoss := lt_of_lt_of_le (by decide) final_ge
    exact (show 114688 ≤ selectionLoss t by unfold selectionLoss; omega).trans
      (Nat.le_mul_of_pos_right _ this)
  have limit : p/(mass part/n) < 2^(t*t) := by
    have le : mass rows / 114688 ≤ mass part := Nat.div_le_of_le_mul pay
    exact (Nat.div_le_div_left (max_le (Nat.div_pos dense hn) (Nat.div_le_div_right le))
      (by omega : 0 < max 1 (mass rows/114688/n))).trans_lt size
  obtain ⟨D,wide,size,copies,projected,nd,ok,cap,selected,room⟩ :=
    pack ss sub free two three safe hn dense ht limit
  let V := Σₗ v : Fin n, Fin (size v)
  let S := ∑ i, (copies i).length
  have count : Fintype.card V * D ≤ 32100*S := by
    simpa only [V,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using room
  have upper : S ≤ mass part := sum_le_sum fun i _ => by simpa using (projected i).length_le
  have top : S ≤ mass rows := upper.trans (sum_le_sum fun i _ => (sub i).length_le)
  have retain : mass rows ≤ selectionLoss t * S := by
    rw [selectionLoss,mul_assoc]
    exact pay.trans (Nat.mul_le_mul_left _ selected)
  obtain ⟨A,card,kept,simple,good,large,under,degree⟩ := trim nd ok hn dense wide upper cap count
  by_cases high : 40 * factor 5 * max n p ≤ ∑ i, (kept i).length
  · have enough := room_of_trim ht fit (retain.trans (Nat.mul_le_mul_left _ large)) high
    have cardA : Fintype.card A ≤ n := by simpa only [Fintype.card_coe] using card
    obtain ⟨v,hv,l,hl,result,base,allowed,lo,hi,caps⟩ :=
      finish simple good hp cardA (Nat.pos_of_mul_pos_left (pos.trans_le retain))
        large under degree enough
    refine ⟨v,hv,l,hl,result,base,allowed,?_,hi.trans top,caps⟩
    rw [cost,mul_assoc]
    exact retain.trans (Nat.mul_le_mul_left _ lo)
  refine small hn hp pos ht (retain.trans ?_)
  rw [cost,mul_assoc]
  apply Nat.mul_le_mul_left
  exact (large.trans (Nat.mul_le_mul_left _ (le_of_not_ge high))).trans
    ((mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ final_ge))

end OnlineReachabilityPreservers.WindowPair
